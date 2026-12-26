module

public import EthVRF.Proofs.X64.VrfVerifyBlocks
public import EthVRF.Proofs.X64.Shake256
public import EthVRF.Statements.X64
public import EthXmss.Proofs.Elf.X64.Restrict
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Verified x86-64 `vrf_verify` for leanVRF

Proves:
- `verify_invalid`: invalid pointer/length rejection (`2..5`), confined to the 48-byte callee-save
  stack slot and 8-byte return address (never dereferencing `pk` or `proof`), with full System V
  callee-saved register, `zmms`, and `df` preservation.
- `verify_valid_correct` & `verify_valid_confined`: valid-argument functional correctness (`0` iff
  `LeanVrf.verify` accepts, else `1`), write framing (912-byte stack only), read/write confinement
  to the declared stack, inputs, `.rodata` tables, and GOT slots (`memcpy`, `memset`, `memcmp`),
  and System V ABI + `zmms` + `df` preservation.
-/

namespace EthVRF.Proofs.X64.VrfVerify

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.KeccakF
open EthVRF.Proofs.X64.Update EthVRF.Proofs.X64.FinalizeShake EthVRF.Proofs.X64.Shake256
open EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.X64

public section

private theorem leafDomainBytes_eq : leafDomainBytes = LeanVrf.leafDomain := by decide

private theorem roundConstsBytes_eq : roundConstsBytes = rcBytes := by
  have : roundConstsBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC := by
    decide +kernel
  exact this

private theorem roundConstsBytes_length : roundConstsBytes.length = 192 := by
  rw [roundConstsBytes_eq]
  show (Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC).length = 192
  rw [Native.Keccak.Proof.length_wordsBytes]; rfl

private theorem eval_test_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) 0#64 = decide (x = 0#64) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

private theorem eval_cmp_ne (x c : BitVec 64) :
    (!CmpOp.apply .eq .W64 x c) = decide (x ≠ c) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_iff]

private theorem checkedErrorCode_none_spec {pk pkLen pf pfLen : BitVec 64}
    (h : checkedErrorCode pk pkLen pf pfLen = none) :
    pkLen = 40#64 ∧ pk ≠ 0#64 ∧ pfLen = 1320#64 ∧ pf ≠ 0#64 := by
  unfold checkedErrorCode at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  exact ⟨Classical.not_not.mp h3, h2, Classical.not_not.mp h6, h5⟩

private theorem same_region_sub [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz lo len : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : lo + len ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ lo + len)) = true) :
    SameOutside env.mem0 m.dmem (InRange (base + BitVec.ofNat 64 lo) len) := by
  have hnwBase : NoWrap base sz := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    apply hp
    unfold NoWrap at hnwBase
    rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]
    omega

private theorem same_region2 [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz hi1 lo2 len2 : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : hi1 ≤ sz ∧ lo2 + len2 ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧ (w.off + w.n ≤ hi1 ∨ (lo2 ≤ w.off ∧ w.off + w.n ≤ lo2 + len2)))) = true) :
    SameOutside env.mem0 m.dmem (fun p => InRange base hi1 p ∨ InRange (base + BitVec.ofNat 64 lo2) len2 p) := by
  have hnwBase : NoWrap base sz := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    unfold NoWrap at hnwBase
    rcases hall.2 with hlo | ⟨hlo2, hhi2⟩
    · exact hp (.inl (by rw [inRange_iff (by omega)]; omega))
    · exact hp (.inr (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega))

theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) = byteOf x i := by
  rw [byteOf_mod]; exact wordBytes_getElem x hi

private theorem env_load_ret {env : Env} {off : Nat} {retAddr : Int64}
    (hget : ∀ i < 8, env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i)) = some (byteOf retAddr.toBitVec i)) :
    env.load 0 off 8 = retAddr.toBitVec := by
  unfold Env.load
  have hmap : (List.range 8).map (fun i => (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (off + i))).getD 0) =
      (List.range 8).map (fun i => byteOf retAddr.toBitVec i) :=
    List.map_congr_left fun i hi => by rw [List.mem_range] at hi; rw [hget i hi]; rfl
  rw [hmap]
  have hof := ofBytes_byteOf retAddr.toBitVec 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
    Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at hof
  rw [hof]; simp

private theorem retOf_of_bytesAt_retAddr {m : MachineData} {retAddr : Int64}
    (hRet : BytesAt m.dmem (rspOf m) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec))) :
    retOf m = retAddr := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (retAddr.toBitVec.toNat : Int) := by
    have h1 := loadInt_of_get? m.dmem (rspOf m) 8 (fun i => byteOf retAddr.toBitVec i) (by
      intro i hi
      have hb := hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
      rwa [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at hb)
    have h2 := ofBytes_byteOf retAddr.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- Copy 5 consecutive 8-byte words from region `rSrc` offset `srcOff` to region 0 offset `dstOff`. -/
private theorem copy40_words [Labels] {env : Env} {S : SState} {m : MachineData}
    {rSrc : Nat} {srcBase dstBase : BitVec 64} {srcSz dstSz srcOff dstOff : Nat} {bs : List UInt8}
    (hm : Match env S m)
    (hr0 : env.regions[0]? = some (dstBase, dstSz))
    (hrS : env.regions[rSrc]? = some (srcBase, srcSz))
    (hsz : dstOff + 40 ≤ dstSz)
    (hlen : bs.length = 40)
    (hsrc : BytesAt env.mem0 (srcBase + BitVec.ofNat 64 srcOff) bs)
    (hfo : ∀ j < 5, firstOverlap 0 (dstOff + 8 * j) 8 S.mem =
      some ⟨0, dstOff + 8 * j, 8, .load rSrc (srcOff + 8 * j) 8⟩) :
    BytesAt m.dmem (dstBase + BitVec.ofNat 64 dstOff) bs := by
  intro i hi
  rw [hlen] at hi
  set j := i / 8
  set t := i % 8
  have hj : j < 5 := by omega
  have ht : t < 8 := by omega
  have hbw := wordAt_write hm hr0 (o := dstOff + 8 * j) (by omega) (hfo j hj) t (by simp [ht])
  simp only [List.getElem_map, List.getElem_range] at hbw
  rw [addr_add, show dstOff + 8 * j + t = dstOff + i by omega, ← addr_add] at hbw
  rw [hbw]; congr 1
  change byteOf (env.load rSrc (srcOff + 8 * j) 8) t = bs[i]
  rw [byteOf_load ht (by decide)]
  have hbase : env.base rSrc = srcBase := by simp [Env.base, hrS]
  rw [hbase, show srcBase + BitVec.ofNat 64 (srcOff + 8 * j + t) =
        srcBase + BitVec.ofNat 64 srcOff + BitVec.ofNat 64 i by
    rw [addr_add]; congr 2; omega]
  rw [hsrc i (by rw [hlen]; exact hi), Option.getD_some]

private theorem testb1_eq_bit0 (x : BitVec 64) :
    (CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x 1#64) 0#64) = (x.toNat % 2 == 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have h1 : (BitVec.setWidth 8 (1#64)).toNat = 1 := rfl
  have h0 : (BitVec.setWidth 8 (0#64)).toNat = 0 := rfl
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h1, h0, Nat.and_one_is_mod] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and, h1, h0, Nat.and_one_is_mod]
    omega

private theorem shr1_iter (slot : BitVec 64) (lvl : Nat) :
    BinOp.apply .shr .W64 (slot >>> lvl) 1#64 = slot >>> (lvl + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, EthXmss.Model.X64.KeccakF.shiftCount_lit (by decide : 1 < 64)]
  apply BitVec.eq_of_toNat_eq
  change ((slot >>> lvl) >>> 1).toNat = (slot >>> (lvl + 1)).toNat
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, Nat.pow_one, Nat.pow_succ]

private theorem setne_low32_eq (x : BitVec 64) :
    BinOp.apply .merge .W8 0#64
      (if !(CmpOp.apply .eq .W32
        (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (UnOp.apply .trunc .W32 x)) 0#64)
       then 1#64 else 0#64) =
    if low .W32 x = 0#32 then 0#64 else 1#64 := by
  have hcond : CmpOp.apply .eq .W32
      (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (UnOp.apply .trunc .W32 x)) 0#64 =
      decide (low .W32 x = 0#32) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits, BitVec.and_self, beq_iff_eq]
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simpa [BitVec.toNat_setWidth] using this
  rw [hcond]
  by_cases hz : low .W32 x = 0#32
  · simp [hz]; decide
  · simp [hz]; decide

private theorem bytesAt_wordAt_slot (slot : BitVec 64) {d : DataMem} {a : BitVec 64}
    (h : WordAt d a slot) :
    BytesAt d a (LeanVrf.littleEndian 8 slot.toNat) := by
  have hle : LeanVrf.littleEndian 8 slot.toNat =
      EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec slot) := by
    simpa [UInt64.toNat_ofBitVec] using littleEndian_8_eq_wordBytes (UInt64.ofBitVec slot)
  rw [hle]
  intro i hi
  have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
  rw [wordBytes_getElem_eq_byteOf slot hi8]
  have hb := h i (by simp [hi8])
  simpa [List.getElem_map, List.getElem_range] using hb

private theorem bytesOf_eq_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hb : BytesAt d a bs) (hl : bs.length = n) :
    EthXmss.Model.X64.bytesOf d a n = bs := by
  apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf, hl])
  intro i hi1 hi2
  simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
  rw [hb i hi2, Option.getD_some]

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSize : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSize)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSize :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

/-! ## Invalid pointer/length rejection (`verify_invalid`) -/

private theorem ret_at_b13 [Host] {k : Nat} (hp : Placed VrfVerify.code k)
    {s : MachineData} {retAddr : Int64} {code : Nat}
    (hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData} (hdmem : m.dmem = s.dmem)
    (hrsp : rspOf m = rspOf s) (hrax : m.regs.get64 .rax = BitVec.ofNat 64 code)
    (hcal : ∀ r, calleeSaved r = true → m.regs.get64 r = s.regs.get64 r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 code ∧
        SameOutside s.dmem finalState.data.dmem (InRange (stackBelow s vrfInvalidStackSize) vrfInvalidStackSize) ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + VrfVerify.b13Offset)⟩ := by
  let env := Env.ofMachine m [(rspOf s, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by
    show (m.dmem.get? (rspOf s + BitVec.ofNat 64 i)).isSome = true
    rw [hdmem, hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])]; rfl, hsp8⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sRetOnly m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b13_in_code (by decide) hp) vrf_b13 hwf nofun rfl hm fun st' hm' hpc' => .done _ ?_
  have hret : env.load 0 0 8 = retAddr.toBitVec := env_load_ret fun i hi => by
    show m.dmem.get? (rspOf s + BitVec.ofNat 64 (0 + i)) = some (byteOf retAddr.toBitVec i)
    rw [Nat.zero_add, hdmem, ← wordBytes_getElem_eq_byteOf retAddr.toBitVec hi]
    exact hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
  have hd' : st'.data.dmem = s.dmem := (hm'.dmem_eq hwf (by decide)).trans hdmem
  refine ⟨?_, ?_, (keep hm hm' .rax rfl rfl).trans hrax, fun p _ => by rw [hd'], ?_, fun _ h => by rw [hd']; exact h⟩
  · simp only [PcOk] at hpc'; rw [hpc']; sym_simp; rw [hret, Int64.ofBitVec_toBitVec]
  · exact (hm'.regs .rsp _ rfl).trans rfl
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (keep hm hm' _ rfl rfl).trans (hcal _ hr)

private theorem ret_at_b15_inv [Host] {k : Nat} (hp : Placed VrfVerify.code k)
    {s : MachineData} {retAddr : Int64} {code : Nat}
    (hstk : StackOk s vrfInvalidStackSize)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    {m : MachineData}
    (hrsp : rspOf m = stackBelow s 48 + BitVec.ofInt 64 (-152))
    (hrax : m.regs.get64 .rax = BitVec.ofNat 64 code)
    (hslots :
      WordAt m.dmem (stackBelow s 48 + 0#64) (s.regs.get64 .rbx) ∧
      WordAt m.dmem (stackBelow s 48 + 8#64) (s.regs.get64 .r12) ∧
      WordAt m.dmem (stackBelow s 48 + 16#64) (s.regs.get64 .r13) ∧
      WordAt m.dmem (stackBelow s 48 + 24#64) (s.regs.get64 .r14) ∧
      WordAt m.dmem (stackBelow s 48 + 32#64) (s.regs.get64 .r15) ∧
      WordAt m.dmem (stackBelow s 48 + 40#64) (s.regs.get64 .rbp))
    (hsame : SameOutside s.dmem m.dmem (InRange (stackBelow s vrfInvalidStackSize) vrfInvalidStackSize))
    (hkept : Kept s.dmem m.dmem) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 code ∧
        SameOutside s.dmem finalState.data.dmem (InRange (stackBelow s vrfInvalidStackSize) vrfInvalidStackSize) ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + VrfVerify.b15Offset)⟩ := by
  let b0 := stackBelow s 48
  have hsp48 : 48 ≤ (rspOf s).toNat := hstk.1
  have hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hb0N : b0.toNat = (rspOf s).toNat - 48 := sub_toNat hsp48
  have hb0Nw : NoWrap b0 56 := by unfold NoWrap; omega
  have hb0Map : Mapped m.dmem b0 56 := fun i hi => hkept _ (hstk.2.2 i hi)
  let env := Env.ofMachine m [(b0, 56)]
  have hwf : env.WF := Env.wf_of ⟨⟨hb0Map, hb0Nw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env startB15Inv m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial trivial
  have hret : env.load 0 48 8 = retAddr.toBitVec := env_load_ret fun i hi => by
    show m.dmem.get? (b0 + BitVec.ofNat 64 (48 + i)) = some (byteOf retAddr.toBitVec i)
    have hsb48 : stackBelow s vrfInvalidStackSize = b0 := rfl
    rw [hsame _ (by rw [hsb48]; dsimp only [vrfInvalidStackSize]; rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
    have haddr : b0 + BitVec.ofNat 64 (48 + i) = rspOf s + BitVec.ofNat 64 i := by
      rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _
    rw [haddr, ← wordBytes_getElem_eq_byteOf retAddr.toBitVec hi]
    exact hRet i (by simp [EthXmss.Protocol.KeccakHash.wordBytes, hi])
  have s0 : env.load 0 0 8 = s.regs.get64 .rbx := load_of_wordAt (r := 0) hslots.1
  have s8 : env.load 0 8 8 = s.regs.get64 .r12 := load_of_wordAt (r := 0) hslots.2.1
  have s16 : env.load 0 16 8 = s.regs.get64 .r13 := load_of_wordAt (r := 0) hslots.2.2.1
  have s24 : env.load 0 24 8 = s.regs.get64 .r14 := load_of_wordAt (r := 0) hslots.2.2.2.1
  have s32 : env.load 0 32 8 = s.regs.get64 .r15 := load_of_wordAt (r := 0) hslots.2.2.2.2.1
  have s40 : env.load 0 40 8 = s.regs.get64 .rbp := load_of_wordAt (r := 0) hslots.2.2.2.2.2
  refine exec_at (infix_of VrfVerify.b15_in_code (by decide) hp) vrf_b15_inv hwf nofun rfl hm
    fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = m.dmem := hm'.dmem_eq hwf (by decide)
  refine ⟨?_, ?_, (keep hm hm' .rax rfl rfl).trans hrax,
    fun p hp' => by rw [hd']; exact hsame p hp', ?_, fun p hp' => by rw [hd']; exact hkept p hp'⟩
  · simp only [PcOk] at hpc'; rw [hpc']; sym_simp; rw [hret, Int64.ofBitVec_toBitVec]
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show b0 + BitVec.ofInt 64 56 = rspOf s + 8#64
    rw [show BitVec.ofInt 64 56 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact (hm'.regs .rbx _ rfl).trans (by sym_simp; exact s0)
    · exact (hm'.regs .rbp _ rfl).trans (by sym_simp; exact s40)
    · exact (hm'.regs .r12 _ rfl).trans (by sym_simp; exact s8)
    · exact (hm'.regs .r13 _ rfl).trans (by sym_simp; exact s16)
    · exact (hm'.regs .r14 _ rfl).trans (by sym_simp; exact s24)
    · exact (hm'.regs .r15 _ rfl).trans (by sym_simp; exact s32)

private theorem verify_invalid_raw [Host] {k : Nat} (hp : Placed VrfVerify.code k)
    (s : MachineData) (retAddr : Int64) (errCode : Nat)
    (hstk : StackOk s vrfInvalidStackSize)
    (hRet : BytesAt s.dmem (rspOf s) (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hErr : checkedErrorCode (reg s .rdi) (reg s .rsi) (reg s .rcx) (reg s .r8) = some errCode) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retAddr ∧ rspOf finalState.data = rspOf s + 8#64 ∧
        reg finalState.data .rax = BitVec.ofNat 64 errCode ∧
        SameOutside s.dmem finalState.data.dmem (InRange (stackBelow s vrfInvalidStackSize) vrfInvalidStackSize) ∧
        Saved s finalState.data)
      ⟨s, Labels.label VrfVerify.entryLabel⟩ := by
  have hsp48 : 48 ≤ (rspOf s).toNat := hstk.1
  have hsp8 : (rspOf s).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  rw [hp.label VrfVerify.entry_at]
  -- b0: movl $3, %eax; testq %rsi, %rsi; je .LVrfVerify_3
  refine exec_then (infix_of VrfVerify.b0_in_code (by decide) hp) vrf_b0 (Env.wf_nil _) nofun
    (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = s.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hkeep0 : ∀ r : Reg64, r ≠ .rax → st0.data.regs.get64 r = s.regs.get64 r := fun r hr => by
    cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm0 _ rfl rfl
  have hrax0 : st0.data.regs.get64 .rax = 3#64 := hm0.regs .rax _ rfl
  have hcal0 : ∀ r, calleeSaved r = true → st0.data.regs.get64 r = s.regs.get64 r := fun r hr =>
    hkeep0 r (by cases r <;> simp [calleeSaved] at hr ⊢)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0] at hpc0
  by_cases hrsi : s.regs.get64 .rsi = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi] at hErr; exact hErr.symm
    subst hcode; simp only [hrsi, decide_true, ↓reduceIte] at hpc0
    have hpc0' := hpc0.trans (hp.label VrfVerify.label_3_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + VrfVerify.b13Offset)⟩ := by cases st0; congr
    rw [hst]; exact ret_at_b13 hp hsp8 hRet hd0 (hkeep0 .rsp (by decide)) hrax0 hcal0
  · simp only [hrsi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
    -- b1: testq %rdi, %rdi; je .LVrfVerify_2
    refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 (Env.wf_nil _) nofun
      (by rw [hpc0, Nat.add_assoc, show VrfVerify.entryOffset + VrfVerify.b0.length = VrfVerify.b1Offset by decide])
      (match_nil _) fun st1 hm1 hpc1 => ?_
    have hd1 : st1.data.dmem = s.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
    have hkeep1 : ∀ r : Reg64, r ≠ .rax → st1.data.regs.get64 r = s.regs.get64 r := fun r hr =>
      (by cases r <;> exact keep (match_nil _) hm1 _ rfl rfl : st1.data.regs.get64 r = st0.data.regs.get64 r).trans (hkeep0 r hr)
    have hrax1 : st1.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm1 .rax rfl rfl).trans hrax0
    have hcal1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = s.regs.get64 r := fun r hr =>
      hkeep1 r (by cases r <;> simp [calleeSaved] at hr ⊢)
    simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep0 .rdi (by decide), eval_test_eq0] at hpc1
    by_cases hrdi : s.regs.get64 .rdi = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi] at hErr; exact hErr.symm
      subst hcode; simp only [hrdi, decide_true, ↓reduceIte] at hpc1
      have hpc1' := hpc1.trans (hp.label VrfVerify.label_2_at)
      refine exec_at (infix_of VrfVerify.b12_in_code (by decide) hp) vrf_b12 (Env.wf_nil _) nofun hpc1'
        (match_nil _) fun st1b hm1b hpc1b => ?_
      have hd1b : st1b.data.dmem = s.dmem := (hm1b.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hpc1b' : st1b.pc = Host.addrOf (k + VrfVerify.b13Offset) := by
        simp only [PcOk] at hpc1b; rw [hpc1b, Nat.add_assoc, VrfVerify.b12_next]
      have hst : st1b = ⟨st1b.data, Host.addrOf (k + VrfVerify.b13Offset)⟩ := by cases st1b; congr
      rw [hst]
      exact ret_at_b13 hp hsp8 hRet hd1b
        ((keep (match_nil _) hm1b .rsp rfl rfl).trans (hkeep1 .rsp (by decide)))
        (hm1b.regs .rax _ rfl)
        (fun r hr => by cases r <;> first | exact absurd hr (by decide) | exact (keep (match_nil _) hm1b _ rfl rfl).trans (hcal1 _ hr))
    · simp only [hrdi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
      -- b2: cmpq $40, %rsi; jne .LVrfVerify_3
      refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 (Env.wf_nil _) nofun
        (by rw [hpc1, Nat.add_assoc, VrfVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
      have hd2 : st2.data.dmem = s.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
      have hkeep2 : ∀ r : Reg64, r ≠ .rax → st2.data.regs.get64 r = s.regs.get64 r := fun r hr =>
        (by cases r <;> exact keep (match_nil _) hm2 _ rfl rfl : st2.data.regs.get64 r = st1.data.regs.get64 r).trans (hkeep1 r hr)
      have hrax2 : st2.data.regs.get64 .rax = 3#64 := (keep (match_nil _) hm2 .rax rfl rfl).trans hrax1
      have hcal2 : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = s.regs.get64 r := fun r hr =>
        hkeep2 r (by cases r <;> simp [calleeSaved] at hr ⊢)
      simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep1 .rsi (by decide), eval_cmp_ne] at hpc2
      by_cases hpk40 : s.regs.get64 .rsi ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40] at hErr; exact hErr.symm
        subst hcode; simp only [decide_eq_true hpk40, ↓reduceIte] at hpc2
        have hpc2' := hpc2.trans (hp.label VrfVerify.label_3_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + VrfVerify.b13Offset)⟩ := by cases st2; congr
        rw [hst]; exact ret_at_b13 hp hsp8 hRet hd2 (hkeep2 .rsp (by decide)) hrax2 hcal2
      · simp only [hpk40, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
        -- b3: movl $5, %eax; testq %r8, %r8; je .LVrfVerify_3
        refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 (Env.wf_nil _) nofun
          (by rw [hpc2, Nat.add_assoc, VrfVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
        have hd3 : st3.data.dmem = s.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
        have hkeep3 : ∀ r : Reg64, r ≠ .rax → st3.data.regs.get64 r = s.regs.get64 r := fun r hr =>
          (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm3 _ rfl rfl :
            st3.data.regs.get64 r = st2.data.regs.get64 r).trans (hkeep2 r hr)
        have hrax3 : st3.data.regs.get64 .rax = 5#64 := hm3.regs .rax _ rfl
        have hcal3 : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = s.regs.get64 r := fun r hr =>
          hkeep3 r (by cases r <;> simp [calleeSaved] at hr ⊢)
        simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep2 .r8 (by decide), eval_test_eq0] at hpc3
        by_cases hr8 : s.regs.get64 .r8 = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hr8] at hErr; exact hErr.symm
          subst hcode; simp only [hr8, decide_true, ↓reduceIte] at hpc3
          have hpc3' := hpc3.trans (hp.label VrfVerify.label_3_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + VrfVerify.b13Offset)⟩ := by cases st3; congr
          rw [hst]; exact ret_at_b13 hp hsp8 hRet hd3 (hkeep3 .rsp (by decide)) hrax3 hcal3
        · simp only [hr8, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
          -- b4: push 6 callee-saved regs, subq $152 %rsp, mov rcx->rbx, test rcx, je .LVrfVerify_7
          let b0 := stackBelow s 48
          have hb0N : b0.toNat = (rspOf s).toNat - 48 := sub_toNat hsp48
          have hb0Nw : NoWrap b0 56 := by unfold NoWrap; omega
          let env4 := Env.ofMachine st3.data [(b0, 56)]
          have hwf4 : env4.WF := Env.wf_of ⟨⟨fun i hi => by show (st3.data.dmem.get? _).isSome = true; rw [hd3]; exact hstk.2.2 i hi, hb0Nw⟩, trivial⟩
            (List.pairwise_singleton _ _)
          have hm4 : Match env4 startB4Inv st3.data :=
            match_ofMachine ⟨rfl, trivial⟩
              ⟨by dsimp only; rw [hkeep3 .rsp (by decide)]; show rspOf s = b0 + BitVec.ofInt 64 48
                  rw [show BitVec.ofInt 64 48 = 48#64 from rfl]; dsimp only [b0, stackBelow]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
              trivial trivial trivial
          refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4_inv hwf4 nofun
            (by rw [hpc3, Nat.add_assoc, VrfVerify.b3_next]) hm4 fun st4 hm4' hpc4 => ?_
          have hb4_0 : env4.regions[0]? = some (b0, 56) := rfl
          have hsame4 : SameOutside s.dmem st4.data.dmem (InRange b0 48) := fun p hp' => by
            rw [same_region hm4' hwf4 hb4_0 (by decide) (by decide) p hp']; dsimp only [env4, Env.ofMachine]; exact hd3 ▸ rfl
          have hkept4 : Kept s.dmem st4.data.dmem := fun p hp' =>
            hm4'.kept hwf4 p (by dsimp only [env4, Env.ofMachine]; rw [hd3]; exact hp')
          have hrsp4 : rspOf st4.data = b0 + BitVec.ofInt 64 (-152) := by
            have h := hm4'.regs .rsp _ rfl
            dsimp only [Sym.eval, env4, Env.ofMachine, Env.base] at h
            exact h
          have hrax4 : st4.data.regs.get64 .rax = 5#64 := (keep hm4 hm4' .rax rfl rfl).trans hrax3
          have hr8_4 : st4.data.regs.get64 .r8 = s.regs.get64 .r8 := (keep hm4 hm4' .r8 rfl rfl).trans (hkeep3 .r8 (by decide))
          have hslots4 :
              WordAt st4.data.dmem (b0 + 0#64) (s.regs.get64 .rbx) ∧
              WordAt st4.data.dmem (b0 + 8#64) (s.regs.get64 .r12) ∧
              WordAt st4.data.dmem (b0 + 16#64) (s.regs.get64 .r13) ∧
              WordAt st4.data.dmem (b0 + 24#64) (s.regs.get64 .r14) ∧
              WordAt st4.data.dmem (b0 + 32#64) (s.regs.get64 .r15) ∧
              WordAt st4.data.dmem (b0 + 40#64) (s.regs.get64 .rbp) :=
            ⟨wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .rbx (by decide)),
             wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r12 (by decide)),
             wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r13 (by decide)),
             wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r14 (by decide)),
             wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r15 (by decide)),
             wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .rbp (by decide))⟩
          simp only [PcOk, SBool.eval, Sym.eval, env4, Env.ofMachine_regs, hkeep3 .rcx (by decide), eval_test_eq0] at hpc4
          by_cases hrcx : s.regs.get64 .rcx = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hr8, hrcx] at hErr; exact hErr.symm
            subst hcode; simp only [hrcx, decide_true, ↓reduceIte] at hpc4
            have hpc4' := hpc4.trans (hp.label VrfVerify.label_7_at)
            refine exec_at (infix_of VrfVerify.b14_in_code (by decide) hp) vrf_b14 (Env.wf_nil _) nofun hpc4'
              (match_nil _) fun st4b hm4b hpc4b => ?_
            have hd4b : st4b.data.dmem = st4.data.dmem := hm4b.dmem_eq (Env.wf_nil _) (by decide)
            have hpc4b' : st4b.pc = Host.addrOf (k + VrfVerify.b15Offset) := by
              simp only [PcOk] at hpc4b; rw [hpc4b, Nat.add_assoc, VrfVerify.b14_next]
            have hst : st4b = ⟨st4b.data, Host.addrOf (k + VrfVerify.b15Offset)⟩ := by cases st4b; congr
            rw [hst]
            exact ret_at_b15_inv hp hstk hRet
              ((keep (match_nil _) hm4b .rsp rfl rfl).trans hrsp4)
              (hm4b.regs .rax _ rfl)
              (by rw [hd4b]; exact hslots4)
              (fun p hp' => by rw [hd4b]; exact hsame4 p hp')
              (fun p hp' => by rw [hd4b]; exact hkept4 p hp')
          · simp only [hrcx, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
            -- b5: cmpq $1320, %r8; jne .LVrfVerify_12
            have hpf1320 : s.regs.get64 .r8 ≠ 1320#64 := by
              intro heq; unfold checkedErrorCode at hErr
              simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hrcx, heq] at hErr
            have hcode : errCode = 5 := by
              unfold checkedErrorCode at hErr
              simp [EthXmss.Model.X64.reg, hrsi, hrdi, hpk40, hr8, hrcx, hpf1320] at hErr
              exact hErr.symm
            subst hcode
            refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 (Env.wf_nil _) nofun
              (by rw [hpc4, Nat.add_assoc, VrfVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
            have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq (Env.wf_nil _) (by decide)
            simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_4, eval_cmp_ne,
              decide_eq_true hpf1320, ↓reduceIte] at hpc5
            have hpc5' := hpc5.trans (hp.label VrfVerify.label_12_at)
            have hst : st5 = ⟨st5.data, Host.addrOf (k + VrfVerify.b15Offset)⟩ := by cases st5; congr
            rw [hst]
            exact ret_at_b15_inv hp hstk hRet
              ((keep (match_nil _) hm5 .rsp rfl rfl).trans hrsp4)
              ((keep (match_nil _) hm5 .rax rfl rfl).trans hrax4)
              (by rw [hd5]; exact hslots4)
              (fun p hp' => by rw [hd5]; exact hsame4 p hp')
              (fun p hp' => by rw [hd5]; exact hkept4 p hp')

/-- **Memory-confined invalid pointer/length rejection by x86-64 `vrf_verify`**. -/
theorem verify_invalid : VerifyInvalid := by
  intro host ⟨k, hp⟩ initState retAddr errCode hStack hRetAddr hErr
  have hnoVerify : VrfVerify.code.all noZmmsDf = true := by decide +kernel
  let areas : List (BitVec 64 × Nat) := [(stackBottom initState vrfInvalidStackSize, vrfInvalidStackSize + retAddrSize)]
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem areas }
  refine ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut, ?_⟩
  have hstkC : StackOk confinedState vrfInvalidStackSize :=
    ⟨hStack.1, hStack.2.1, hStack.2.2.restrict (by simp [areas, stackBottom, rspOf, retAddrSize])⟩
  have hRetC : BytesAt confinedState.dmem (rspOf confinedState)
      (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
    have haddr : rspOf initState + BitVec.ofNat 64 i =
        stackBottom initState vrfInvalidStackSize + BitVec.ofNat 64 (vrfInvalidStackSize + i) := by
      simp only [stackBottom]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory initState.dmem areas).get? (rspOf initState + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside initState.dmem (n := vrfInvalidStackSize + retAddrSize)
      (by simp [areas]) (by unfold retAddrSize; omega), ← haddr]
    exact hRetAddr i hi
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hstrip := @verify_invalid_raw (stripZmmsDfHost host) k (hp.toStripZmmsDf hnoVerify)
    confinedState retAddr errCode hstkC hRetC hErr
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

/-! ## Valid-argument verification (`verify_valid_correct` & `verify_valid_confined`) -/

variable [Host]

/-- Loop invariant at `.LVrfVerify_10` (`b8`) before level `lvl < 32`. -/
private structure ClimbInv (m0 : MachineData) (k : Nat)
    (proof : List UInt8) (lvl : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b8Offset)
  lt : lvl < 32
  rsp : st.data.regs.get64 .rsp = stackBelow m0 200
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rcx
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * (lvl + 1))
  r12 : st.data.regs.get64 .r12 = stackBelow m0 200 + 48#64
  r13 : st.data.regs.get64 .r13 = stackBelow m0 200 + 8#64
  r14 : st.data.regs.get64 .r14 = m0.regs.get64 .rdx >>> lvl
  r15 : st.data.regs.get64 .r15 = stackBelow m0 200 + 96#64
  cur : BytesAt st.data.dmem (stackBelow m0 200 + 96#64)
    (climbTo (LeanVrf.leaf (proof.take 40) (m0.regs.get64 .rdx).toNat) (m0.regs.get64 .rdx).toNat proof lvl)
  pkPtrSlot : WordAt st.data.dmem (stackBelow m0 200 + 136#64) (m0.regs.get64 .rdi)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 200 + 152#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 160#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 168#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 176#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 184#64) (m0.regs.get64 .r15) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 192#64) (m0.regs.get64 .rbp)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

/-- State at `b10` after all 32 climb iterations. -/
private structure AfterClimb (m0 : MachineData) (k : Nat)
    (proof : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b10Offset)
  rsp : st.data.regs.get64 .rsp = stackBelow m0 200
  root : BytesAt st.data.dmem (stackBelow m0 200 + 96#64)
    (climbTo (LeanVrf.leaf (proof.take 40) (m0.regs.get64 .rdx).toNat) (m0.regs.get64 .rdx).toNat proof 32)
  pkPtrSlot : WordAt st.data.dmem (stackBelow m0 200 + 136#64) (m0.regs.get64 .rdi)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 200 + 152#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 160#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 168#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 176#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 184#64) (m0.regs.get64 .r15) ∧
    WordAt st.data.dmem (stackBelow m0 200 + 192#64) (m0.regs.get64 .rbp)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

variable {k : Nat}

/-- Phase 1: `b0..b5` (valid checks + prologue), `b6` (build 3-part leaf slice + `shake256`),
`b7` (copy leaf to `cur`, init `rbp := 40, r15 := frm + 96`), reaching `ClimbInv 0`. -/
private theorem setup_phase (hp : Placed VrfVerify.code k)
    (hshake : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hValid : checkedErrorCode (reg m0 .rdi) (reg m0 .rsi) (reg m0 .rcx) (reg m0 .r8) = none)
    (hpre : VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr) :
    Eventually (step1 Host.exe) (ClimbInv m0 k proofBytes.toList 0)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨hrsi40, hrdiNe, hr8_1320, hrcxNe⟩ := checkedErrorCode_none_spec hValid
  dsimp only [EthXmss.Model.X64.reg] at hrsi40 hrdiNe hr8_1320 hrcxNe
  have hrsiNe : m0.regs.get64 .rsi ≠ 0#64 := by rw [hrsi40]; decide
  have hr8Ne : m0.regs.get64 .r8 ≠ 0#64 := by rw [hr8_1320]; decide
  obtain ⟨hstk, -, ⟨hldB, hldNw, hldAp⟩, ⟨hrcB, hrcNw, hrcAp⟩,
          _, ⟨hpfB, hpfNw, hpfAp⟩, hgot⟩ := id hpre
  dsimp only [EthXmss.Model.X64.reg] at hpfB hpfNw hpfAp
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hldLen : leafDomainBytes.length = 8 := by decide
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpfLen] at hpfNw hpfAp
  rw [hldLen] at hldNw hldAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hldAp hrcAp hpfAp hgot
  have hsp912 : 912 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  let pkPtr := m0.regs.get64 .rdi
  let slot := m0.regs.get64 .rdx
  let pfPtr := m0.regs.get64 .rcx
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 208
  let frm := stackBelow m0 200
  have hspSb : (rspOf m0).toNat = sb.toNat + 912 := by
    have := sub_toNat hsp912; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 704 := by
    have := sub_toNat (a := rspOf m0) (n := 208) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 712 := by
    have := sub_toNat (a := rspOf m0) (n := 200) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 920 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 216 := by unfold NoWrap; omega
  have hsbNw912 : NoWrap sb 912 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 216 := fun i hi => by
    have := hstk.2.2 (704 + i) (by show 704 + i < 912 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 912 + BitVec.ofNat 64 (704 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (704 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 920 ≤ pfPtr.toNat := hpfAp
  have hldAp' : leafDomainAddr.toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ leafDomainAddr.toNat := hldAp
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 920 ≤ roundConstsAddr.toNat := hrcAp
  rw [hp.label VrfVerify.entry_at]
  -- Step 1: b0..b3 (valid checks before prologue)
  refine exec_then (infix_of VrfVerify.b0_in_code (by decide) hp) vrf_b0 (Env.wf_nil _) nofun
    (match_nil _) fun st0 hm0 hpc0 => ?_
  have hd0 : st0.data.dmem = m0.dmem := hm0.dmem_eq (Env.wf_nil _) (by decide)
  have hkeep0 : ∀ r : Reg64, r ≠ .rax → st0.data.regs.get64 r = m0.regs.get64 r := fun r hr => by
    cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm0 _ rfl rfl
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, eval_test_eq0, hrsiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 (Env.wf_nil _) nofun
    (by rw [hpc0, Nat.add_assoc, show VrfVerify.entryOffset + VrfVerify.b0.length = VrfVerify.b1Offset by decide])
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m0.dmem := (hm1.dmem_eq (Env.wf_nil _) (by decide)).trans hd0
  have hkeep1 : ∀ r : Reg64, r ≠ .rax → st1.data.regs.get64 r = m0.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm1 _ rfl rfl : st1.data.regs.get64 r = st0.data.regs.get64 r).trans (hkeep0 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep0 .rdi (by decide), eval_test_eq0, hrdiNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 (Env.wf_nil _) nofun
    (by rw [hpc1, Nat.add_assoc, VrfVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
  have hd2 : st2.data.dmem = m0.dmem := (hm2.dmem_eq (Env.wf_nil _) (by decide)).trans hd1
  have hkeep2 : ∀ r : Reg64, r ≠ .rax → st2.data.regs.get64 r = m0.regs.get64 r := fun r hr =>
    (by cases r <;> exact keep (match_nil _) hm2 _ rfl rfl : st2.data.regs.get64 r = st1.data.regs.get64 r).trans (hkeep1 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep1 .rsi (by decide), eval_cmp_ne, hrsi40, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 (Env.wf_nil _) nofun
    (by rw [hpc2, Nat.add_assoc, VrfVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
  have hd3 : st3.data.dmem = m0.dmem := (hm3.dmem_eq (Env.wf_nil _) (by decide)).trans hd2
  have hkeep3 : ∀ r : Reg64, r ≠ .rax → st3.data.regs.get64 r = m0.regs.get64 r := fun r hr =>
    (by cases r <;> first | exact absurd rfl hr | exact keep (match_nil _) hm3 _ rfl rfl :
      st3.data.regs.get64 r = st2.data.regs.get64 r).trans (hkeep2 r hr)
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hkeep2 .r8 (by decide), eval_test_eq0, hr8Ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
  -- Step 2: b4 (push 6 regs, subq $152 %rsp, rbx := proofPtr, test rcx)
  let env4 := Env.ofMachine st3.data [(b0, 216)]
  have hwf4 : env4.WF := Env.wf_of ⟨⟨fun i hi => by show (st3.data.dmem.get? _).isSome = true; rw [hd3]; exact hb0Map0 i hi, hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm4 : Match env4 startB4 st3.data :=
    match_ofMachine ⟨rfl, trivial⟩
      ⟨by dsimp only; rw [hkeep3 .rsp (by decide)]; show rspOf m0 = b0 + BitVec.ofInt 64 208
          rw [show BitVec.ofInt 64 208 = 208#64 from rfl]; dsimp only [b0, stackBelow]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4 hwf4 nofun
    (by rw [hpc3, Nat.add_assoc, VrfVerify.b3_next]) hm4 fun st4 hm4' hpc4 => ?_
  have hb4_0 : env4.regions[0]? = some (b0, 216) := rfl
  have hsame4_3 : SameOutside st3.data.dmem st4.data.dmem (InRange (b0 + 160#64) 48) :=
    same_region_sub hm4' hwf4 hb4_0 (lo := 160) (len := 48) (by decide) (by decide)
  have hsame4 : SameOutside m0.dmem st4.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame4_3 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw912]; omega)), hd3]
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' =>
    hm4'.kept hwf4 p (by dsimp only [env4, Env.ofMachine]; rw [hd3]; exact hp')
  have hrsp4 : st4.data.regs.get64 .rsp = frm := (hm4'.regs .rsp _ rfl).trans hb0Add8
  have hrbx4 : st4.data.regs.get64 .rbx = pfPtr := (hm4'.regs .rbx _ rfl).trans (hkeep3 .rcx (by decide))
  have hrdi4 : st4.data.regs.get64 .rdi = pkPtr := (keep hm4 hm4' .rdi rfl rfl).trans (hkeep3 .rdi (by decide))
  have hrdx4 : st4.data.regs.get64 .rdx = slot := (keep hm4 hm4' .rdx rfl rfl).trans (hkeep3 .rdx (by decide))
  have hr8_4 : st4.data.regs.get64 .r8 = 1320#64 := (keep hm4 hm4' .r8 rfl rfl).trans ((hkeep3 .r8 (by decide)).trans hr8_1320)
  have hslots4 :
      WordAt st4.data.dmem (frm + 152#64) (m0.regs.get64 .rbx) ∧
      WordAt st4.data.dmem (frm + 160#64) (m0.regs.get64 .r12) ∧
      WordAt st4.data.dmem (frm + 168#64) (m0.regs.get64 .r13) ∧
      WordAt st4.data.dmem (frm + 176#64) (m0.regs.get64 .r14) ∧
      WordAt st4.data.dmem (frm + 184#64) (m0.regs.get64 .r15) ∧
      WordAt st4.data.dmem (frm + 192#64) (m0.regs.get64 .rbp) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .rbx (by decide))
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r12 (by decide))
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r13 (by decide))
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r14 (by decide))
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .r15 (by decide))
    · rw [← hb0Add8, addr_add]; exact wordAt_of_eq (wordAt_write hm4' hb4_0 (by decide) rfl) (hkeep3 .rbp (by decide))
  simp only [PcOk, SBool.eval, Sym.eval, env4, Env.ofMachine_regs, hkeep3 .rcx (by decide), eval_test_eq0, hrcxNe, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc4
  -- Step 3: b5 (cmpq $1320, %r8; jne .LVrfVerify_12)
  refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 (Env.wf_nil _) nofun
    (by rw [hpc4, Nat.add_assoc, VrfVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
  have hd5 : st5.data.dmem = st4.data.dmem := hm5.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp5 : st5.data.regs.get64 .rsp = frm := (keep (match_nil _) hm5 .rsp rfl rfl).trans hrsp4
  have hrbx5 : st5.data.regs.get64 .rbx = pfPtr := (keep (match_nil _) hm5 .rbx rfl rfl).trans hrbx4
  have hrdi5 : st5.data.regs.get64 .rdi = pkPtr := (keep (match_nil _) hm5 .rdi rfl rfl).trans hrdi4
  have hrdx5 : st5.data.regs.get64 .rdx = slot := (keep (match_nil _) hm5 .rdx rfl rfl).trans hrdx4
  simp only [PcOk, SBool.eval, Sym.eval, Env.ofMachine_regs, hr8_4, eval_cmp_ne, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc5
  -- Step 4: b6 (save pkPtr at [frm+136], slot at [frm+144], build 3-part leaf slice at [frm+48], call shake256)
  let retAddr6 := Host.addrOf (k + VrfVerify.b6Offset + VrfVerify.b6.length)
  let env6 := Env.ofMachine st5.data [(b0, 216)] (fun _ => 0) retAddr6.toBitVec
  have hwf6 : env6.WF := Env.wf_of ⟨⟨fun i hi => by show (st5.data.dmem.get? _).isSome = true; rw [hd5]; exact hke4 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6 : Match env6 startFrm st5.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp5.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b6_in_code (by decide) hp) vrf_b6 hwf6 (fun _ _ => rfl)
    (by rw [hpc5, Nat.add_assoc, VrfVerify.b5_next]) hm6 fun st6 hm6' hpc6 => ?_
  have hb6_0 : env6.regions[0]? = some (b0, 216) := rfl
  have hsame6_5 : SameOutside st5.data.dmem st6.data.dmem
      (fun p => InRange b0 104 p ∨ InRange (b0 + 144#64) 16 p) :=
    same_region2 hm6' hwf6 hb6_0 (hi1 := 104) (lo2 := 144) (len2 := 16) (by decide) (by decide)
  have hsame6 : SameOutside m0.dmem st6.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame6_5 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h1; rw [inRange_iff hsbNw912]; omega)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; rw [inRange_iff hsbNw912]; omega)),
      hd5, hsame4 p hp']
  have hke6 : Kept m0.dmem st6.data.dmem := fun p hp' =>
    hm6'.kept hwf6 p (by dsimp only [env6, Env.ofMachine]; rw [hd5]; exact hke4 p hp')
  have hrsp6 : rspOf st6.data = b0 := (hm6'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx6 : st6.data.regs.get64 .rbx = pfPtr := (keep hm6 hm6' .rbx rfl rfl).trans hrbx5
  have hr14_6 : st6.data.regs.get64 .r14 = slot := (hm6'.regs .r14 _ rfl).trans hrdx5
  have hrdi6 : st6.data.regs.get64 .rdi = frm + 48#64 := by
    have h' := hm6'.regs .rdi _ rfl
    change st6.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 56 at h'
    rw [h', show BitVec.ofInt 64 56 = 56#64 from rfl, ← hb0Add8, addr_add]
  have hrsi6 : st6.data.regs.get64 .rsi = 3#64 := hm6'.regs .rsi _ rfl
  have hrdx6 : st6.data.regs.get64 .rdx = frm + 8#64 := by
    have h' := hm6'.regs .rdx _ rfl
    change st6.data.regs.get64 .rdx = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = 16#64 from rfl, ← hb0Add8, addr_add]
  have hr12_6 : st6.data.regs.get64 .r12 = frm + 48#64 := by
    have h' := hm6'.regs .r12 _ rfl
    change st6.data.regs.get64 .r12 = b0 + BitVec.ofInt 64 56 at h'
    rw [h', show BitVec.ofInt 64 56 = 56#64 from rfl, ← hb0Add8, addr_add]
  have hr13_6 : st6.data.regs.get64 .r13 = frm + 8#64 := by
    have h' := hm6'.regs .r13 _ rfl
    change st6.data.regs.get64 .r13 = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = 16#64 from rfl, ← hb0Add8, addr_add]
  have hpkPtrSlot6 : WordAt st6.data.dmem (frm + 136#64) pkPtr := by
    rw [← hb0Add8, addr_add]
    exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by simpa [Sym.eval, env6] using hrdi5)
  -- Prepare Shake256Pre for leaf: [(leafDomainAddr, leafDomain), (pfPtr, secret), (frm+144, LE_64(slot))]
  let secret := proofBytes.toList.take 40
  have hsecLen : secret.length = 40 := by simp [secret, hpfLen]
  let slotLe := LeanVrf.littleEndian 8 slot.toNat
  have hslotLeLen : slotLe.length = 8 := by simp [slotLe, LeanVrf.littleEndian]
  let leafParts : List (BitVec 64 × List UInt8) :=
    [(leafDomainAddr, LeanVrf.leafDomain), (pfPtr, secret), (frm + 144#64, slotLe)]
  have hsec6 : BytesAt st6.data.dmem pfPtr secret := fun i hi => by
    rw [hsecLen] at hi
    rw [hsame6 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hpfNw; omega)]; omega)]
    have hb := hpfB i (by rw [hpfLen]; omega)
    simpa only [secret, List.getElem_take] using hb
  have hslot6 : BytesAt st6.data.dmem (frm + 144#64) slotLe := by
    apply bytesAt_wordAt_slot slot
    rw [← hb0Add8, addr_add]
    exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by simpa [Sym.eval, env6] using hrdx5)
  have hsbShk : stackBelow st6.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [shake256Stack]; rw [hrsp6, sub_toNat (by omega)]; omega
  have hvrfRc : vrfRcAddr = roundConstsAddr := rfl
  have hshkPre1 : Shake256Pre leafParts st6.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st6.data 704 = sb := hsbShk
    refine ⟨by rw [hrsi6]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hrsp6]; omega, by rw [hrsp6]; omega, fun i hi => ?_⟩
      show (st6.data.dmem.get? (stackBelow st6.data 704 + BitVec.ofNat 64 i)).isSome = true
      rw [hsbShk']; exact hke6 _ (hstk.2.2 i (by show i < 912 + 8; omega))
    · rw [hvrfRc]
      refine ⟨fun i hi => ?_, hrcNw, by rw [hsbShk']; unfold Apart; omega⟩
      have hrcLen' : rcBytes.length = 192 := by rw [← roundConstsBytes_eq]; exact hrcLen
      rw [hrcLen'] at hi
      rw [hsame6 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hrcNw; omega)]; omega)]
      exact (hrcB i (by rw [hrcLen]; exact hi)).trans (by simp [roundConstsBytes_eq])
    · have hgot2 := GotAt.symbols hgot (show ["memcpy", "memset"].Sublist ["memcpy", "memset", "memcmp"] by decide)
      refine GotAt.transport hgot2 (fun l hl i hi => ?_) (fun l hl => ?_) (fun _ _ _ ha => by simp at ha)
      · apply hsame6
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot2.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [inRange_iff hsbNw912, add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [show rspOf st6.data - BitVec.ofNat 64 704 = sb from hsbShk]; unfold Apart; omega
    · rw [hrdx6]; intro i hi
      rw [show frm + 8#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (16 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke6 _ (hb0Map0 (16 + i) (by omega))
    · rw [hrdx6]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdx6, hsbShk']; unfold Apart; rw [add_toNat (by omega)]; omega
    · unfold PartsOk; dsimp only [shake256Stack]
      have hlpLen : leafParts.length = 3 := rfl
      refine ⟨by rw [hlpLen]; omega, by simp [leafParts, LeanVrf.leafDomain, hsecLen, hslotLeLen],
        by rw [hrdi6, hlpLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
        by rw [hrdi6, hlpLen, hsbShk']; unfold Apart; rw [add_toNat (by omega)]; omega,
        by rw [hrdi6, hlpLen, hrdx6]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega,
        fun idx hidx => ?_⟩
      rw [hlpLen] at hidx
      interval_cases idx
      · dsimp only [leafParts, List.getElem_cons_zero]
        have hldLen' : LeanVrf.leafDomain.length = 8 := by decide
        refine ⟨by rw [hldLen']; omega, ?_, ?_, ?_, by rw [hldLen']; exact hldNw,
          by rw [hldLen', hsbShk']; unfold Apart; omega,
          by rw [hldLen', hrdx6]; unfold Apart; rw [add_toNat (by omega)]; omega⟩
        · rw [hrdi6, BitVec.add_zero, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) rfl
        · rw [hrdi6, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) rfl
        · intro i hi
          rw [hldLen'] at hi
          rw [hsame6 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hldNw; omega)]; omega)]
          exact (hldB i (by rw [hldLen]; exact hi)).trans (by simp [leafDomainBytes_eq])
      · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hsecLen]; omega, ?_, ?_, hsec6,
          by rw [hsecLen]; unfold NoWrap at hpfNw ⊢; omega,
          by rw [hsecLen, hsbShk']; unfold Apart; omega,
          by rw [hsecLen, hrdx6]; unfold Apart; rw [add_toNat (by omega)]; omega⟩
        · rw [hrdi6, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by simpa [Sym.eval, env6] using hrbx5)
        · rw [hrdi6, addr_add, ← hb0Add8, addr_add, hsecLen]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) rfl
      · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hslotLeLen]; omega, ?_, ?_, hslot6,
          by rw [hslotLeLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
          by rw [hslotLeLen, hsbShk']; unfold Apart; rw [add_toNat (by omega)]; omega,
          by rw [hslotLeLen, hrdx6]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
        · rw [hrdi6, addr_add, ← hb0Add8, addr_add]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by
            change b0 + BitVec.ofInt 64 152 = b0 + 8#64 + 144#64
            rw [show BitVec.ofInt 64 152 = 152#64 from rfl, addr_add])
        · rw [hrdi6, addr_add, ← hb0Add8, addr_add, hslotLeLen]
          exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) rfl
  refine call_then hpc6 (fun {m} hm => hshake hm) hshkPre1 fun st7 hpc7 hrsp7 hshkPost1 => ?_
  obtain ⟨hleafOut, hsame7_6, hsav7⟩ := hshkPost1
  rw [hrdx6] at hleafOut
  rw [hrdx6, hsbShk] at hsame7_6
  dsimp only [shake256Stack] at hsame7_6
  have hpc7' : st7.pc = Host.addrOf (k + VrfVerify.b7Offset) := by
    rw [hpc7, Nat.add_assoc, VrfVerify.b6_next]
  have hrsp7' : st7.data.regs.get64 .rsp = frm := by
    rw [show st7.data.regs.get64 .rsp = rspOf st7.data from rfl, hrsp7, hrsp6, hb0Add8]
  have hrbx7 : st7.data.regs.get64 .rbx = pfPtr := (hsav7.1 .rbx (by decide)).trans hrbx6
  have hr12_7 : st7.data.regs.get64 .r12 = frm + 48#64 := (hsav7.1 .r12 (by decide)).trans hr12_6
  have hr13_7 : st7.data.regs.get64 .r13 = frm + 8#64 := (hsav7.1 .r13 (by decide)).trans hr13_6
  have hr14_7 : st7.data.regs.get64 .r14 = slot := (hsav7.1 .r14 (by decide)).trans hr14_6
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2 p (hke6 p hp')
  have hsame7 : SameOutside m0.dmem st7.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame7_6 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; rw [inRange_iff hsbNw912]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw912]; omega)),
      hsame6 p hp']
  -- Step 5: b7 (copy 40B leaf from [frm+8, frm+48) to [frm+96, frm+136), rbp := 40, r15 := frm+96, nopalign 16)
  let env7 := Env.ofMachine st7.data [(b0, 216)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨fun i hi => hke7 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm7 : Match env7 startFrm st7.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp7'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b7_in_code (by decide) hp) vrf_b7 hwf7 nofun hpc7' hm7
    fun st8 hm8' hpc8 => .done _ ?_
  have hb7_0 : env7.regions[0]? = some (b0, 216) := rfl
  have hsame8_7 : SameOutside st7.data.dmem st8.data.dmem (InRange (b0 + 104#64) 40) :=
    same_region_sub hm8' hwf7 hb7_0 (lo := 104) (len := 40) (by decide) (by decide)
  have hsame8 : SameOutside m0.dmem st8.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame8_7 p (fun h => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
      rw [inRange_iff hsbNw912]; omega)), hsame7 p hp']
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hm8'.kept hwf7 p (hke7 p hp')
  have hleafEq : LeanVrf.shake40 (leafParts.map (·.2)).flatten = LeanVrf.leaf secret slot.toNat := by
    simp [leafParts, LeanVrf.leaf, slotLe, List.append_assoc]
  rw [hleafEq] at hleafOut
  have hleafLen : (LeanVrf.leaf secret slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hsecLen, LeanVrf.littleEndian])
  have hhi8_6 : ∀ off, 136 ≤ off → off < 200 →
      st8.data.dmem.get? (frm + BitVec.ofNat 64 off) = st6.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [hsame8_7 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame7_6 _ (by
          rintro (ha | hb)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at ha; omega
          · rw [inRange_iff (by omega), add_toNat (by omega)] at hb; omega)]
  have hhi6_4 : ∀ off, 152 ≤ off → off < 200 →
      st6.data.dmem.get? (frm + BitVec.ofNat 64 off) = st4.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [hsame6_5 _ (by
      rintro (ha | hb)
      · rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)] at ha; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at hb; omega), hd5]
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 152 ≤ o → o + 8 ≤ 200 →
      WordAt st4.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st8.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hhi8_6 (_ + i) (by omega) (by omega), hhi6_4 (_ + i) (by omega) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  refine ⟨by simp only [PcOk] at hpc8; rw [hpc8, Nat.add_assoc, VrfVerify.b7_next],
    by decide, (hm8'.regs .rsp _ rfl).trans hb0Add8,
    (keep hm7 hm8' .rbx rfl rfl).trans hrbx7,
    hm8'.regs .rbp _ rfl,
    (keep hm7 hm8' .r12 rfl rfl).trans hr12_7,
    (keep hm7 hm8' .r13 rfl rfl).trans hr13_7,
    by rw [(keep hm7 hm8' .r14 rfl rfl).trans hr14_7]; exact (BitVec.ushiftRight_zero _).symm,
    by show st8.data.regs.get64 .r15 = frm + 96#64
       have h' := hm8'.regs .r15 _ rfl
       change st8.data.regs.get64 .r15 = b0 + BitVec.ofInt 64 104 at h'
       rw [h', show BitVec.ofInt 64 104 = 104#64 from rfl, ← hb0Add8, addr_add],
    ?_, ?_, ?_, hsame8, hke8⟩
  · show BytesAt st8.data.dmem (frm + 96#64) (LeanVrf.leaf secret slot.toNat)
    rw [← hb0Add8, addr_add]
    exact copy40_words hm8' hb7_0 hb7_0 (by decide) hleafLen
      (by rwa [show b0 + 16#64 = frm + 8#64 by rw [← hb0Add8, addr_add]])
      (fun j hj => by interval_cases j <;> rfl)
  · intro i hi; simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hhi8_6 (136 + i) (by omega) (by omega), ← addr_add]
    exact hpkPtrSlot6 i (by simp [hi])
  · exact ⟨hliftSlot (by decide) (by decide) hslots4.1,
      hliftSlot (by decide) (by decide) hslots4.2.1,
      hliftSlot (by decide) (by decide) hslots4.2.2.1,
      hliftSlot (by decide) (by decide) hslots4.2.2.2.1,
      hliftSlot (by decide) (by decide) hslots4.2.2.2.2.1,
      hliftSlot (by decide) (by decide) hslots4.2.2.2.2.2⟩

/-- Phase 2: one iteration of the 32-level Merkle climb loop (`b8`, `shake256`, `b9`). -/
private theorem climb_step (hp : Placed VrfVerify.code k)
    (hshake : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hpre : VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr)
    {lvl : Nat} {st : MachineState}
    (hI : ClimbInv m0 k proofBytes.toList lvl st) :
    Eventually (step1 Host.exe)
      (fun st' => AfterClimb m0 k proofBytes.toList st' ∨
                  ClimbInv m0 k proofBytes.toList (lvl + 1) st') st := by
  obtain ⟨hstk, -, -, ⟨hrcB, hrcNw, hrcAp⟩, -, ⟨hpfB, hpfNw, hpfAp⟩, hgot⟩ := id hpre
  dsimp only [EthXmss.Model.X64.reg] at hpfB hpfNw hpfAp
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpfLen] at hpfNw hpfAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hrcAp hpfAp hgot
  have hsp912 : 912 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hlvlLt := hI.lt
  let slot := m0.regs.get64 .rdx
  let pfPtr := m0.regs.get64 .rcx
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 208
  let frm := stackBelow m0 200
  have hspSb : (rspOf m0).toNat = sb.toNat + 912 := by
    have := sub_toNat hsp912; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 704 := by
    have := sub_toNat (a := rspOf m0) (n := 208) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 712 := by
    have := sub_toNat (a := rspOf m0) (n := 200) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 920 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 216 := by unfold NoWrap; omega
  have hsbNw912 : NoWrap sb 912 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 216 := fun i hi => by
    have := hstk.2.2 (704 + i) (by show 704 + i < 912 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 912 + BitVec.ofNat 64 (704 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (704 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 920 ≤ pfPtr.toNat := hpfAp
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 920 ≤ roundConstsAddr.toNat := hrcAp
  -- Step A: b8 (build 2-part slice at [frm+8, frm+40), zero [frm+48, frm+88), shr r14, call shake256)
  let retAddr8 := Host.addrOf (k + VrfVerify.b8Offset + VrfVerify.b8.length)
  let env8 := Env.ofMachine st.data [(b0, 216)] (fun _ => 0) retAddr8.toBitVec
  have hwf8 : env8.WF := Env.wf_of ⟨⟨fun i hi => hI.kept _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm8 : Match env8 startFrm st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.rsp.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b8_in_code (by decide) hp) vrf_b8 hwf8 (fun _ _ => rfl)
    hI.pc hm8 fun st8 hm8' hpc8 => ?_
  have hb8_0 : env8.regions[0]? = some (b0, 216) := rfl
  have hsame8_I : SameOutside st.data.dmem st8.data.dmem (InRange b0 96) :=
    same_region hm8' hwf8 hb8_0 (by decide) (by decide)
  have hsame8 : SameOutside m0.dmem st8.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame8_I p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw912]; omega)),
        hI.same p hp']
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hm8'.kept hwf8 p (hI.kept p hp')
  have hrsp8 : rspOf st8.data = b0 := (hm8'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx8 := (keep hm8 hm8' .rbx rfl rfl).trans hI.rbx
  have hrbp8 := (keep hm8 hm8' .rbp rfl rfl).trans hI.rbp
  have hr12_8 := (keep hm8 hm8' .r12 rfl rfl).trans hI.r12
  have hr13_8 := (keep hm8 hm8' .r13 rfl rfl).trans hI.r13
  have hr15_8 := (keep hm8 hm8' .r15 rfl rfl).trans hI.r15
  have hr14_8 : st8.data.regs.get64 .r14 = slot >>> (lvl + 1) := by
    have h' := hm8'.regs .r14 _ rfl
    change st8.data.regs.get64 .r14 = BinOp.apply .shr .W64 (st.data.regs.get64 .r14) 1#64 at h'
    rw [h', hI.r14, shr1_iter]
  have hrdi8 : st8.data.regs.get64 .rdi = frm + 8#64 := (hm8'.regs .rdi _ rfl).trans hI.r13
  have hrsi8 : st8.data.regs.get64 .rsi = 2#64 := hm8'.regs .rsi _ rfl
  have hrdx8 : st8.data.regs.get64 .rdx = frm + 48#64 := (hm8'.regs .rdx _ rfl).trans hI.r12
  -- Build 2-part list [p0, p1] for node hash
  let curB := climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList lvl
  let sibB := (proofBytes.toList.drop (40 * (lvl + 1))).take 40
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hcurLen : curB.length = 40 := length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen lvl (by omega)
  have hsibLen : sibB.length = 40 := by simp [sibB, hpfLen]; omega
  let curAddr := frm + 96#64
  let sibAddr := pfPtr + BitVec.ofNat 64 (40 * (lvl + 1))
  let isEven := (slot.toNat >>> lvl) % 2 == 0
  let p0 : BitVec 64 × List UInt8 := if isEven then (curAddr, curB) else (sibAddr, sibB)
  let p1 : BitVec 64 × List UInt8 := if isEven then (sibAddr, sibB) else (curAddr, curB)
  have hbit : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r14) 1#64) 0#64 = isEven := by
    rw [hI.r14, testb1_eq_bit0, BitVec.toNat_ushiftRight]
  have hsibExpr : BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rbp) = sibAddr := by
    simp only [BinOp.apply, low_W64, ext_W64, hI.rbx, hI.rbp, sibAddr]; rfl
  have hcurBytes8 : BytesAt st8.data.dmem curAddr curB := fun i hi => by
    rw [hcurLen] at hi
    rw [hsame8_I _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
    exact hI.cur i (by rw [hcurLen]; exact hi)
  have hsibBytes8 : BytesAt st8.data.dmem sibAddr sibB := fun i hi => by
    rw [hsibLen] at hi
    rw [addr_add, hsame8 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hpfNw; omega)]; omega)]
    have h := hpfB (40 * (lvl + 1) + i) (by rw [hpfLen]; omega)
    simpa [sibB] using h
  have hsbShk : stackBelow st8.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [shake256Stack]; rw [hrsp8, sub_toNat (by omega)]; omega
  have hvrfRc : vrfRcAddr = roundConstsAddr := rfl
  have hshkPre8 : Shake256Pre [p0, p1] st8.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hp0Len : p0.2.length = 40 := by dsimp [p0]; split_ifs <;> assumption
    have hp1Len : p1.2.length = 40 := by dsimp [p1]; split_ifs <;> assumption
    have hsbShk' : stackBelow st8.data 704 = sb := hsbShk
    refine ⟨by rw [hrsi8]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hrsp8]; omega, by rw [hrsp8]; omega, fun i hi => ?_⟩
      show (st8.data.dmem.get? (stackBelow st8.data 704 + BitVec.ofNat 64 i)).isSome = true
      rw [hsbShk']; exact hke8 _ (hstk.2.2 i (by show i < 912 + 8; omega))
    · rw [hvrfRc]
      refine ⟨fun i hi => ?_, hrcNw, by rw [hsbShk']; unfold Apart; omega⟩
      have hrcLen' : rcBytes.length = 192 := by rw [← roundConstsBytes_eq]; exact hrcLen
      rw [hrcLen'] at hi
      rw [hsame8 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hrcNw; omega)]; omega)]
      exact (hrcB i (by rw [hrcLen]; exact hi)).trans (by simp [roundConstsBytes_eq])
    · have hgot2 := GotAt.symbols hgot (show ["memcpy", "memset"].Sublist ["memcpy", "memset", "memcmp"] by decide)
      refine GotAt.transport hgot2 (fun l hl i hi => ?_) (fun l hl => ?_) (fun _ _ _ ha => by simp at ha)
      · apply hsame8
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgot2.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [inRange_iff hsbNw912, add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr l).toNat := (hgot2.1 l hl).2.2.1
        rw [show rspOf st8.data - BitVec.ofNat 64 704 = sb from hsbShk]; unfold Apart; omega
    · rw [hrdx8]; intro i hi
      rw [show frm + 48#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (56 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke8 _ (hb0Map0 (56 + i) (by omega))
    · rw [hrdx8]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdx8, hsbShk']; unfold Apart; rw [add_toNat (by omega)]; omega
    · unfold PartsOk; dsimp only [shake256Stack]
      have hpairLen : ([p0, p1] : List (BitVec 64 × List UInt8)).length = 2 := rfl
      refine ⟨by rw [hpairLen]; omega, by simp [hp0Len, hp1Len],
        by rw [hrdi8, hpairLen]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
        by rw [hrdi8, hpairLen, hsbShk']; unfold Apart; rw [add_toNat (by omega)]; omega,
        by rw [hrdi8, hpairLen, hrdx8]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega,
        fun idx hidx => ?_⟩
      rw [hpairLen] at hidx
      have hcurOk : NoWrap curAddr 40 ∧ Apart curAddr 40 sb 712 ∧ Apart curAddr 40 (frm + 48#64) 40 :=
        ⟨by unfold NoWrap; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega)]; omega,
         by unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
      have hsibOk : NoWrap sibAddr 40 ∧ Apart sibAddr 40 sb 712 ∧ Apart sibAddr 40 (frm + 48#64) 40 :=
        ⟨by unfold NoWrap at hpfNw ⊢; rw [add_toNat (by omega)]; omega,
         by unfold NoWrap at hpfNw; unfold Apart; rw [add_toNat (by omega)]; omega,
         by unfold NoWrap at hpfNw; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega⟩
      interval_cases idx
      · dsimp only [List.getElem_cons_zero]
        refine ⟨by rw [hp0Len]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrdi8, BitVec.add_zero, ← hb0Add8, addr_add]
          refine wordAt_of_eq (wordAt_write hm8' hb8_0 (by decide) rfl) ?_
          change (if CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r14) 1#64) 0#64
                  then st.data.regs.get64 .r15
                  else BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rbp)) = p0.1
          rw [hbit, hI.r15, hsibExpr]; dsimp [p0, isEven]; split_ifs <;> rfl
        · rw [hrdi8, addr_add, ← hb0Add8, addr_add, hp0Len]
          exact wordAt_of_eq (wordAt_write hm8' hb8_0 (by decide) rfl) rfl
        · dsimp [p0]; split_ifs; exact hcurBytes8; exact hsibBytes8
        · dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.1; exact hsibOk.1]
        · rw [hsbShk']
          dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.2.1; exact hsibOk.2.1]
        · rw [hrdx8]
          dsimp [p0]; split_ifs <;> [rw [hcurLen]; rw [hsibLen]] <;> [exact hcurOk.2.2; exact hsibOk.2.2]
      · dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
        refine ⟨by rw [hp1Len]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hrdi8, addr_add, ← hb0Add8, addr_add]
          refine wordAt_of_eq (wordAt_write hm8' hb8_0 (by decide) rfl) ?_
          change (if !(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .r14) 1#64) 0#64)
                  then st.data.regs.get64 .r15
                  else BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .rbp)) = p1.1
          rw [hbit, hI.r15, hsibExpr]; dsimp [p1, isEven]
          by_cases he : ((slot.toNat >>> lvl) % 2 == 0) = true <;> simp [he]; rfl
        · rw [hrdi8, addr_add, ← hb0Add8, addr_add, hp1Len]
          exact wordAt_of_eq (wordAt_write hm8' hb8_0 (by decide) rfl) rfl
        · dsimp [p1]; split_ifs; exact hsibBytes8; exact hcurBytes8
        · dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.1; exact hcurOk.1]
        · rw [hsbShk']
          dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.2.1; exact hcurOk.2.1]
        · rw [hrdx8]
          dsimp [p1]; split_ifs <;> [rw [hsibLen]; rw [hcurLen]] <;> [exact hsibOk.2.2; exact hcurOk.2.2]
  refine call_then hpc8 (fun {m} hm => hshake hm) hshkPre8 fun st9 hpc9 hrsp9 hshkPost8 => ?_
  obtain ⟨hnodeOut, hsame9_8, hsav9⟩ := hshkPost8
  rw [hrdx8] at hnodeOut
  rw [hrdx8, hsbShk] at hsame9_8
  dsimp only [shake256Stack] at hsame9_8
  have hpc9' : st9.pc = Host.addrOf (k + VrfVerify.b9Offset) := by
    rw [hpc9, Nat.add_assoc, VrfVerify.b8_next]
  have hrsp9' : st9.data.regs.get64 .rsp = frm := by
    rw [show st9.data.regs.get64 .rsp = rspOf st9.data from rfl, hrsp9, hrsp8, hb0Add8]
  have hrbx9 : st9.data.regs.get64 .rbx = pfPtr := (hsav9.1 .rbx (by decide)).trans hrbx8
  have hrbp9 : st9.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * (lvl + 1)) := (hsav9.1 .rbp (by decide)).trans hrbp8
  have hr12_9 : st9.data.regs.get64 .r12 = frm + 48#64 := (hsav9.1 .r12 (by decide)).trans hr12_8
  have hr13_9 : st9.data.regs.get64 .r13 = frm + 8#64 := (hsav9.1 .r13 (by decide)).trans hr13_8
  have hr14_9 : st9.data.regs.get64 .r14 = slot >>> (lvl + 1) := (hsav9.1 .r14 (by decide)).trans hr14_8
  have hr15_9 : st9.data.regs.get64 .r15 = frm + 96#64 := (hsav9.1 .r15 (by decide)).trans hr15_8
  have hke9 : Kept m0.dmem st9.data.dmem := fun p hp' => hsav9.2 p (hke8 p hp')
  have hsame9 : SameOutside m0.dmem st9.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame9_8 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1; rw [inRange_iff hsbNw912]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw912]; omega)),
      hsame8 p hp']
  -- Step B: b9 (copy 40B next node from [frm+48, frm+88) to [frm+96, frm+136), add $40 rbp, cmp $1320 rbp, jne .LVrfVerify_10)
  let env9 := Env.ofMachine st9.data [(b0, 216)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨fun i hi => hke9 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm9 : Match env9 startFrm st9.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp9'.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b9_in_code (by decide) hp) vrf_b9 hwf9 nofun hpc9' hm9
    fun st10 hm10' hpc10 => ?_
  have hb9_0 : env9.regions[0]? = some (b0, 216) := rfl
  have hsame10_9 : SameOutside st9.data.dmem st10.data.dmem (InRange (b0 + 104#64) 40) :=
    same_region_sub hm10' hwf9 hb9_0 (lo := 104) (len := 40) (by decide) (by decide)
  have hsame10 : SameOutside m0.dmem st10.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame10_9 p (fun h => hp' (by
      rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h
      rw [inRange_iff hsbNw912]; omega)), hsame9 p hp']
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf9 p (hke9 p hp')
  have hnextEq : LeanVrf.shake40 ([p0, p1].map (·.2)).flatten =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1) := by
    simp only [climbTo, LeanVrf.node, p0, p1, isEven, curB, sibB, List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    cases ((slot.toNat >>> lvl) % 2 == 0) <;> rfl
  rw [hnextEq] at hnodeOut
  have hnextLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)).length = 40 :=
    length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen (lvl + 1) (by omega)
  have hcur10 : BytesAt st10.data.dmem (frm + 96#64)
      (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)) := by
    rw [← hb0Add8, addr_add]
    exact copy40_words hm10' hb9_0 hb9_0 (by decide) hnextLen
      (by rwa [show b0 + 56#64 = frm + 48#64 by rw [← hb0Add8, addr_add]])
      (fun j hj => by interval_cases j <;> rfl)
  have hhi10 : ∀ off, 136 ≤ off → off < 200 →
      st10.data.dmem.get? (frm + BitVec.ofNat 64 off) = st.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off h1 h2 => by
    rw [hsame10_9 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        hsame9_8 _ (by
          rintro (ha | hb)
          · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at ha; omega
          · rw [inRange_iff (by omega), add_toNat (by omega)] at hb; omega),
        hsame8_I _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hpkPtr10 : WordAt st10.data.dmem (frm + 136#64) (m0.regs.get64 .rdi) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hhi10 (136 + i) (by omega) (by omega), ← addr_add]
    exact hI.pkPtrSlot i (by simp [hi])
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 152 ≤ o → o + 8 ≤ 200 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st10.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hhi10 (_ + i) (by omega) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  have hslots10 :
      WordAt st10.data.dmem (frm + 152#64) (m0.regs.get64 .rbx) ∧
      WordAt st10.data.dmem (frm + 160#64) (m0.regs.get64 .r12) ∧
      WordAt st10.data.dmem (frm + 168#64) (m0.regs.get64 .r13) ∧
      WordAt st10.data.dmem (frm + 176#64) (m0.regs.get64 .r14) ∧
      WordAt st10.data.dmem (frm + 184#64) (m0.regs.get64 .r15) ∧
      WordAt st10.data.dmem (frm + 192#64) (m0.regs.get64 .rbp) :=
    ⟨hliftSlot (by decide) (by decide) hI.savedSlots.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.2.2⟩
  have hrsp10 : st10.data.regs.get64 .rsp = frm := (hm10'.regs .rsp _ rfl).trans hb0Add8
  have hrbx10 := (keep hm9 hm10' .rbx rfl rfl).trans hrbx9
  have hr12_10 := (keep hm9 hm10' .r12 rfl rfl).trans hr12_9
  have hr13_10 := (keep hm9 hm10' .r13 rfl rfl).trans hr13_9
  have hr14_10 := (keep hm9 hm10' .r14 rfl rfl).trans hr14_9
  have hr15_10 := (keep hm9 hm10' .r15 rfl rfl).trans hr15_9
  have hrbp10 : st10.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * (lvl + 2)) := by
    have h' := hm10'.regs .rbp _ rfl
    change st10.data.regs.get64 .rbp = BinOp.apply .add .W64 40#64 (st9.data.regs.get64 .rbp) at h'
    rw [h', hrbp9]; simp only [BinOp.apply, low_W64, ext_W64]
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have hcmp : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 40) (.reg .rbp)) (.lit 1320))).eval env9 =
      !decide (lvl + 1 = 32) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, env9, Env.ofMachine_regs, hrbp9]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
    constructor
    · intro heq
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (1320#64).toNat = 1320 from rfl] at this
      omega
    · intro heq; rw [show 40 + 40 * (lvl + 1) = 1320 by omega]
  simp only [PcOk] at hpc10
  split at hpc10
  · rename_i hc
    rw [hcmp] at hc
    have hlt' : lvl + 1 < 32 := by simp at hc; omega
    exact .done _ (.inr ⟨hpc10.trans (hp.label VrfVerify.label_10_at), hlt', hrsp10, hrbx10, hrbp10,
      hr12_10, hr13_10, hr14_10, hr15_10, hcur10, hpkPtr10, hslots10, hsame10, hke10⟩)
  · rename_i hc
    rw [hcmp] at hc
    have heq : lvl + 1 = 32 := by simp at hc; omega
    rw [heq] at hcur10
    exact .done _ (.inl ⟨by rw [hpc10, Nat.add_assoc, VrfVerify.b9_next],
      hrsp10, hcur10, hpkPtr10, hslots10, hsame10, hke10⟩)

/-- Phase 3: `b10` + `memcmp(frm+96, pkPtr, 40)` + `b11` (`setne %al; jmp .LVrfVerify_12`) + `b15` (epilogue + `retq`). -/
private theorem epilogue_phase (hp : Placed VrfVerify.code k)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData} {retAddr : Int64}
    (hpre : VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr)
    {st : MachineState}
    (hAC : AfterClimb m0 k proofBytes.toList st) :
    Eventually (step1 Host.exe)
      (fun st' =>
        st'.pc = retOf m0 ∧
        rspOf st'.data = rspOf m0 + 8#64 ∧
        reg st'.data .rax =
          (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg m0 .rdx)) ⟨proofBytes⟩ then 0 else 1) ∧
        SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize) ∧
        Saved m0 st'.data) st := by
  obtain ⟨hstk, -, -, -, ⟨hpkB, hpkNw, hpkAp⟩, -, hgot⟩ := id hpre
  dsimp only [EthXmss.Model.X64.reg] at hpkB hpkNw hpkAp
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  rw [hpkLen] at hpkNw hpkAp
  dsimp only [vrfStackSize, retAddrSize, stackBottom] at hstk hpkAp hgot
  have hsp912 : 912 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  let pkPtr := m0.regs.get64 .rdi
  let slot := m0.regs.get64 .rdx
  let sb := stackBelow m0 vrfStackSize
  let b0 := stackBelow m0 208
  let frm := stackBelow m0 200
  have hspSb : (rspOf m0).toNat = sb.toNat + 912 := by
    have := sub_toNat hsp912; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 704 := by
    have := sub_toNat (a := rspOf m0) (n := 208) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 712 := by
    have := sub_toNat (a := rspOf m0) (n := 200) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 920 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 216 := by unfold NoWrap; omega
  have hsbNw912 : NoWrap sb 912 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 216 := fun i hi => by
    have := hstk.2.2 (704 + i) (by show 704 + i < 912 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 912 + BitVec.ofNat 64 (704 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (704 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hpkNw' : pkPtr.toNat + 40 ≤ 2 ^ 64 := hpkNw
  have hpkAp' : pkPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 920 ≤ pkPtr.toNat := hpkAp
  have hgotCmp : ∀ i < 8, st.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 i) := fun i hi => by
    apply hAC.same
    have hnwG : (gotAddr "memcmp").toNat + 8 ≤ 2 ^ 64 := (hgot.1 "memcmp" (by simp)).2.1
    have hapG : (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr "memcmp").toNat :=
      (hgot.1 "memcmp" (by simp)).2.2.1
    rw [inRange_iff hsbNw912, add_toNat (by omega)]; omega
  have hapB0Cmp : Apart b0 216 (gotAddr "memcmp") 8 := by
    have hapG : (gotAddr "memcmp").toNat + 8 ≤ sb.toNat ∨ sb.toNat + 920 ≤ (gotAddr "memcmp").toNat :=
      (hgot.1 "memcmp" (by simp)).2.2.1
    unfold Apart; omega
  -- Step 1: b10 (call memcmp(frm+96, pkPtr, 40))
  let retAddr10 := Host.addrOf (k + VrfVerify.b10Offset + VrfVerify.b10.length)
  let env10 := Env.ofMachine st.data [(b0, 216), (gotAddr "memcmp", 8)] (fun _ => 0) retAddr10.toBitVec
  have hwf10 : env10.WF := Env.wf_of ⟨⟨fun i hi => hAC.kept _ (hb0Map0 i hi), hb0Nw⟩,
    ⟨fun i hi => by show (st.data.dmem.get? _).isSome = true; rw [hgotCmp i hi]; exact GotAt.mapped hgot (by simp) i hi,
     (hgot.1 "memcmp" (by simp)).2.1⟩, trivial⟩ (List.pairwise_pair.mpr hapB0Cmp)
  have hm10 : Match env10 startB10 st.data := by
    have hm := match_ofMachine (m := st.data) (regions := [(b0, 216), (gotAddr "memcmp", 8)])
      (vars := fun _ => 0) (ret := retAddr10.toBitVec) (sregions := [216, 8])
      (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memcmp", 1, 0)])
      ⟨rfl, rfl, trivial⟩ ⟨hAC.rsp.trans hb0Add8.symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memcmp")
    intro i hi
    show st.data.dmem.get? (gotAddr "memcmp" + BitVec.ofNat 64 (0 + i)) = some (byteOf (Labels.label "memcmp").toBitVec i)
    rw [Nat.zero_add, hgotCmp i hi]; exact GotAt.byte hgot (l := "memcmp") (by simp) hi
  have hloadPkPtr : env10.load 0 144 8 = pkPtr := by
    apply load_of_wordAt (r := 0)
    have hpk : WordAt st.data.dmem (frm + 136#64) pkPtr := hAC.pkPtrSlot
    rwa [← hb0Add8, addr_add] at hpk
  refine exec_at (infix_of VrfVerify.b10_in_code (by decide) hp) vrf_b10 hwf10 (fun _ _ => rfl)
    hAC.pc hm10 fun st10 hm10' hpc10 => ?_
  have hb10_0 : env10.regions[0]? = some (b0, 216) := rfl
  have hsame10_AC : SameOutside st.data.dmem st10.data.dmem (InRange b0 8) :=
    same_region hm10' hwf10 hb10_0 (by decide) (by decide)
  have hsame10 : SameOutside m0.dmem st10.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame10_AC p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw912]; omega)),
        hAC.same p hp']
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hm10'.kept hwf10 p (hAC.kept p hp')
  have hrsp10 : rspOf st10.data = b0 := (hm10'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi10 : st10.data.regs.get64 .rdi = frm + 96#64 := by
    have h' := hm10'.regs .rdi _ rfl
    change st10.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 104 at h'
    rw [h', show BitVec.ofInt 64 104 = 104#64 from rfl, ← hb0Add8, addr_add]
  have hrsi10 : st10.data.regs.get64 .rsi = pkPtr := (hm10'.regs .rsi _ rfl).trans hloadPkPtr
  have hrdx10 : st10.data.regs.get64 .rdx = 40#64 := hm10'.regs .rdx _ rfl
  have hsb10_8N : (stackBelow st10.data 8).toNat = sb.toNat + 696 := by
    unfold stackBelow; rw [hrsp10, sub_toNat (by omega)]; omega
  have hsb10_8Eq : stackBelow st10.data 8 = sb + 696#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hsb10_8N, add_toNat (by omega)]
  have hcmpPre : MemcmpPre st10.data := by
    unfold MemcmpPre; dsimp only [EthXmss.Model.X64.reg]
    rw [hrdi10, hrsi10, hrdx10, show (40#64).toNat = 40 from rfl]
    refine ⟨⟨by rw [hrsp10]; omega, by rw [hrsp10]; omega, fun i hi => by
        show (st10.data.dmem.get? (stackBelow st10.data 8 + BitVec.ofNat 64 i)).isSome = true
        rw [hsb10_8Eq, addr_add]; exact hke10 _ (hstk.2.2 (696 + i) (by show 696 + i < 912 + 8; omega))⟩,
      fun i hi => by rw [show frm + 96#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (104 + i) by
          rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]; exact hke10 _ (hb0Map0 (104 + i) (by omega)),
      fun i hi => hke10 _ (by have := hpkB i (by rw [hpkLen]; exact hi); rw [this]; rfl),
      by unfold NoWrap; rw [add_toNat (by omega)]; omega,
      hpkNw,
      by unfold Apart; rw [add_toNat (by omega)]; omega,
      by unfold Apart; rw [add_toNat (by omega), hsb10_8N]; omega,
      by unfold Apart; rw [hsb10_8N]; omega⟩
  refine call_then hpc10 hmemcmp hcmpPre fun st11 hpc11 hrsp11 hcmpPost => ?_
  obtain ⟨hsame11_10, heqIff, hsav11⟩ := hcmpPost
  dsimp only [EthXmss.Model.X64.reg] at heqIff
  rw [hrdi10, hrsi10, hrdx10, show (40#64).toNat = 40 from rfl] at heqIff
  have hpc11' : st11.pc = Host.addrOf (k + VrfVerify.b11Offset) := by
    rw [hpc11, Nat.add_assoc, VrfVerify.b10_next]
  have hrsp11' : st11.data.regs.get64 .rsp = frm := by
    rw [show st11.data.regs.get64 .rsp = rspOf st11.data from rfl, hrsp11, hrsp10, hb0Add8]
  have hke11 : Kept m0.dmem st11.data.dmem := fun p hp' => hsav11.2 p (hke10 p hp')
  have hsame11 : SameOutside m0.dmem st11.data.dmem (InRange sb 912) := fun p hp' => by
    rw [hsame11_10 p (fun h => hp' (by rw [inRange_iff (by rw [hsb10_8N]; omega), hsb10_8N] at h; rw [inRange_iff hsbNw912]; omega)),
        hsame10 p hp']
  have hrootLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32).length = 40 := by
    have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
      unfold LeanVrf.leaf
      exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
    exact length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen 32 (by omega)
  have hbytesRoot : EthXmss.Model.X64.bytesOf st10.data.dmem (frm + 96#64) 40 =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32 :=
    bytesOf_eq_of_bytesAt (fun i hi => by
      rw [hrootLen] at hi
      rw [hsame10_AC _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)]; omega)]
      exact hAC.root i (by rw [hrootLen]; exact hi)) hrootLen
  have hbytesPk : EthXmss.Model.X64.bytesOf st10.data.dmem pkPtr 40 = pkBytes.toList :=
    bytesOf_eq_of_bytesAt (fun i hi => by
      rw [hpkLen] at hi
      rw [hsame10 _ (by rw [inRange_iff hsbNw912, add_toNat (by unfold NoWrap at hpkNw; omega)]; omega)]
      exact hpkB i (by rw [hpkLen]; exact hi)) hpkLen
  rw [hbytesRoot, hbytesPk] at heqIff
  -- Step 2: b11 (`movl %eax, %ecx; xorl %eax, %eax; testl %ecx, %ecx; setne %al; jmp .LVrfVerify_12`)
  refine exec_at (infix_of VrfVerify.b11_in_code (by decide) hp) vrf_b11 (Env.wf_nil _) nofun hpc11'
    (match_nil _) fun st12 hm12 hpc12 => ?_
  have hd12 : st12.data.dmem = st11.data.dmem := hm12.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp12 : st12.data.regs.get64 .rsp = frm := (keep (match_nil _) hm12 .rsp rfl rfl).trans hrsp11'
  have hpc12' : st12.pc = Host.addrOf (k + VrfVerify.b15Offset) := by
    simp only [PcOk] at hpc12; exact hpc12.trans (hp.label VrfVerify.label_12_at)
  have hrax12 : st12.data.regs.get64 .rax =
      (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg m0 .rdx)) ⟨proofBytes⟩ then 0 else 1) := by
    refine (hm12.regs .rax _ rfl).trans ?_
    change BinOp.apply .merge .W8 0#64
      (if !(CmpOp.apply .eq .W32
        (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (st11.data.regs.get64 .rax)) (UnOp.apply .trunc .W32 (st11.data.regs.get64 .rax))) 0#64)
       then 1#64 else 0#64) = _
    rw [setne_low32_eq]
    have hvis := verify_eq_decide_climbTo pkBytes (UInt64.ofBitVec slot) proofBytes
    rw [UInt64.toNat_ofBitVec] at hvis
    rw [show reg m0 .rdx = slot from rfl, hvis]
    by_cases h : low .W32 (st11.data.regs.get64 .rax) = 0#32
    · have h' := heqIff.mp h; simp [h, h']
    · have h' : ¬(climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList 32 = pkBytes.toList) :=
        fun heq => h (heqIff.mpr heq)
      simp [h, h']
  -- Step 3: b15 (addq $152, %rsp; pop 6 callee-saved regs; retq)
  let env15 := Env.ofMachine st12.data [(b0, 216)]
  have hwf15 : env15.WF := Env.wf_of ⟨⟨fun i hi => by
    show (st12.data.dmem.get? (b0 + BitVec.ofNat 64 i)).isSome = true
    rw [hd12]; exact hke11 _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm15 : Match env15 startFrm st12.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp12.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  have hloadSaved : ∀ (o : Nat) {v : BitVec 64}, 152 ≤ o → o + 8 ≤ 200 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      env15.load 0 (8 + o) 8 = v := fun o _ h1 h2 hw => by
    apply load_of_wordAt (r := 0)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st12.data.dmem.get? (b0 + BitVec.ofNat 64 (8 + o) + BitVec.ofNat 64 i) = _
    rw [hd12, addr_add, show b0 + BitVec.ofNat 64 (8 + o + i) = frm + BitVec.ofNat 64 (o + i) by
          rw [← hb0Add8, addr_add]; congr 2; omega,
        hsame11_10 _ (by rw [inRange_iff (by rw [hsb10_8N]; omega), hsb10_8N, add_toNat (by omega)]; omega),
        hsame10_AC _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
        ← addr_add]
    exact hw i (by simp [hi])
  have s160 : env15.load 0 160 8 = m0.regs.get64 .rbx := hloadSaved 152 (by decide) (by decide) hAC.savedSlots.1
  have s168 : env15.load 0 168 8 = m0.regs.get64 .r12 := hloadSaved 160 (by decide) (by decide) hAC.savedSlots.2.1
  have s176 : env15.load 0 176 8 = m0.regs.get64 .r13 := hloadSaved 168 (by decide) (by decide) hAC.savedSlots.2.2.1
  have s184 : env15.load 0 184 8 = m0.regs.get64 .r14 := hloadSaved 176 (by decide) (by decide) hAC.savedSlots.2.2.2.1
  have s192 : env15.load 0 192 8 = m0.regs.get64 .r15 := hloadSaved 184 (by decide) (by decide) hAC.savedSlots.2.2.2.2.1
  have s200 : env15.load 0 200 8 = m0.regs.get64 .rbp := hloadSaved 192 (by decide) (by decide) hAC.savedSlots.2.2.2.2.2
  have hret15 : env15.load 0 208 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
    have haddr : ∀ j < 8, b0 + BitVec.ofNat 64 (208 + j) = rspOf m0 + BitVec.ofNat 64 j := fun j hj => by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
      have := hb0Map0 (208 + j) (by omega); rw [haddr j hj] at this
      revert this; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
    rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left
    intro j hj; rw [List.mem_range] at hj
    show (st12.data.dmem.get? (b0 + BitVec.ofNat 64 (208 + j))).getD 0 = _
    rw [hd12, haddr j hj, hsame11 _ (by rw [inRange_iff hsbNw912, add_toNat (by omega)]; omega)]
  refine exec_at (infix_of VrfVerify.b15_in_code (by decide) hp) vrf_b15 hwf15 nofun hpc12' hm15
    fun st15 hm15' hpc15 => .done _ ?_
  have hdmem15 : st15.data.dmem = st11.data.dmem := (hm15'.dmem_eq hwf15 (by decide)).trans hd12
  refine ⟨?_, ?_, (keep hm15 hm15' .rax rfl rfl).trans hrax12, ?_, ?_, ?_⟩
  · simp only [PcOk] at hpc15; rw [hpc15]; sym_simp; rw [retOf, hret15]
  · refine (hm15'.regs .rsp _ rfl).trans ?_
    show b0 + BitVec.ofInt 64 216 = rspOf m0 + 8#64
    rw [show BitVec.ofInt 64 216 = 208#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · intro p hp'; rw [hdmem15]; exact hsame11 p hp'
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact (hm15'.regs .rbx _ rfl).trans (by sym_simp; exact s160)
    · exact (hm15'.regs .rbp _ rfl).trans (by sym_simp; exact s200)
    · exact (hm15'.regs .r12 _ rfl).trans (by sym_simp; exact s168)
    · exact (hm15'.regs .r13 _ rfl).trans (by sym_simp; exact s176)
    · exact (hm15'.regs .r14 _ rfl).trans (by sym_simp; exact s184)
    · exact (hm15'.regs .r15 _ rfl).trans (by sym_simp; exact s192)
  · intro p hp'; rw [hdmem15]; exact hke11 p hp'

/-- Raw host-polymorphic valid-argument correctness of `vrf_verify` (before `stripZmmsDfHost` lifting). -/
private theorem verify_valid_raw (hCore : CorePlaced)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (m0 : MachineData) (retAddr : Int64)
    (hValid : checkedErrorCode (reg m0 .rdi) (reg m0 .rsi) (reg m0 .rcx) (reg m0 .r8) = none)
    (hpre : VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] pkBytes proofBytes m0 retAddr) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = retOf m0 ∧
        rspOf st.data = rspOf m0 + 8#64 ∧
        reg st.data .rax =
          (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg m0 .rdx)) ⟨proofBytes⟩ then 0 else 1) ∧
        SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize) ∧
        Saved m0 st.data)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨⟨_, hVerify⟩, ⟨_, hMemcmp⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩,
          ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFin⟩, ⟨_, hShake⟩⟩ := hCore
  have hmc : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost := memcmp_spec hMemcmp
  have hcp : Spec (Labels.label Memcpy.entryLabel) VrfMemcpyPre VrfMemcpyPost := memcpy_spec hMemcpy
  have hms : Spec (Labels.label Memset.entryLabel) VrfMemsetPre VrfMemsetPost := memset_spec hMemset
  have hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost := keccakF_spec hKeccakF
  have hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩ := fun h => update_short_spec hUpdate hcp h
  have hfin : ∀ {msg : List UInt8},
      Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg) :=
    fun {_} => finalizeShake_spec hFin hms hkf
  have hshk : ∀ {m : MachineData} {parts : List (BitVec 64 × List UInt8)}, Shake256Pre parts m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Shake256Post parts m st.data)
        ⟨m, Labels.label Shake256.entryLabel⟩ := fun h => shake256_spec hShake hms hupd hfin _ h
  refine Eventually.bind (setup_phase hVerify hshk hValid hpre) fun st0 hI0 => ?_
  have hclimb := Sym.loop (tr := step1 Host.exe) (Q := AfterClimb m0 _ proofBytes.toList)
    (fun μ st => ∃ lvl, μ = 32 - lvl ∧ ClimbInv m0 _ proofBytes.toList lvl st)
    (fun _ _ ⟨lvl, _, hI⟩ => Eventually.mono (climb_step hVerify hshk hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨32 - (lvl + 1), by have := hI.lt; omega, lvl + 1, rfl, h'⟩)
    ⟨0, rfl, hI0⟩
  exact Eventually.bind hclimb fun _ hAC => epilogue_phase hVerify hmc hpre hAC

omit [Host] in
/-- **Full-memory valid-argument correctness of x86-64 `vrf_verify`** (including `zmms` and `df` preservation). -/
theorem verify_valid_correct : VerifyValidCorrect := by
  intro host hCore pkBytes proofBytes initState retAddr hValid hpre
  have hnoVerify : VrfVerify.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcmp : Memcmp.code.all noZmmsDf = true := by decide +kernel
  have hnoMemcpy : Memcpy.code.all noZmmsDf = true := by decide +kernel
  have hnoMemset : Memset.code.all noZmmsDf = true := by decide +kernel
  have hnoKeccakF : KeccakF.code.all noZmmsDf = true := by decide +kernel
  have hnoUpdate : Update.code.all noZmmsDf = true := by decide +kernel
  have hnoFin : FinalizeShake.code.all noZmmsDf = true := by decide +kernel
  have hnoShake : Shake256.code.all noZmmsDf = true := by decide +kernel
  have hRet : retOf initState = retAddr := retOf_of_bytesAt_retAddr hpre.2.1
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  obtain ⟨⟨kV, hV⟩, ⟨kC, hC⟩, ⟨kP, hP⟩, ⟨kS, hS⟩, ⟨kK, hK⟩, ⟨kU, hU⟩, ⟨kF, hF⟩, ⟨kH, hH⟩⟩ := hCore
  have hCoreStrip : @CorePlaced (stripZmmsDfHost host) :=
    @CorePlaced.mk (stripZmmsDfHost host)
      ⟨kV, hV.toStripZmmsDf hnoVerify⟩
      ⟨kC, hC.toStripZmmsDf hnoMemcmp⟩
      ⟨kP, hP.toStripZmmsDf hnoMemcpy⟩
      ⟨kS, hS.toStripZmmsDf hnoMemset⟩
      ⟨kK, hK.toStripZmmsDf hnoKeccakF⟩
      ⟨kU, hU.toStripZmmsDf hnoUpdate⟩
      ⟨kF, hF.toStripZmmsDf hnoFin⟩
      ⟨kH, hH.toStripZmmsDf hnoShake⟩
  have hpreStrip : @VerifyPre (@instLabelsOfHost (stripZmmsDfHost host))
      vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] pkBytes proofBytes initState retAddr :=
    hL.symm ▸ hpre
  have hstrip := @verify_valid_raw (stripZmmsDfHost host) hCoreStrip pkBytes proofBytes initState retAddr hValid hpreStrip
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL, hRet] at hlifted
  exact Eventually.mono hlifted fun st ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ => ⟨h1, h2, h3, h4, h5, hz, hd⟩

omit [Host] in
/-- Restricting `initState.dmem` to `verifyRegions` preserves `VerifyPre`. -/
theorem verifyPre_restrict [Labels] {stackSize : Nat} {pkReg proofReg : Reg64}
    {gotSyms : List Label} {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {initState : MachineData} {retAddr : Int64}
    (hpre : VerifyPre stackSize pkReg proofReg gotSyms pkBytes proofBytes initState retAddr) :
    VerifyPre stackSize pkReg proofReg gotSyms pkBytes proofBytes
      { initState with
        dmem := restrictMemory initState.dmem (verifyRegions stackSize pkReg proofReg gotSyms initState) }
      retAddr := by
  obtain ⟨hStackOk, hRetAddr, hLeafDom, hRoundConsts, hPkBuf, hProofBuf, hGotSlots⟩ := hpre
  let allowedRegions := verifyRegions stackSize pkReg proofReg gotSyms initState
  let confinedState : MachineData := { initState with dmem := restrictMemory initState.dmem allowedRegions }
  have hs : StackOk confinedState stackSize :=
    ⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [allowedRegions, verifyRegions, stackBottom, rspOf])⟩
  have hRetConfined : BytesAt confinedState.dmem (rspOf confinedState)
      (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)) := by
    intro i hi
    have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
    have haddr : rspOf initState + BitVec.ofNat 64 i =
        stackBottom initState stackSize + BitVec.ofNat 64 (stackSize + i) := by
      simp only [stackBottom]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory initState.dmem allowedRegions).get? (rspOf initState + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside initState.dmem (n := stackSize + retAddrSize)
      (by simp [allowedRegions, verifyRegions]) (by unfold retAddrSize; omega), ← haddr]
    exact hRetAddr i hi
  refine ⟨hs, hRetConfined,
    ReadOnlyBuf.restrict hLeafDom (by simp [verifyRegions, leafDomainSize]),
    ReadOnlyBuf.restrict hRoundConsts (by simp [verifyRegions, roundConstsSize]),
    ReadOnlyBuf.restrict hPkBuf (by simp [verifyRegions, pkBytes.length_toList]),
    ReadOnlyBuf.restrict hProofBuf (by simp [verifyRegions, proofBytes.length_toList]),
    ⟨fun l hl => ?_, hGotSlots.2⟩⟩
  obtain ⟨hb, hn, hs', ha⟩ := hGotSlots.1 l hl
  refine ⟨hb.restrict ?_, hn, hs', ha⟩
  simp only [Int.toBytes_length]
  exact List.mem_append_right _ (List.mem_map_of_mem hl)

omit [Host] in
/-- **Memory-confined valid-argument correctness of x86-64 `vrf_verify`**. -/
theorem verify_valid_confined : VerifyValidConfined := by
  intro _ hCore pkBytes proofBytes initState retAddr hValid hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    verify_valid_correct hCore pkBytes proofBytes _ retAddr hValid (verifyPre_restrict hpre)⟩

end

end EthVRF.Proofs.X64.VrfVerify
