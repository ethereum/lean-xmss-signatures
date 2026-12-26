module

public import EthVRF.Proofs.Arm.VrfVerifyBlocks
public import EthVRF.Proofs.Arm.Shake256
public import EthVRF.Statements.Arm
public import EthXmss.Proofs.Elf.Arm.Restrict
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Verified AArch64 `vrf_verify` for leanVRF

Proves:
- `verify_invalid`: invalid pointer/length rejection (`2..5`), confined to empty data memory
  (zero reads/writes) with full AAPCS64 callee-saved register and SP preservation.
- `verify_valid_correct` & `verify_valid_confined`: valid-argument functional correctness (`0` iff
  `LeanVrf.verify` accepts, else `1`), write framing (816-byte stack only), read/write confinement
  to the declared stack, inputs, and `.rodata` tables, and AAPCS64 ABI preservation.
-/

namespace EthVRF.Proofs.Arm.VrfVerify

open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.KeccakF
open EthVRF.Proofs.Arm.Update EthVRF.Proofs.Arm.FinalizeShake EthVRF.Proofs.Arm.Shake256
open EthVRF.Proofs.Common
open VrfAsm.Statement VrfAsm.Statement.Arm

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

private theorem same_region_sub [Labels] {env : Env} {S : SState} {m : MachineData}
    {r : Nat} {base : BitVec 64} {sz lo len : Nat}
    (hm : Match env S m) (hwf : env.WF) (hr : env.regions[r]? = some (base, sz))
    (hsz : lo + len ≤ sz)
    (hmem : S.mem.all (fun w => decide (w.r = r ∧ lo ≤ w.off ∧ w.off + w.n ≤ lo + len)) = true) :
    SameOutside env.mem0 m.dmem (InRange (base + BitVec.ofNat 64 lo) len) := by
  have hnwBase : base.toNat + sz ≤ 2 ^ 64 := hwf.noWrap r base sz hr
  intro p hp
  exact hm.get?_mem0 hwf fun ⟨w, hw, b, sz', hb, h1, h2⟩ => by
    have hall := List.all_eq_true.mp hmem w hw
    simp only [decide_eq_true_eq] at hall
    rw [hall.1, hr] at hb; cases hb
    apply hp
    rw [inRange_iff (by rw [add_toNat (a := base) (by omega)]; omega), add_toNat (a := base) (by omega)]
    omega

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (EthXmss.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [EthXmss.Protocol.KeccakHash.wordBytes, hi]) = byteOf x i := by
  rw [byteOf_mod]; exact wordBytes_getElem x hi

private theorem bytesAt_wordAt_slot (slot : UInt64) {d : DataMem} {a : BitVec 64}
    (h : WordAt d a slot.toBitVec) :
    BytesAt d a (LeanVrf.littleEndian 8 slot.toNat) := by
  rw [littleEndian_8_eq_wordBytes slot]
  intro i hi
  have hi8 : i < 8 := by simpa [EthXmss.Protocol.KeccakHash.wordBytes] using hi
  have hb := h i (by simp [hi8])
  simp only [List.getElem_map, List.getElem_range] at hb
  rw [hb, ← wordBytes_getElem_eq_byteOf slot.toBitVec hi8]

private theorem bytesOf_eq_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} {n : Nat}
    (hb : BytesAt d a bs) (hl : bs.length = n) :
    EthXmss.Model.Arm.bytesOf d a n = bs := by
  apply List.ext_getElem (by simp [EthXmss.Model.Arm.bytesOf, hl])
  intro i hi1 hi2
  simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
  rw [hb i hi2, Option.getD_some]

private theorem ReadOnlyBuf.restrict {d : DataMem} {addr : BitVec 64} {bytes : List UInt8}
    {initState : MachineData} {stackSize : Nat}
    (h : ReadOnlyBuf d addr bytes initState stackSize)
    {areas : List (BitVec 64 × Nat)} (ha : (addr, bytes.length) ∈ areas) :
    ReadOnlyBuf (restrictMemory d areas) addr bytes { initState with dmem := restrictMemory d areas } stackSize :=
  ⟨h.1.restrict ha, h.2.1, h.2.2⟩

private theorem shr1_iter (slot : BitVec 64) (lvl : Nat) :
    evalUBFM (w := .W64) (slot >>> lvl) 1 63 = slot >>> (lvl + 1) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : slot.toNat / (2 ^ lvl * 2) < 2 ^ 63 := by
    have := slot.isLt
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ lvl ≥ 1 := Nat.one_le_two_pow
    omega
  simp [evalUBFM, BitVec.take, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]
  rw [Nat.mod_eq_of_lt (by omega : slot.toNat / (2 ^ lvl * 2) < 9223372036854775808),
    Nat.mod_eq_of_lt (by omega)]

private theorem checkedErrorCode_none_spec {pk pkLen pf pfLen : BitVec 64}
    (h : checkedErrorCode pk pkLen pf pfLen = none) :
    pkLen = 40#64 ∧ pk ≠ 0#64 ∧ pfLen = 1320#64 ∧ pf ≠ 0#64 := by
  unfold checkedErrorCode at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  exact ⟨Classical.not_not.mp h3, h2, Classical.not_not.mp h6, h5⟩

private theorem ret_err [Host] {k blkOff code : Nat} (hp : Placed VrfVerify.code k)
    {blk : List Directive} {S' : SState}
    (hInfix : blk.IsInfixAt VrfVerify.code blkOff) (hne : blk ≠ [])
    (hExec : exec blk sNil = some (S', .ret))
    (hX0 : S'.reg .X0 = some (.lit code))
    (hMem : S'.mem = [])
    (hSp : S'.sp = .sp)
    (hCal : ∀ r, calleeSaved r = true → S'.reg r = some (.reg r))
    (hX30 : S'.reg .X30 = some (.reg .X30))
    {s m : MachineData}
    (hd : m.dmem = s.dmem) (hsp : m.regs.SP = s.regs.SP) (hx30 : m.regs.X30 = s.regs.X30)
    (hcal : ∀ r, calleeSaved r = true → m.regs.getXReg r = s.regs.getXReg r) :
    Eventually (step1 Host.exe)
      (fun finalState =>
        finalState.pc = retOf s ∧
        finalState.data.regs.X0 = UInt64.ofNat code ∧
        finalState.data.dmem = s.dmem ∧
        Saved s finalState.data)
      ⟨m, Host.addrOf (k + blkOff)⟩ := by
  refine exec_at (infix_of hInfix hne hp) hExec (Env.wf_nil _) rfl (match_nil _) fun st' hm' hpc' => .done _ ?_
  have hd' : st'.data.dmem = s.dmem := (hm'.dmem_eq (Env.wf_nil _) hMem).trans hd
  refine ⟨?_, ?_, hd', ?_, ?_, fun _ h => by rw [hd']; exact h⟩
  · have hx30' : st'.data.regs.X30 = s.regs.X30 :=
      (Match.reg_eq (r := .X30) (match_nil _) hm' rfl hX30).trans hx30
    simp only [PcOk] at hpc'; rw [hpc', retOf, retOf, hx30']
  · apply UInt64.eq_of_toBitVec_eq
    have h := hm'.regs .X0 _ hX0; sym_simp at h; exact h
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    all_goals exact (Match.reg_eq (r := _) (match_nil _) hm' rfl (hCal _ hr)).trans (hcal _ hr)
  · exact (Match.sp_eq (match_nil _) hm' hSp).trans hsp

/-- **Invalid pointer/length rejection by AArch64 `vrf_verify`**, confined to empty `dmem`. -/
theorem verify_invalid : VerifyInvalid := by
  intro host ⟨k, hp⟩ initState errCode hErr
  let s : MachineData := { initState with dmem := restrictMemory initState.dmem [] }
  refine ⟨fun addr => restrictMemory_outside initState.dmem (by simp [ReadRegions]), ?_⟩
  rw [hp.label VrfVerify.entry_at, show VrfVerify.entryOffset = 0 from rfl, Nat.add_zero]
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  -- b0: cbz x1, .LVrfVerify_9 (3)
  refine exec_at (infix_of VrfVerify.b0_in_code (by decide) hp) vrf_b0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  dsimp only [s] at hd0 hsp0 hregs0 hpc0
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg] at hpc0
  by_cases hx1 : initState.regs.X1.toBitVec = 0#64
  · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1] at hErr; exact hErr.symm
    subst hcode; simp only [hx1, beq_self_eq_true, ↓reduceIte] at hpc0
    have hpc0' := hpc0.trans (hp.label VrfVerify.label_9_at)
    have hst : st0 = ⟨st0.data, Host.addrOf (k + VrfVerify.b14Offset)⟩ := by cases st0; congr
    rw [hst]
    exact ret_err hp VrfVerify.b14_in_code (by decide) vrf_b14 rfl rfl rfl
      (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd0 hsp0 (hregs0 .X30) (fun r _ => hregs0 r)
  · have hx1b : (initState.regs.X1.toBitVec == 0#64) = false := beq_false_of_ne hx1
    simp only [hx1b, Bool.false_eq_true, ↓reduceIte] at hpc0
    -- b1: cbz x0, .LVrfVerify_10 (2)
    refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 (Env.wf_nil _)
      (by rw [hpc0, Nat.add_assoc, show VrfVerify.b0Offset + VrfVerify.b0.length = VrfVerify.b1Offset by decide])
      (match_nil _) fun st1 hm1 hpc1 => ?_
    have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
    have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
    simp only [PcOk] at hpc1; sym_simp at hpc1
    simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = initState.regs.X0 from hregs0 .X0] at hpc1
    by_cases hx0 : initState.regs.X0.toBitVec = 0#64
    · have hcode : errCode = 2 := by unfold checkedErrorCode at hErr; simp [hx1, hx0] at hErr; exact hErr.symm
      subst hcode; simp only [hx0, beq_self_eq_true, ↓reduceIte] at hpc1
      have hpc1' := hpc1.trans (hp.label VrfVerify.label_10_at)
      have hst : st1 = ⟨st1.data, Host.addrOf (k + VrfVerify.b15Offset)⟩ := by cases st1; congr
      rw [hst]
      exact ret_err hp VrfVerify.b15_in_code (by decide) vrf_b15 rfl rfl rfl
        (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd1 hsp1 (hregs1 .X30) (fun r _ => hregs1 r)
    · have hx0b : (initState.regs.X0.toBitVec == 0#64) = false := beq_false_of_ne hx0
      simp only [hx0b, Bool.false_eq_true, ↓reduceIte] at hpc1
      -- b2: cmp x1, #40; b.ne .LVrfVerify_9 (3)
      refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 (Env.wf_nil _)
        (by rw [hpc1, Nat.add_assoc, VrfVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
      have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
      have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
      simp only [PcOk] at hpc2; sym_simp at hpc2
      simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = initState.regs.X1 from hregs1 .X1] at hpc2
      by_cases hpk40 : initState.regs.X1.toBitVec ≠ 40#64
      · have hcode : errCode = 3 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40] at hErr; exact hErr.symm
        subst hcode; have hne : (!(initState.regs.X1.toBitVec == 40#64)) = true := by rw [beq_false_of_ne hpk40]; rfl
        simp only [hne, ↓reduceIte] at hpc2
        have hpc2' := hpc2.trans (hp.label VrfVerify.label_9_at)
        have hst : st2 = ⟨st2.data, Host.addrOf (k + VrfVerify.b14Offset)⟩ := by cases st2; congr
        rw [hst]
        exact ret_err hp VrfVerify.b14_in_code (by decide) vrf_b14 rfl rfl rfl
          (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd2 hsp2 (hregs2 .X30) (fun r _ => hregs2 r)
      · have hpk40Eq : initState.regs.X1.toBitVec = 40#64 := Classical.not_not.mp hpk40
        simp only [hpk40Eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
        -- b3: cbz x4, .LVrfVerify_11 (5)
        refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 (Env.wf_nil _)
          (by rw [hpc2, Nat.add_assoc, VrfVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
        have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
        have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
        simp only [PcOk] at hpc3; sym_simp at hpc3
        simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X4 = initState.regs.X4 from hregs2 .X4] at hpc3
        by_cases hx4 : initState.regs.X4.toBitVec = 0#64
        · have hcode : errCode = 5 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx4] at hErr; exact hErr.symm
          subst hcode; simp only [hx4, beq_self_eq_true, ↓reduceIte] at hpc3
          have hpc3' := hpc3.trans (hp.label VrfVerify.label_11_at)
          have hst : st3 = ⟨st3.data, Host.addrOf (k + VrfVerify.b16Offset)⟩ := by cases st3; congr
          rw [hst]
          exact ret_err hp VrfVerify.b16_in_code (by decide) vrf_b16 rfl rfl rfl
            (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd3 hsp3 (hregs3 .X30) (fun r _ => hregs3 r)
        · have hx4b : (initState.regs.X4.toBitVec == 0#64) = false := beq_false_of_ne hx4
          simp only [hx4b, Bool.false_eq_true, ↓reduceIte] at hpc3
          -- b4: cbz x3, .LVrfVerify_12 (4)
          refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4 (Env.wf_nil _)
            (by rw [hpc3, Nat.add_assoc, VrfVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
          have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
          have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
          simp only [PcOk] at hpc4; sym_simp at hpc4
          simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X3 = initState.regs.X3 from hregs3 .X3] at hpc4
          by_cases hx3 : initState.regs.X3.toBitVec = 0#64
          · have hcode : errCode = 4 := by unfold checkedErrorCode at hErr; simp [hx1, hx0, hpk40, hx4, hx3] at hErr; exact hErr.symm
            subst hcode; simp only [hx3, beq_self_eq_true, ↓reduceIte] at hpc4
            have hpc4' := hpc4.trans (hp.label VrfVerify.label_12_at)
            have hst : st4 = ⟨st4.data, Host.addrOf (k + VrfVerify.b17Offset)⟩ := by cases st4; congr
            rw [hst]
            exact ret_err hp VrfVerify.b17_in_code (by decide) vrf_b17 rfl rfl rfl
              (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd4 hsp4 (hregs4 .X30) (fun r _ => hregs4 r)
          · have hx3b : (initState.regs.X3.toBitVec == 0#64) = false := beq_false_of_ne hx3
            simp only [hx3b, Bool.false_eq_true, ↓reduceIte] at hpc4
            -- b5: cmp x4, #1320; b.ne .LVrfVerify_11 (5)
            have hpf1320 : initState.regs.X4.toBitVec ≠ 1320#64 := by
              intro heq; unfold checkedErrorCode at hErr
              simp [hx1, hx0, hpk40, hx3, heq] at hErr
            have hcode : errCode = 5 := by
              unfold checkedErrorCode at hErr
              simp [hx1, hx0, hpk40, hx4, hx3, hpf1320] at hErr
              exact hErr.symm
            subst hcode
            refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 (Env.wf_nil _)
              (by rw [hpc4, Nat.add_assoc, VrfVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => ?_
            have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
            have hd5 := hd5'.trans hd4; have hsp5 := hsp5'.trans hsp4; have hregs5 := fun r => (hregs5' r).trans (hregs4 r)
            simp only [PcOk] at hpc5; sym_simp at hpc5
            simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X4 = initState.regs.X4 from hregs4 .X4] at hpc5
            have hne : (!(initState.regs.X4.toBitVec == 1320#64)) = true := by rw [beq_false_of_ne hpf1320]; rfl
            simp only [hne, ↓reduceIte] at hpc5
            have hpc5' := hpc5.trans (hp.label VrfVerify.label_11_at)
            have hst : st5 = ⟨st5.data, Host.addrOf (k + VrfVerify.b16Offset)⟩ := by cases st5; congr
            rw [hst]
            exact ret_err hp VrfVerify.b16_in_code (by decide) vrf_b16 rfl rfl rfl
              (fun r hr => by cases r <;> first | rfl | exact absurd hr (by decide)) rfl hd5 hsp5 (hregs5 .X30) (fun r _ => hregs5 r)

variable [Host]

/-- Loop invariant at `.LVrfVerify_7` (`b9Offset`) before level `lvl < 32`. -/
private structure ClimbInv (m0 : MachineData) (k : Nat)
    (proof : List UInt8) (lvl : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b9Offset)
  lt : lvl < 32
  sp : st.data.regs.SP.toBitVec = stackBelow m0 192
  x19 : st.data.regs.X19.toBitVec = m0.regs.X2.toBitVec >>> lvl
  x20 : st.data.regs.X20.toBitVec = m0.regs.X0.toBitVec
  x21 : st.data.regs.X21.toBitVec = 40#64
  x22 : st.data.regs.X22.toBitVec = m0.regs.X3.toBitVec + BitVec.ofNat 64 (40 + 40 * lvl)
  x23 : st.data.regs.X23.toBitVec = stackBelow m0 192
  x24 : st.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl)
  x25_29 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  cur : BytesAt st.data.dmem (stackBelow m0 192)
    (climbTo (LeanVrf.leaf (proof.take 40) m0.regs.X2.toNat) m0.regs.X2.toNat proof lvl)
  saved :
    WordAt st.data.dmem (stackBelow m0 192 + 128#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 144#64) m0.regs.X24.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 152#64) m0.regs.X23.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 160#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 168#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 176#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 184#64) m0.regs.X19.toBitVec
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

/-- State at `b12Offset` after all 32 climb iterations. -/
private structure AfterClimb (m0 : MachineData) (k : Nat)
    (proof : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + VrfVerify.b12Offset)
  sp : st.data.regs.SP.toBitVec = stackBelow m0 192
  x20 : st.data.regs.X20.toBitVec = m0.regs.X0.toBitVec
  x25_29 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  root : BytesAt st.data.dmem (stackBelow m0 192)
    (climbTo (LeanVrf.leaf (proof.take 40) m0.regs.X2.toNat) m0.regs.X2.toNat proof 32)
  saved :
    WordAt st.data.dmem (stackBelow m0 192 + 128#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 144#64) m0.regs.X24.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 152#64) m0.regs.X23.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 160#64) m0.regs.X22.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 168#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 176#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 192 + 184#64) m0.regs.X19.toBitVec
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 vrfStackSize) vrfStackSize)
  kept : Kept m0.dmem st.data.dmem

variable {k : Nat}

/-- Step through `b0..b5` when all pointer/length checks pass (`checkedErrorCode = none`),
arriving at `b6Offset` with unchanged state. -/
private theorem checks_pass (hp : Placed VrfVerify.code k) {m0 : MachineData}
    (hValid : checkedErrorCode m0.regs.X0.toBitVec m0.regs.X1.toBitVec
      m0.regs.X3.toBitVec m0.regs.X4.toBitVec = none) :
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Host.addrOf (k + VrfVerify.b6Offset) ∧
      st.data.dmem = m0.dmem ∧
      st.data.regs.SP = m0.regs.SP ∧
      (∀ r, st.data.regs.getXReg r = m0.regs.getXReg r))
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨hx1_40, hx0Ne, hx4_1320, hx3Ne⟩ := checkedErrorCode_none_spec hValid
  have hx1Ne : m0.regs.X1.toBitVec ≠ 0#64 := by rw [hx1_40]; decide
  have hx4Ne : m0.regs.X4.toBitVec ≠ 0#64 := by rw [hx4_1320]; decide
  have hkeepAll : ∀ {st1 st2 : MachineData} {S : SState} (hm : Match (Env.ofMachine st1 []) S st2),
      (∀ r, S.reg r = some (.reg r)) → S.sp = .sp → S.mem = [] →
      st2.dmem = st1.dmem ∧ st2.regs.SP = st1.regs.SP ∧
      (∀ r, st2.regs.getXReg r = st1.regs.getXReg r) := fun hm hr hsp hmem =>
    ⟨hm.dmem_eq (Env.wf_nil _) hmem, Match.sp_eq (match_nil _) hm hsp,
     fun r => Match.reg_eq (r := r) (match_nil _) hm (by cases r <;> rfl) (hr r)⟩
  rw [hp.label VrfVerify.entry_at, show VrfVerify.entryOffset = 0 from rfl, Nat.add_zero]
  refine exec_at (infix_of VrfVerify.b0_in_code (by decide) hp) vrf_b0 (Env.wf_nil _) rfl (match_nil _)
    fun st0 hm0 hpc0 => ?_
  have ⟨hd0, hsp0, hregs0⟩ := hkeepAll hm0 (fun r => by cases r <;> rfl) rfl rfl
  simp only [PcOk] at hpc0; sym_simp at hpc0
  simp only [Env.ofMachine_regs, Reg64s.getXReg, beq_false_of_ne hx1Ne, Bool.false_eq_true, ↓reduceIte] at hpc0
  refine exec_at (infix_of VrfVerify.b1_in_code (by decide) hp) vrf_b1 (Env.wf_nil _)
    (by rw [hpc0, Nat.add_assoc, show VrfVerify.b0Offset + VrfVerify.b0.length = VrfVerify.b1Offset by decide])
    (match_nil _) fun st1 hm1 hpc1 => ?_
  have ⟨hd1', hsp1', hregs1'⟩ := hkeepAll hm1 (fun r => by cases r <;> rfl) rfl rfl
  have hd1 := hd1'.trans hd0; have hsp1 := hsp1'.trans hsp0; have hregs1 := fun r => (hregs1' r).trans (hregs0 r)
  simp only [PcOk] at hpc1; sym_simp at hpc1
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st0.data.regs.X0 = m0.regs.X0 from hregs0 .X0,
    beq_false_of_ne hx0Ne, Bool.false_eq_true, ↓reduceIte] at hpc1
  refine exec_at (infix_of VrfVerify.b2_in_code (by decide) hp) vrf_b2 (Env.wf_nil _)
    (by rw [hpc1, Nat.add_assoc, VrfVerify.b1_next]) (match_nil _) fun st2 hm2 hpc2 => ?_
  have ⟨hd2', hsp2', hregs2'⟩ := hkeepAll hm2 (fun r => by cases r <;> rfl) rfl rfl
  have hd2 := hd2'.trans hd1; have hsp2 := hsp2'.trans hsp1; have hregs2 := fun r => (hregs2' r).trans (hregs1 r)
  simp only [PcOk] at hpc2; sym_simp at hpc2
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st1.data.regs.X1 = m0.regs.X1 from hregs1 .X1,
    hx1_40, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (infix_of VrfVerify.b3_in_code (by decide) hp) vrf_b3 (Env.wf_nil _)
    (by rw [hpc2, Nat.add_assoc, VrfVerify.b2_next]) (match_nil _) fun st3 hm3 hpc3 => ?_
  have ⟨hd3', hsp3', hregs3'⟩ := hkeepAll hm3 (fun r => by cases r <;> rfl) rfl rfl
  have hd3 := hd3'.trans hd2; have hsp3 := hsp3'.trans hsp2; have hregs3 := fun r => (hregs3' r).trans (hregs2 r)
  simp only [PcOk] at hpc3; sym_simp at hpc3
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st2.data.regs.X4 = m0.regs.X4 from hregs2 .X4,
    beq_false_of_ne hx4Ne, Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (infix_of VrfVerify.b4_in_code (by decide) hp) vrf_b4 (Env.wf_nil _)
    (by rw [hpc3, Nat.add_assoc, VrfVerify.b3_next]) (match_nil _) fun st4 hm4 hpc4 => ?_
  have ⟨hd4', hsp4', hregs4'⟩ := hkeepAll hm4 (fun r => by cases r <;> rfl) rfl rfl
  have hd4 := hd4'.trans hd3; have hsp4 := hsp4'.trans hsp3; have hregs4 := fun r => (hregs4' r).trans (hregs3 r)
  simp only [PcOk] at hpc4; sym_simp at hpc4
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st3.data.regs.X3 = m0.regs.X3 from hregs3 .X3,
    beq_false_of_ne hx3Ne, Bool.false_eq_true, ↓reduceIte] at hpc4
  refine exec_at (infix_of VrfVerify.b5_in_code (by decide) hp) vrf_b5 (Env.wf_nil _)
    (by rw [hpc4, Nat.add_assoc, VrfVerify.b4_next]) (match_nil _) fun st5 hm5 hpc5 => .done _ ?_
  have ⟨hd5', hsp5', hregs5'⟩ := hkeepAll hm5 (fun r => by cases r <;> rfl) rfl rfl
  simp only [PcOk] at hpc5; sym_simp at hpc5
  simp only [Env.ofMachine_regs, Reg64s.getXReg, show st4.data.regs.X4 = m0.regs.X4 from hregs4 .X4,
    hx4_1320, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc5
  exact ⟨by rw [hpc5, Nat.add_assoc, VrfVerify.b5_next], hd5'.trans hd4, hsp5'.trans hsp4,
    fun r => (hregs5' r).trans (hregs4 r)⟩

/-- Phase 1: `b0..b5` (valid checks), `b6` (prologue + leaf `shake256`), `b7` (`memcpy` leaf -> `cur`),
`b8` (`w24 := 1280`), reaching `ClimbInv 0`. -/
private theorem setup_phase (hp : Placed VrfVerify.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hshake : ∀ parts, Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts))
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hValid : checkedErrorCode m0.regs.X0.toBitVec m0.regs.X1.toBitVec
      m0.regs.X3.toBitVec m0.regs.X4.toBitVec = none)
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) pkBytes proofBytes m0) :
    Eventually (step1 Host.exe) (ClimbInv m0 k proofBytes.toList 0)
      ⟨m0, Labels.label VrfVerify.entryLabel⟩ := by
  obtain ⟨hstk, ⟨hldB, hldNw, hldAp⟩, ⟨hrcB, hrcNw, hrcAp⟩,
          _, ⟨hpfB, hpfNw, hpfAp⟩⟩ := id hpre
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hldLen : leafDomainBytes.length = 8 := by decide
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpfLen] at hpfNw hpfAp
  rw [hldLen] at hldNw hldAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, stackBottom] at hstk hldAp hrcAp hpfAp
  let pkPtr := m0.regs.X0.toBitVec
  let slot := m0.regs.X2
  let pfPtr := m0.regs.X3.toBitVec
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 192
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp816 : 816 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 816 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 816) (by simpa [UInt64.toNat_toBitVec] using hsp816)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 192) (by simpa [UInt64.toNat_toBitVec] using (show 192 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 192 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 816 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 192 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hldNw' : leafDomainAddr.toNat + 8 ≤ 2 ^ 64 := hldNw
  have hrcNw' : roundConstsAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 816 ≤ pfPtr.toNat := hpfAp
  have hldAp' : leafDomainAddr.toNat + 8 ≤ sb.toNat ∨ sb.toNat + 816 ≤ leafDomainAddr.toNat := hldAp
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 816 ≤ roundConstsAddr.toNat := hrcAp
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 192 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (624 + i) (by show 624 + i < 816; omega))
    change (d.get? (sb + BitVec.ofNat 64 (624 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (624 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  have hliftSaved : ∀ {d1 d2 : DataMem},
      (∀ o, 128 ≤ o → o < 192 → o < 136 ∨ 144 ≤ o →
        d2.get? (frm + BitVec.ofNat 64 o) = d1.get? (frm + BitVec.ofNat 64 o)) →
      (WordAt d1 (frm + 128#64) m0.regs.X30.toBitVec ∧
       WordAt d1 (frm + 144#64) m0.regs.X24.toBitVec ∧
       WordAt d1 (frm + 152#64) m0.regs.X23.toBitVec ∧
       WordAt d1 (frm + 160#64) m0.regs.X22.toBitVec ∧
       WordAt d1 (frm + 168#64) m0.regs.X21.toBitVec ∧
       WordAt d1 (frm + 176#64) m0.regs.X20.toBitVec ∧
       WordAt d1 (frm + 184#64) m0.regs.X19.toBitVec) →
      (WordAt d2 (frm + 128#64) m0.regs.X30.toBitVec ∧
       WordAt d2 (frm + 144#64) m0.regs.X24.toBitVec ∧
       WordAt d2 (frm + 152#64) m0.regs.X23.toBitVec ∧
       WordAt d2 (frm + 160#64) m0.regs.X22.toBitVec ∧
       WordAt d2 (frm + 168#64) m0.regs.X21.toBitVec ∧
       WordAt d2 (frm + 176#64) m0.regs.X20.toBitVec ∧
       WordAt d2 (frm + 184#64) m0.regs.X19.toBitVec) := by
    intro d1 d2 heq ⟨w0, w1, w2, w3, w4, w5, w6⟩
    have lw : ∀ {o : Nat} {v : BitVec 64}, 128 ≤ o → o + 8 ≤ 192 → (o + 8 ≤ 136 ∨ 144 ≤ o) →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v :=
      fun {o} {v} h1 h2 h3 w i hi => by
        simp only [List.length_map, List.length_range] at hi
        rw [addr_add, heq (o + i) (by omega) (by omega) (by omega), ← addr_add]
        exact w i (by simp [hi])
    exact ⟨lw (by decide) (by decide) (by decide) w0, lw (by decide) (by decide) (by decide) w1,
      lw (by decide) (by decide) (by decide) w2, lw (by decide) (by decide) (by decide) w3,
      lw (by decide) (by decide) (by decide) w4, lw (by decide) (by decide) (by decide) w5,
      lw (by decide) (by decide) (by decide) w6⟩
  -- Step 0: b0..b5
  refine Eventually.bind (checks_pass hp hValid) fun stC ⟨hpc6, hdC, hspC, hregsC⟩ => ?_
  -- Step 1: b6 (sub sp, #192; save regs + slot; build 3-part slice at [frm+40..88); call shake256)
  let env6 := Env.ofMachine stC.data [(frm, 192)]
  have hwf6 : env6.WF := Env.wf_of ⟨⟨fun i hi => by show (stC.data.dmem.get? _).isSome = true; rw [hdC]; exact hfrmMap m0.dmem (fun _ h => h) i hi, hfrmNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm6 : Match env6 sB6 stC.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (by rw [hspC]; exact (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b6_in_code (by decide) hp) vrf_b6 hwf6 hpc6 hm6
    fun st6 hm6' hpc6' => ?_
  have hb6_0 : env6.regions[0]? = some (frm, 192) := rfl
  have hsame6_C : SameOutside stC.data.dmem st6.data.dmem (InRange (frm + 40#64) 152) :=
    same_region_sub hm6' hwf6 hb6_0 (lo := 40) (len := 152) (by decide) (by decide)
  have hsame6 : SameOutside m0.dmem st6.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame6_C p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)), hdC]
  have hke6 : Kept m0.dmem st6.data.dmem := fun p hp' =>
    hm6'.kept hwf6 p (by dsimp only [env6, Env.ofMachine]; rw [hdC]; exact hp')
  have hsp6 : st6.data.regs.SP.toBitVec = frm := (hm6'.sp).trans (BitVec.add_zero frm)
  have hx0_6 : st6.data.regs.X0.toBitVec = frm + 40#64 := by
    have h := hm6'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_6 : st6.data.regs.X1.toNat = 3 := by
    have h := hm6'.regs .X1 _ rfl; sym_simp at h
    show (st6.data.regs.getXReg .X1).toBitVec.toNat = 3; rw [h]; rfl
  have hx2_6 : st6.data.regs.X2.toBitVec = frm + 88#64 := by
    have h := hm6'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_6 : st6.data.regs.X19 = slot := UInt64.eq_of_toBitVec_eq (by
    have h := hm6'.regs .X19 _ rfl; sym_simp at h
    show (st6.data.regs.getXReg .X19).toBitVec = m0.regs.X2.toBitVec
    rw [h, Env.ofMachine_regs, hregsC .X2]; rfl)
  have hx20_6 : st6.data.regs.X20.toBitVec = pkPtr := by
    have h := hm6'.regs .X20 _ rfl; sym_simp at h
    show (st6.data.regs.getXReg .X20).toBitVec = pkPtr
    rw [h, Env.ofMachine_regs, hregsC .X0]; rfl
  have hx21_6 : st6.data.regs.X21.toBitVec = 40#64 := by
    have h := hm6'.regs .X21 _ rfl; sym_simp at h; exact h
  have hx22_6 : st6.data.regs.X22.toBitVec = pfPtr + 40#64 := by
    have h := hm6'.regs .X22 _ rfl; sym_simp at h
    show (st6.data.regs.getXReg .X22).toBitVec = pfPtr + 40#64
    rw [h, Env.ofMachine_regs, hregsC .X3]; rfl
  have hx25_29_6 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st6.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm6 hm6' rfl rfl).trans (hregsC _)
  have hslots6 :
      WordAt st6.data.dmem (frm + 128#64) m0.regs.X30.toBitVec ∧
      WordAt st6.data.dmem (frm + 144#64) m0.regs.X24.toBitVec ∧
      WordAt st6.data.dmem (frm + 152#64) m0.regs.X23.toBitVec ∧
      WordAt st6.data.dmem (frm + 160#64) m0.regs.X22.toBitVec ∧
      WordAt st6.data.dmem (frm + 168#64) m0.regs.X21.toBitVec ∧
      WordAt st6.data.dmem (frm + 176#64) m0.regs.X20.toBitVec ∧
      WordAt st6.data.dmem (frm + 184#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X30]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X24]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X23]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X22]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X21]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X20]; rfl),
     wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X19]; rfl)⟩
  -- Prepare Shake256Pre for leaf: [(leafDomainAddr, leafDomain), (pfPtr, secret), (frm+136, slotLe)]
  let secret := proofBytes.toList.take 40
  have hsecLen : secret.length = 40 := by simp [secret, hpfLen]
  let slotLe := LeanVrf.littleEndian 8 slot.toNat
  have hslotLeLen : slotLe.length = 8 := by simp [slotLe, LeanVrf.littleEndian]
  let leafParts : List (BitVec 64 × List UInt8) :=
    [(leafDomainAddr, LeanVrf.leafDomain), (pfPtr, secret), (frm + 136#64, slotLe)]
  have hsbShk : stackBelow st6.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st6.data.regs.SP.toBitVec - 624#64).toNat = sb.toNat
    rw [hsp6, sub_toNat (by omega)]; omega
  have hslot6 : BytesAt st6.data.dmem (frm + 136#64) slotLe := by
    apply bytesAt_wordAt_slot slot
    exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by
      sym_simp; rw [Env.ofMachine_regs, hregsC .X2]; rfl)
  have hsec6 : BytesAt st6.data.dmem pfPtr secret := fun i hi => by
    have hi40 : i < 40 := by rwa [hsecLen] at hi
    rw [hsame6 _ (by rw [inRange_iff hsbNw, add_toNat (a := pfPtr) (by omega)]; omega)]
    have hb := hpfB i (by rw [hpfLen]; omega)
    simpa only [secret, List.getElem_take] using hb
  have hld6 : BytesAt st6.data.dmem leafDomainAddr LeanVrf.leafDomain := fun i hi => by
    have hi8 : i < 8 := by simpa [LeanVrf.leafDomain] using hi
    rw [hsame6 _ (by rw [inRange_iff hsbNw, add_toNat (a := leafDomainAddr) (by omega)]; omega)]
    exact (hldB i (by rw [hldLen]; exact hi8)).trans (by simp [leafDomainBytes_eq])
  have hshkPre1 : Shake256Pre leafParts st6.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st6.data 624 = sb := hsbShk
    refine ⟨.inr rfl, by rw [hx1_6]; rfl,
      by intro p hp'; simp only [leafParts, List.mem_cons, List.not_mem_nil, or_false] at hp'
         rcases hp' with rfl | rfl | rfl <;> simp [LeanVrf.leafDomain, hsecLen, hslotLeLen],
      by simp [leafParts, LeanVrf.leafDomain, hsecLen, hslotLeLen],
      ⟨by show st6.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp6]; exact hfrmAl,
       by show 624 ≤ st6.data.regs.SP.toBitVec.toNat; rw [hsp6]; omega, fun i hi => by
         show (st6.data.dmem.get? (stackBelow st6.data 624 + BitVec.ofNat 64 i)).isSome = true
         rw [hsbShk']; exact hke6 _ (hstk.2.2 i (by show i < 816; omega))⟩,
      ⟨fun i hi => by
         have hi192 : i < 192 := by rwa [← roundConstsBytes_eq, roundConstsBytes_length] at hi
         rw [show vrfRcAddr = roundConstsAddr from rfl,
             hsame6 _ (by rw [inRange_iff hsbNw, add_toNat (a := roundConstsAddr) (by omega)]; omega)]
         exact (hrcB i (by rw [hrcLen]; exact hi192)).trans (by simp [roundConstsBytes_eq]),
       hrcNw, by rw [show vrfRcAddr = roundConstsAddr from rfl, hsbShk']; unfold Apart; omega⟩,
      by rw [hx0_6]; show NoWrap (frm + 40#64) (16 * 3); unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx0_6, hsbShk']; show Apart (frm + 40#64) (16 * 3) sb 624; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega,
      fun idx hidx => ?_,
      by rw [hx2_6]; intro i hi; rw [addr_add]; exact hfrmMap st6.data.dmem hke6 (88 + i) (by omega),
      by rw [hx2_6]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx2_6, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
    have hidx3 : idx < 3 := hidx
    interval_cases idx
    · dsimp only [leafParts, List.getElem_cons_zero]
      have hldL : LeanVrf.leafDomain.length = 8 := by decide
      refine ⟨by rw [hx0_6, BitVec.add_zero]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp),
        by rw [hx0_6, addr_add, hldL]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp),
        hld6, by rw [hldL]; exact hldNw, by rw [hldL, hsbShk']; unfold Apart; omega⟩
    · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_6, addr_add]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rw [Env.ofMachine_regs, hregsC .X3]; rfl),
        by rw [hx0_6, addr_add, hsecLen]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp),
        hsec6, by rw [hsecLen]; unfold NoWrap; omega, by rw [hsecLen, hsbShk']; unfold Apart; omega⟩
    · dsimp only [leafParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_6, addr_add]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp; rfl),
        by rw [hx0_6, addr_add, hslotLeLen]; exact wordAt_of_eq (wordAt_write hm6' hb6_0 (by decide) rfl) (by sym_simp),
        hslot6, by rw [hslotLeLen]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
        by rw [hslotLeLen, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
  refine call_then hpc6' (hshake leafParts) hshkPre1 fun st7 hpc7 hshkPost1 => ?_
  obtain ⟨hleaf7, hsame7_6, hsav7⟩ := hshkPost1
  rw [hx2_6] at hleaf7
  rw [hx2_6, hsbShk] at hsame7_6
  dsimp only [shake256Stack] at hsame7_6
  have hleafEq : LeanVrf.shake40 (leafParts.flatMap Prod.snd) = LeanVrf.leaf secret slot.toNat := by
    simp only [leafParts, List.flatMap_cons, List.flatMap_nil, List.append_nil, LeanVrf.leaf, slotLe, List.append_assoc]
  rw [hleafEq] at hleaf7
  have hleafLen : (LeanVrf.leaf secret slot.toNat).length = 40 := by
    unfold LeanVrf.leaf
    exact length_shake40_short (by simp [LeanVrf.leafDomain, hsecLen, LeanVrf.littleEndian])
  have hpc7' : st7.pc = Host.addrOf (k + VrfVerify.b7Offset) := by
    rw [hpc7, Nat.add_assoc, show VrfVerify.b6Offset + VrfVerify.b6.length = VrfVerify.b7Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hx19_7 : st7.data.regs.X19 = slot := (hsav7.1 .X19 (by decide)).trans hx19_6
  have hx20_7 : st7.data.regs.X20.toBitVec = pkPtr := by
    show (st7.data.regs.getXReg .X20).toBitVec = _; rw [hsav7.1 .X20 (by decide)]; exact hx20_6
  have hx21_7 : st7.data.regs.X21.toBitVec = 40#64 := by
    show (st7.data.regs.getXReg .X21).toBitVec = _; rw [hsav7.1 .X21 (by decide)]; exact hx21_6
  have hx22_7 : st7.data.regs.X22.toBitVec = pfPtr + 40#64 := by
    show (st7.data.regs.getXReg .X22).toBitVec = _; rw [hsav7.1 .X22 (by decide)]; exact hx22_6
  have hx25_29_7 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st7.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav7.1 _ (by decide)).trans (hx25_29_6 _ (by simp))
  have hsame7 : SameOutside m0.dmem st7.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame7_6 p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; rw [inRange_iff hsbNw]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw]; omega)),
      hsame6 p hp']
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (hke6 p hp')
  -- Step 2: b7 (call memcpy(frm, frm + 88, 40) -> cur, x23 := frm)
  let env7 := Env.ofMachine st7.data [(frm, 192)]
  have hwf7 : env7.WF := Env.wf_of ⟨⟨hfrmMap st7.data.dmem hke7, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm7 : Match env7 sFrm st7.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp7.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b7_in_code (by decide) hp) vrf_b7 hwf7 hpc7' hm7
    fun st7b hm7' hpc7b => ?_
  have hd7b : st7b.data.dmem = st7.data.dmem := hm7'.dmem_eq hwf7 rfl
  have hsp7b : st7b.data.regs.SP.toBitVec = frm := (hm7'.sp).trans (BitVec.add_zero frm)
  have hx0_7b : st7b.data.regs.X0.toBitVec = frm := (hm7'.regs .X0 _ rfl).trans (BitVec.add_zero frm)
  have hx1_7b : st7b.data.regs.X1.toBitVec = frm + 88#64 := by
    have h := hm7'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_7b : st7b.data.regs.X2.toNat = 40 := by
    have h := hm7'.regs .X2 _ rfl; sym_simp at h
    show (st7b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_7b : st7b.data.regs.X19 = slot := (Match.reg_eq (r := .X19) hm7 hm7' rfl rfl).trans hx19_7
  have hx20_7b : st7b.data.regs.X20.toBitVec = pkPtr := by
    have h : st7b.data.regs.X20 = st7.data.regs.X20 := Match.reg_eq (r := .X20) hm7 hm7' rfl rfl; rw [h, hx20_7]
  have hx21_7b : st7b.data.regs.X21.toBitVec = 40#64 := by
    have h : st7b.data.regs.X21 = st7.data.regs.X21 := Match.reg_eq (r := .X21) hm7 hm7' rfl rfl; rw [h, hx21_7]
  have hx22_7b : st7b.data.regs.X22.toBitVec = pfPtr + 40#64 := by
    have h : st7b.data.regs.X22 = st7.data.regs.X22 := Match.reg_eq (r := .X22) hm7 hm7' rfl rfl; rw [h, hx22_7]
  have hx23_7b : st7b.data.regs.X23.toBitVec = frm := (hm7'.regs .X23 _ rfl).trans (BitVec.add_zero frm)
  have hx25_29_7b : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st7b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm7 hm7' rfl rfl).trans (hx25_29_7 _ (by simp))
  have hmc7 : MemcpyPre st7b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st7b.data.dmem st7b.data.regs.X0.toBitVec st7b.data.regs.X2.toNat
      rw [hd7b, hx0_7b, hx2_7b]; intro i hi; exact hfrmMap st7.data.dmem hke7 i (by omega)
    · show Mapped st7b.data.dmem st7b.data.regs.X1.toBitVec st7b.data.regs.X2.toNat
      rw [hd7b, hx1_7b, hx2_7b]; intro i hi; rw [addr_add]; exact hfrmMap st7.data.dmem hke7 (88 + i) (by omega)
    · show NoWrap st7b.data.regs.X0.toBitVec st7b.data.regs.X2.toNat; rw [hx0_7b, hx2_7b]; unfold NoWrap; omega
    · show NoWrap st7b.data.regs.X1.toBitVec st7b.data.regs.X2.toNat
      rw [hx1_7b, hx2_7b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show Apart st7b.data.regs.X0.toBitVec st7b.data.regs.X2.toNat st7b.data.regs.X1.toBitVec st7b.data.regs.X2.toNat
      rw [hx0_7b, hx1_7b, hx2_7b]; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc7b hmemcpy hmc7 fun st8 hpc8 hmcPost8 => ?_
  obtain ⟨-, hcur8', hsame8_7, hsav8⟩ := hmcPost8
  rw [hx0_7b, hx1_7b, hx2_7b, hd7b] at hcur8'
  rw [hx0_7b, hx2_7b, hd7b] at hsame8_7
  have hcur8 : BytesAt st8.data.dmem frm (LeanVrf.leaf secret slot.toNat) := by
    rw [bytesOf_eq_of_bytesAt hleaf7 hleafLen] at hcur8'; exact hcur8'
  have hpc8' : st8.pc = Host.addrOf (k + VrfVerify.b8Offset) := by
    rw [hpc8, Nat.add_assoc, show VrfVerify.b7Offset + VrfVerify.b7.length = VrfVerify.b8Offset by decide]
  have hsp8 : st8.data.regs.SP.toBitVec = frm := by rw [hsav8.2.1, hsp7b]
  have hx19_8 : st8.data.regs.X19 = slot := (hsav8.1 .X19 (by decide)).trans hx19_7b
  have hx20_8 : st8.data.regs.X20.toBitVec = pkPtr := by
    show (st8.data.regs.getXReg .X20).toBitVec = _; rw [hsav8.1 .X20 (by decide)]; exact hx20_7b
  have hx21_8 : st8.data.regs.X21.toBitVec = 40#64 := by
    show (st8.data.regs.getXReg .X21).toBitVec = _; rw [hsav8.1 .X21 (by decide)]; exact hx21_7b
  have hx22_8 : st8.data.regs.X22.toBitVec = pfPtr + 40#64 := by
    show (st8.data.regs.getXReg .X22).toBitVec = _; rw [hsav8.1 .X22 (by decide)]; exact hx22_7b
  have hx23_8 : st8.data.regs.X23.toBitVec = frm := by
    show (st8.data.regs.getXReg .X23).toBitVec = _; rw [hsav8.1 .X23 (by decide)]; exact hx23_7b
  have hx25_29_8 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st8.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav8.1 _ (by decide)).trans (hx25_29_7b _ (by simp))
  have hsame8 : SameOutside m0.dmem st8.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame8_7 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega)), hsame7 p hp']
  have hke8 : Kept m0.dmem st8.data.dmem := fun p hp' => hsav8.2.2 p (by rw [hd7b]; exact hke7 p hp')
  have hslots8 := hliftSaved (fun o ho1 ho2 _ => by
    rw [hsame8_7 _ (by rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)]; omega),
        hsame7_6 _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h1; omega
          · rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at h2; omega)]) hslots6
  -- Step 3: b8 (`mov w24, #1280`)
  refine exec_at (infix_of VrfVerify.b8_in_code (by decide) hp) vrf_b8 (Env.wf_nil _) hpc8' (match_nil _)
    fun st9 hm9 hpc9 => .done _ ?_
  have hd9 : st9.data.dmem = st8.data.dmem := hm9.dmem_eq (Env.wf_nil _) rfl
  refine ⟨by simp only [PcOk] at hpc9; rw [hpc9, Nat.add_assoc, show VrfVerify.b8Offset + VrfVerify.b8.length = VrfVerify.b9Offset by decide],
    by decide,
    by have h : st9.data.regs.SP = st8.data.regs.SP := Match.sp_eq (match_nil _) hm9 rfl; rw [h, hsp8],
    by have h : st9.data.regs.X19 = st8.data.regs.X19 := Match.reg_eq (r := .X19) (match_nil _) hm9 rfl rfl
       rw [h, hx19_8]; exact (BitVec.ushiftRight_zero _).symm,
    by have h : st9.data.regs.X20 = st8.data.regs.X20 := Match.reg_eq (r := .X20) (match_nil _) hm9 rfl rfl; rw [h, hx20_8],
    by have h : st9.data.regs.X21 = st8.data.regs.X21 := Match.reg_eq (r := .X21) (match_nil _) hm9 rfl rfl; rw [h, hx21_8],
    by have h : st9.data.regs.X22 = st8.data.regs.X22 := Match.reg_eq (r := .X22) (match_nil _) hm9 rfl rfl; rw [h, hx22_8],
    by have h : st9.data.regs.X23 = st8.data.regs.X23 := Match.reg_eq (r := .X23) (match_nil _) hm9 rfl rfl; rw [h, hx23_8],
    by have h := hm9.regs .X24 _ rfl; sym_simp at h; exact h,
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) (match_nil _) hm9 rfl rfl).trans (hx25_29_8 _ (by simp)),
    by rw [hd9]; exact hcur8,
    by rw [hd9]; exact hslots8,
    fun p hp' => by rw [hd9]; exact hsame8 p hp',
    fun p hp' => by rw [hd9]; exact hke8 p hp'⟩

/-- Phase 2: one iteration of the 32-level Merkle climb loop (`b9` + `shake256`, `b10` + `memcpy`, `b11`). -/
private theorem climb_step (hp : Placed VrfVerify.code k)
    (hmemcpy : Spec (Labels.label Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hshake : ∀ parts, Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts))
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) pkBytes proofBytes m0)
    {lvl : Nat} {st : MachineState} (hI : ClimbInv m0 k proofBytes.toList lvl st) :
    Eventually (step1 Host.exe)
      (fun st' => AfterClimb m0 k proofBytes.toList st' ∨ ClimbInv m0 k proofBytes.toList (lvl + 1) st') st := by
  obtain ⟨hstk, -, ⟨hrcB, hrcNw, hrcAp⟩, -, ⟨hpfB, hpfNw, hpfAp⟩⟩ := id hpre
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  have hrcLen : roundConstsBytes.length = 192 := roundConstsBytes_length
  rw [hpfLen] at hpfNw hpfAp
  rw [hrcLen] at hrcNw hrcAp
  dsimp only [vrfStackSize, stackBottom] at hstk hrcAp hpfAp
  have hlvlLt := hI.lt
  let pkPtr := m0.regs.X0.toBitVec
  let slot := m0.regs.X2
  let pfPtr := m0.regs.X3.toBitVec
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 192
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp816 : 816 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 816 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 816) (by simpa [UInt64.toNat_toBitVec] using hsp816)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 192) (by simpa [UInt64.toNat_toBitVec] using (show 192 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 192 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 816 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 192 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hpfNw' : pfPtr.toNat + 1320 ≤ 2 ^ 64 := hpfNw
  have hpfAp' : pfPtr.toNat + 1320 ≤ sb.toNat ∨ sb.toNat + 816 ≤ pfPtr.toNat := hpfAp
  have hrcNw' : roundConstsAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
  have hrcAp' : roundConstsAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 816 ≤ roundConstsAddr.toNat := hrcAp
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 192 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (624 + i) (by show 624 + i < 816; omega))
    change (d.get? (sb + BitVec.ofNat 64 (624 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (624 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  -- Step 1: b9 (build 2-part node slice at [frm+88..120), zero [frm+40..80), lsr x19 #1, call shake256)
  let env9 := Env.ofMachine st.data [(frm, 192)]
  have hwf9 : env9.WF := Env.wf_of ⟨⟨hfrmMap st.data.dmem hI.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm9 : Match env9 sFrm st.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hI.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b9_in_code (by decide) hp) vrf_b9 hwf9 hI.pc hm9
    fun st9b hm9' hpc9b => ?_
  have hb9_0 : env9.regions[0]? = some (frm, 192) := rfl
  have hsame9b_st : SameOutside st.data.dmem st9b.data.dmem (InRange (frm + 40#64) 80) :=
    same_region_sub hm9' hwf9 hb9_0 (lo := 40) (len := 80) (by decide) (by decide)
  have hsame9b : SameOutside m0.dmem st9b.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame9b_st p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hI.same p hp']
  have hke9b : Kept m0.dmem st9b.data.dmem := fun p hp' => hm9'.kept hwf9 p (hI.kept p hp')
  have hsp9b : st9b.data.regs.SP.toBitVec = frm := (hm9'.sp).trans (BitVec.add_zero frm)
  have hx0_9b : st9b.data.regs.X0.toBitVec = frm + 88#64 := by
    have h := hm9'.regs .X0 _ rfl; sym_simp at h; exact h
  have hx1_9b : st9b.data.regs.X1.toNat = 2 := by
    have h := hm9'.regs .X1 _ rfl; sym_simp at h
    show (st9b.data.regs.getXReg .X1).toBitVec.toNat = 2; rw [h]; rfl
  have hx2_9b : st9b.data.regs.X2.toBitVec = frm + 40#64 := by
    have h := hm9'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_9b : st9b.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h := hm9'.regs .X19 _ rfl; sym_simp at h
    simp only [env9, Env.ofMachine_regs, Reg64s.getXReg, hI.x19] at h
    rw [h]; exact shr1_iter slot.toBitVec lvl
  have hx20_9b : st9b.data.regs.X20.toBitVec = pkPtr := by
    have h : st9b.data.regs.X20 = st.data.regs.X20 := Match.reg_eq (r := .X20) hm9 hm9' rfl rfl; rw [h, hI.x20]
  have hx21_9b : st9b.data.regs.X21.toBitVec = 40#64 := by
    have h : st9b.data.regs.X21 = st.data.regs.X21 := Match.reg_eq (r := .X21) hm9 hm9' rfl rfl; rw [h, hI.x21]
  have hx22_9b : st9b.data.regs.X22.toBitVec = pfPtr + BitVec.ofNat 64 (40 + 40 * lvl) := by
    have h : st9b.data.regs.X22 = st.data.regs.X22 := Match.reg_eq (r := .X22) hm9 hm9' rfl rfl; rw [h, hI.x22]
  have hx23_9b : st9b.data.regs.X23.toBitVec = frm := by
    have h : st9b.data.regs.X23 = st.data.regs.X23 := Match.reg_eq (r := .X23) hm9 hm9' rfl rfl; rw [h, hI.x23]
  have hx24_9b : st9b.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    have h : st9b.data.regs.X24 = st.data.regs.X24 := Match.reg_eq (r := .X24) hm9 hm9' rfl rfl; rw [h, hI.x24]
  have hx25_29_9b : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st9b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm9 hm9' rfl rfl).trans (hI.x25_29 _ (by simp))
  let curBytes := climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList lvl
  let sibBytes := (proofBytes.toList.drop (40 * (lvl + 1))).take 40
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat).length = 40 := by
    unfold LeanVrf.leaf; exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hcurLen : curBytes.length = 40 := length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen lvl (by omega)
  have hsibLen : sibBytes.length = 40 := by simp [sibBytes, hpfLen]; omega
  let bit0 := (slot.toNat >>> lvl) % 2 == 0
  let sibAddr := pfPtr + BitVec.ofNat 64 (40 + 40 * lvl)
  let p0Addr := if bit0 then frm else sibAddr
  let p1Addr := if bit0 then sibAddr else frm
  let p0Bytes := if bit0 then curBytes else sibBytes
  let p1Bytes := if bit0 then sibBytes else curBytes
  let nodeParts : List (BitVec 64 × List UInt8) := [(p0Addr, p0Bytes), (p1Addr, p1Bytes)]
  have hp0Len : p0Bytes.length = 40 := by dsimp only [p0Bytes]; split_ifs <;> assumption
  have hp1Len : p1Bytes.length = 40 := by dsimp only [p1Bytes]; split_ifs <;> assumption
  have hbit0Eq : ((slot.toBitVec >>> lvl) &&& 1#64 == 0#64) = bit0 := by
    simpa [bit0, UInt64.toNat_toBitVec] using bit0_shift_eq slot.toBitVec lvl
  have hcur9b : BytesAt st9b.data.dmem frm curBytes := fun i hi => by
    rw [hcurLen] at hi
    rw [hsame9b_st _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
    exact hI.cur i (by rw [hcurLen]; exact hi)
  have hsib9b : BytesAt st9b.data.dmem sibAddr sibBytes := fun i hi => by
    rw [hsibLen] at hi
    rw [addr_add, hsame9b _ (by rw [inRange_iff hsbNw, add_toNat (a := pfPtr) (by omega)]; omega)]
    have hsi := hpfB (40 + 40 * lvl + i) (by rw [hpfLen]; omega)
    simpa [sibBytes, show 40 * (lvl + 1) + i = 40 + 40 * lvl + i by omega] using hsi
  have hsbShk : stackBelow st9b.data shake256Stack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st9b.data.regs.SP.toBitVec - 624#64).toNat = sb.toNat
    rw [hsp9b, sub_toNat (by omega)]; omega
  have hshkPre2 : Shake256Pre nodeParts st9b.data := by
    unfold Shake256Pre; dsimp only [shake256Stack]
    have hsbShk' : stackBelow st9b.data 624 = sb := hsbShk
    refine ⟨.inl rfl, by rw [hx1_9b]; rfl,
      by intro p hp'; simp only [nodeParts, List.mem_cons, List.not_mem_nil, or_false] at hp'
         rcases hp' with rfl | rfl <;> simp [hp0Len, hp1Len],
      by simp [nodeParts, hp0Len, hp1Len],
      ⟨by show st9b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp9b]; exact hfrmAl,
       by show 624 ≤ st9b.data.regs.SP.toBitVec.toNat; rw [hsp9b]; omega, fun i hi => by
         show (st9b.data.dmem.get? (stackBelow st9b.data 624 + BitVec.ofNat 64 i)).isSome = true
         rw [hsbShk']; exact hke9b _ (hstk.2.2 i (by show i < 816; omega))⟩,
      ⟨fun i hi => by
         have hi192 : i < 192 := by rwa [← roundConstsBytes_eq, roundConstsBytes_length] at hi
         rw [show vrfRcAddr = roundConstsAddr from rfl,
             hsame9b _ (by rw [inRange_iff hsbNw, add_toNat (a := roundConstsAddr) (by omega)]; omega)]
         exact (hrcB i (by rw [hrcLen]; exact hi192)).trans (by simp [roundConstsBytes_eq]),
       hrcNw, by rw [show vrfRcAddr = roundConstsAddr from rfl, hsbShk']; unfold Apart; omega⟩,
      by rw [hx0_9b]; show NoWrap (frm + 88#64) (16 * 2); unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx0_9b, hsbShk']; show Apart (frm + 88#64) (16 * 2) sb 624; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega,
      fun idx hidx => ?_,
      by rw [hx2_9b]; intro i hi; rw [addr_add]; exact hfrmMap st9b.data.dmem hke9b (40 + i) (by omega),
      by rw [hx2_9b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega,
      by rw [hx2_9b, hsbShk']; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega⟩
    have hidx2 : idx < 2 := hidx
    interval_cases idx
    · dsimp only [nodeParts, List.getElem_cons_zero]
      refine ⟨by rw [hx0_9b, BitVec.add_zero]; exact wordAt_of_eq (wordAt_write hm9' hb9_0 (by decide) rfl) (by
          sym_simp; simp only [env9, Env.ofMachine_regs, Reg64s.getXReg, hI.x19, hI.x22, hI.x23,
            show m0.regs.X2 = slot from rfl, hbit0Eq]; rfl),
        by rw [hx0_9b, addr_add, hp0Len]; exact wordAt_of_eq (wordAt_write hm9' hb9_0 (by decide) rfl) (by
          sym_simp; simp only [env9, Env.ofMachine_regs, Reg64s.getXReg, hI.x21]),
        by dsimp only [p0Addr, p0Bytes]; split_ifs; exact hcur9b; exact hsib9b,
        by rw [hp0Len]; dsimp only [p0Addr, sibAddr]; split_ifs
           · unfold NoWrap; omega
           · unfold NoWrap; rw [add_toNat (a := pfPtr) (by omega)]; omega,
        by rw [hp0Len, hsbShk']; dsimp only [p0Addr, sibAddr]; split_ifs
           · unfold Apart; omega
           · unfold Apart; rw [add_toNat (a := pfPtr) (by omega)]; omega⟩
    · dsimp only [nodeParts, List.getElem_cons_succ, List.getElem_cons_zero]
      refine ⟨by rw [hx0_9b, addr_add]; exact wordAt_of_eq (wordAt_write hm9' hb9_0 (by decide) rfl) (by
          sym_simp; simp only [env9, Env.ofMachine_regs, Reg64s.getXReg, hI.x19, hI.x22, hI.x23,
            show m0.regs.X2 = slot from rfl, hbit0Eq]; rfl),
        by rw [hx0_9b, addr_add, hp1Len]; exact wordAt_of_eq (wordAt_write hm9' hb9_0 (by decide) rfl) (by
          sym_simp; simp only [env9, Env.ofMachine_regs, Reg64s.getXReg, hI.x21]),
        by dsimp only [p1Addr, p1Bytes]; split_ifs; exact hsib9b; exact hcur9b,
        by rw [hp1Len]; dsimp only [p1Addr, sibAddr]; split_ifs
           · unfold NoWrap; rw [add_toNat (a := pfPtr) (by omega)]; omega
           · unfold NoWrap; omega,
        by rw [hp1Len, hsbShk']; dsimp only [p1Addr, sibAddr]; split_ifs
           · unfold Apart; rw [add_toNat (a := pfPtr) (by omega)]; omega
           · unfold Apart; omega⟩
  refine call_then hpc9b (hshake nodeParts) hshkPre2 fun st10 hpc10 hshkPost2 => ?_
  obtain ⟨hnode10, hsame10_9b, hsav10⟩ := hshkPost2
  rw [hx2_9b] at hnode10
  rw [hx2_9b, hsbShk] at hsame10_9b
  dsimp only [shake256Stack] at hsame10_9b
  have hnodeEq : LeanVrf.shake40 (nodeParts.flatMap Prod.snd) =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1) := by
    simp only [nodeParts, List.flatMap_cons, List.flatMap_nil, List.append_nil, climbTo, LeanVrf.node]
    dsimp only [p0Bytes, p1Bytes, bit0, curBytes, sibBytes]
    split_ifs <;> rfl
  rw [hnodeEq] at hnode10
  have hnextLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)).length = 40 :=
    length_climbTo hleafLen slot.toNat proofBytes.toList hpfLen (lvl + 1) (by omega)
  have hpc10' : st10.pc = Host.addrOf (k + VrfVerify.b10Offset) := by
    rw [hpc10, Nat.add_assoc, show VrfVerify.b9Offset + VrfVerify.b9.length = VrfVerify.b10Offset by decide]
  have hsp10 : st10.data.regs.SP.toBitVec = frm := by rw [hsav10.2.1, hsp9b]
  have hx19_10 : st10.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    show (st10.data.regs.getXReg .X19).toBitVec = _; rw [hsav10.1 .X19 (by decide)]; exact hx19_9b
  have hx20_10 : st10.data.regs.X20.toBitVec = pkPtr := by
    show (st10.data.regs.getXReg .X20).toBitVec = _; rw [hsav10.1 .X20 (by decide)]; exact hx20_9b
  have hx21_10 : st10.data.regs.X21.toBitVec = 40#64 := by
    show (st10.data.regs.getXReg .X21).toBitVec = _; rw [hsav10.1 .X21 (by decide)]; exact hx21_9b
  have hx22_10 : st10.data.regs.X22.toBitVec = pfPtr + BitVec.ofNat 64 (40 + 40 * lvl) := by
    show (st10.data.regs.getXReg .X22).toBitVec = _; rw [hsav10.1 .X22 (by decide)]; exact hx22_9b
  have hx23_10 : st10.data.regs.X23.toBitVec = frm := by
    show (st10.data.regs.getXReg .X23).toBitVec = _; rw [hsav10.1 .X23 (by decide)]; exact hx23_9b
  have hx24_10 : st10.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    show (st10.data.regs.getXReg .X24).toBitVec = _; rw [hsav10.1 .X24 (by decide)]; exact hx24_9b
  have hx25_29_10 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st10.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav10.1 _ (by decide)).trans (hx25_29_9b _ (by simp))
  have hsame10 : SameOutside m0.dmem st10.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame10_9b p (by
      rintro (h1 | h2)
      · exact hp' (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h1; rw [inRange_iff hsbNw]; omega)
      · exact hp' (by rw [inRange_iff (by omega)] at h2; rw [inRange_iff hsbNw]; omega)),
      hsame9b p hp']
  have hke10 : Kept m0.dmem st10.data.dmem := fun p hp' => hsav10.2.2 p (hke9b p hp')
  -- Step 2: b10 (call memcpy(frm, frm + 40, 40) -> update cur)
  let env10 := Env.ofMachine st10.data [(frm, 192)]
  have hwf10 : env10.WF := Env.wf_of ⟨⟨hfrmMap st10.data.dmem hke10, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm10 : Match env10 sFrm st10.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp10.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b10_in_code (by decide) hp) vrf_b10 hwf10 hpc10' hm10
    fun st10b hm10' hpc10b => ?_
  have hd10b : st10b.data.dmem = st10.data.dmem := hm10'.dmem_eq hwf10 rfl
  have hsp10b : st10b.data.regs.SP.toBitVec = frm := (hm10'.sp).trans (BitVec.add_zero frm)
  have hx0_10b : st10b.data.regs.X0.toBitVec = frm := (hm10'.regs .X0 _ rfl).trans (BitVec.add_zero frm)
  have hx1_10b : st10b.data.regs.X1.toBitVec = frm + 40#64 := by
    have h := hm10'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_10b : st10b.data.regs.X2.toNat = 40 := by
    have h := hm10'.regs .X2 _ rfl; sym_simp at h
    show (st10b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx19_10b : st10b.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h : st10b.data.regs.X19 = st10.data.regs.X19 := Match.reg_eq (r := .X19) hm10 hm10' rfl rfl; rw [h, hx19_10]
  have hx20_10b : st10b.data.regs.X20.toBitVec = pkPtr := by
    have h : st10b.data.regs.X20 = st10.data.regs.X20 := Match.reg_eq (r := .X20) hm10 hm10' rfl rfl; rw [h, hx20_10]
  have hx21_10b : st10b.data.regs.X21.toBitVec = 40#64 := by
    have h : st10b.data.regs.X21 = st10.data.regs.X21 := Match.reg_eq (r := .X21) hm10 hm10' rfl rfl; rw [h, hx21_10]
  have hx22_10b : st10b.data.regs.X22.toBitVec = pfPtr + BitVec.ofNat 64 (40 + 40 * lvl) := by
    have h : st10b.data.regs.X22 = st10.data.regs.X22 := Match.reg_eq (r := .X22) hm10 hm10' rfl rfl; rw [h, hx22_10]
  have hx23_10b : st10b.data.regs.X23.toBitVec = frm := by
    have h : st10b.data.regs.X23 = st10.data.regs.X23 := Match.reg_eq (r := .X23) hm10 hm10' rfl rfl; rw [h, hx23_10]
  have hx24_10b : st10b.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    have h : st10b.data.regs.X24 = st10.data.regs.X24 := Match.reg_eq (r := .X24) hm10 hm10' rfl rfl; rw [h, hx24_10]
  have hx25_29_10b : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st10b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm10 hm10' rfl rfl).trans (hx25_29_10 _ (by simp))
  have hmc10 : MemcpyPre st10b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st10b.data.dmem st10b.data.regs.X0.toBitVec st10b.data.regs.X2.toNat
      rw [hd10b, hx0_10b, hx2_10b]; intro i hi; exact hfrmMap st10.data.dmem hke10 i (by omega)
    · show Mapped st10b.data.dmem st10b.data.regs.X1.toBitVec st10b.data.regs.X2.toNat
      rw [hd10b, hx1_10b, hx2_10b]; intro i hi; rw [addr_add]; exact hfrmMap st10.data.dmem hke10 (40 + i) (by omega)
    · show NoWrap st10b.data.regs.X0.toBitVec st10b.data.regs.X2.toNat; rw [hx0_10b, hx2_10b]; unfold NoWrap; omega
    · show NoWrap st10b.data.regs.X1.toBitVec st10b.data.regs.X2.toNat
      rw [hx1_10b, hx2_10b]; unfold NoWrap; rw [add_toNat (a := frm) (by omega)]; omega
    · show Apart st10b.data.regs.X0.toBitVec st10b.data.regs.X2.toNat st10b.data.regs.X1.toBitVec st10b.data.regs.X2.toNat
      rw [hx0_10b, hx1_10b, hx2_10b]; unfold Apart; rw [add_toNat (a := frm) (by omega)]; omega
  refine call_then hpc10b hmemcpy hmc10 fun st11 hpc11 hmcPost11 => ?_
  obtain ⟨-, hcur11', hsame11_10, hsav11⟩ := hmcPost11
  rw [hx0_10b, hx1_10b, hx2_10b, hd10b] at hcur11'
  rw [hx0_10b, hx2_10b, hd10b] at hsame11_10
  have hcur11 : BytesAt st11.data.dmem frm
      (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) slot.toNat) slot.toNat proofBytes.toList (lvl + 1)) := by
    rw [bytesOf_eq_of_bytesAt hnode10 hnextLen] at hcur11'; exact hcur11'
  have hpc11' : st11.pc = Host.addrOf (k + VrfVerify.b11Offset) := by
    rw [hpc11, Nat.add_assoc, show VrfVerify.b10Offset + VrfVerify.b10.length = VrfVerify.b11Offset by decide]
  have hsp11 : st11.data.regs.SP.toBitVec = frm := by rw [hsav11.2.1, hsp10b]
  have hx19_11 : st11.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    show (st11.data.regs.getXReg .X19).toBitVec = _; rw [hsav11.1 .X19 (by decide)]; exact hx19_10b
  have hx20_11 : st11.data.regs.X20.toBitVec = pkPtr := by
    show (st11.data.regs.getXReg .X20).toBitVec = _; rw [hsav11.1 .X20 (by decide)]; exact hx20_10b
  have hx21_11 : st11.data.regs.X21.toBitVec = 40#64 := by
    show (st11.data.regs.getXReg .X21).toBitVec = _; rw [hsav11.1 .X21 (by decide)]; exact hx21_10b
  have hx22_11 : st11.data.regs.X22.toBitVec = pfPtr + BitVec.ofNat 64 (40 + 40 * lvl) := by
    show (st11.data.regs.getXReg .X22).toBitVec = _; rw [hsav11.1 .X22 (by decide)]; exact hx22_10b
  have hx23_11 : st11.data.regs.X23.toBitVec = frm := by
    show (st11.data.regs.getXReg .X23).toBitVec = _; rw [hsav11.1 .X23 (by decide)]; exact hx23_10b
  have hx24_11 : st11.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * lvl) := by
    show (st11.data.regs.getXReg .X24).toBitVec = _; rw [hsav11.1 .X24 (by decide)]; exact hx24_10b
  have hx25_29_11 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st11.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav11.1 _ (by decide)).trans (hx25_29_10b _ (by simp))
  have hsame11 : SameOutside m0.dmem st11.data.dmem (InRange sb 816) := fun p hp' => by
    rw [hsame11_10 p (fun h => hp' (by rw [inRange_iff (by omega)] at h; rw [inRange_iff hsbNw]; omega)), hsame10 p hp']
  have hke11 : Kept m0.dmem st11.data.dmem := fun p hp' => hsav11.2.2 p (by rw [hd10b]; exact hke10 p hp')
  -- Step 3: b11 (`subs x24, x24, #40; add x22, x22, #40; b.ne .LVrfVerify_7`)
  refine exec_at (infix_of VrfVerify.b11_in_code (by decide) hp) vrf_b11 (Env.wf_nil _) hpc11' (match_nil _)
    fun st12 hm12 hpc12 => ?_
  have hd12 : st12.data.dmem = st11.data.dmem := hm12.dmem_eq (Env.wf_nil _) rfl
  have hsp12 : st12.data.regs.SP.toBitVec = frm := by
    have h : st12.data.regs.SP = st11.data.regs.SP := Match.sp_eq (match_nil _) hm12 rfl; rw [h, hsp11]
  have hx19_12 : st12.data.regs.X19.toBitVec = slot.toBitVec >>> (lvl + 1) := by
    have h : st12.data.regs.X19 = st11.data.regs.X19 := Match.reg_eq (r := .X19) (match_nil _) hm12 rfl rfl; rw [h, hx19_11]
  have hx20_12 : st12.data.regs.X20.toBitVec = pkPtr := by
    have h : st12.data.regs.X20 = st11.data.regs.X20 := Match.reg_eq (r := .X20) (match_nil _) hm12 rfl rfl; rw [h, hx20_11]
  have hx21_12 : st12.data.regs.X21.toBitVec = 40#64 := by
    have h : st12.data.regs.X21 = st11.data.regs.X21 := Match.reg_eq (r := .X21) (match_nil _) hm12 rfl rfl; rw [h, hx21_11]
  have hx22_12 : st12.data.regs.X22.toBitVec = pfPtr + BitVec.ofNat 64 (40 + 40 * (lvl + 1)) := by
    have h := hm12.regs .X22 _ rfl; sym_simp at h
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx22_11] at h
    rw [h, BitVec.add_assoc, show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, BitVec.ofNat_add_ofNat,
      show 40 + 40 * lvl + 40 = 40 + 40 * (lvl + 1) by omega]
  have hx23_12 : st12.data.regs.X23.toBitVec = frm := by
    have h : st12.data.regs.X23 = st11.data.regs.X23 := Match.reg_eq (r := .X23) (match_nil _) hm12 rfl rfl; rw [h, hx23_11]
  have hx24_12 : st12.data.regs.X24.toBitVec = BitVec.ofNat 64 (1280 - 40 * (lvl + 1)) := by
    have h := hm12.regs .X24 _ rfl; sym_simp at h
    simp only [Env.ofMachine_regs, Reg64s.getXReg, hx24_11] at h
    rw [h]; apply BitVec.eq_of_toNat_eq
    have hlt64 : 1280 - 40 * lvl < 2 ^ 64 := by omega
    rw [sub_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt (by omega : 1280 - 40 * (lvl + 1) < 2 ^ 64)]
    show (1280 - 40 * lvl) - 40 = 1280 - 40 * (lvl + 1); omega
  have hx25_29_12 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st12.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) (match_nil _) hm12 rfl rfl).trans (hx25_29_11 _ (by simp))
  have hhi12_st : ∀ o, 128 ≤ o → o < 192 →
      st12.data.dmem.get? (frm + BitVec.ofNat 64 o) = st.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho1 ho2 => by
    rw [hd12,
        hsame11_10 _ (by rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)]; omega),
        hsame10_9b _ (by
          rintro (h1 | h2)
          · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at h1; omega
          · rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at h2; omega),
        hsame9b_st _ (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)]; omega)]
  have liftS12 : ∀ {o : Nat} {v : BitVec 64}, 128 ≤ o → o + 8 ≤ 192 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st12.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hhi12_st (o + t) (by omega) (by omega), ← addr_add]; exact w t (by simp [ht])
  have hsaved12 :
      WordAt st12.data.dmem (frm + 128#64) m0.regs.X30.toBitVec ∧
      WordAt st12.data.dmem (frm + 144#64) m0.regs.X24.toBitVec ∧
      WordAt st12.data.dmem (frm + 152#64) m0.regs.X23.toBitVec ∧
      WordAt st12.data.dmem (frm + 160#64) m0.regs.X22.toBitVec ∧
      WordAt st12.data.dmem (frm + 168#64) m0.regs.X21.toBitVec ∧
      WordAt st12.data.dmem (frm + 176#64) m0.regs.X20.toBitVec ∧
      WordAt st12.data.dmem (frm + 184#64) m0.regs.X19.toBitVec :=
    ⟨liftS12 (by decide) (by decide) hI.saved.1, liftS12 (by decide) (by decide) hI.saved.2.1,
     liftS12 (by decide) (by decide) hI.saved.2.2.1, liftS12 (by decide) (by decide) hI.saved.2.2.2.1,
     liftS12 (by decide) (by decide) hI.saved.2.2.2.2.1, liftS12 (by decide) (by decide) hI.saved.2.2.2.2.2.1,
     liftS12 (by decide) (by decide) hI.saved.2.2.2.2.2.2⟩
  simp only [PcOk] at hpc12; sym_simp at hpc12
  simp only [Env.ofMachine_regs, Reg64s.getXReg, hx24_11] at hpc12
  have hcmp : ((BitVec.ofNat 64 (1280 - 40 * lvl) == 40#64)) = decide (lvl + 1 = 32) := by
    by_cases h32 : lvl + 1 = 32
    · rw [decide_eq_true h32, beq_iff_eq]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
    · rw [decide_eq_false h32, beq_eq_false_iff_ne]; intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
      simp at htn; omega
  rw [hcmp] at hpc12
  dsimp only [slot] at hcur11
  by_cases h32 : lvl + 1 = 32
  · simp only [decide_eq_true h32, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc12
    have hpc12' : st12.pc = Host.addrOf (k + VrfVerify.b12Offset) := by
      rw [hpc12, Nat.add_assoc, show VrfVerify.b11Offset + VrfVerify.b11.length = VrfVerify.b12Offset by decide]
    rw [h32] at hcur11
    exact .done _ (.inl ⟨hpc12', hsp12, hx20_12, hx25_29_12, by rw [hd12]; exact hcur11, hsaved12,
      fun p hp' => by rw [hd12]; exact hsame11 p hp', fun p hp' => by rw [hd12]; exact hke11 p hp'⟩)
  · simp only [decide_eq_false h32, Bool.not_false, ↓reduceIte] at hpc12
    exact .done _ (.inr ⟨hpc12.trans (hp.label VrfVerify.label_7_at), by omega, hsp12,
      hx19_12, hx20_12, hx21_12, hx22_12, hx23_12, hx24_12, hx25_29_12,
      by rw [hd12]; exact hcur11, hsaved12,
      fun p hp' => by rw [hd12]; exact hsame11 p hp', fun p hp' => by rw [hd12]; exact hke11 p hp'⟩)

/-- Phase 3: `b12` (`memcmp(cur, pk, 40)`), `b13` (`cmp w0, #0; cset w0, ne`; restore regs & SP; `ret`). -/
private theorem epilogue_phase (hp : Placed VrfVerify.code k)
    (hmemcmp : Spec (Labels.label Memcmp.entryLabel) MemcmpPre MemcmpPost)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {m0 : MachineData}
    (hpre : VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) pkBytes proofBytes m0)
    {st12 : MachineState} (hA : AfterClimb m0 k proofBytes.toList st12) :
    Eventually (step1 Host.exe)
      (CallPost m0 vrfStackSize (if LeanVrf.verify ⟨pkBytes⟩ m0.regs.X2 ⟨proofBytes⟩ then 0 else 1)) st12 := by
  obtain ⟨hstk, -, -, ⟨hpkB, hpkNw, hpkAp⟩, -⟩ := id hpre
  have hpkLen : pkBytes.toList.length = 40 := pkBytes.length_toList
  have hpfLen : proofBytes.toList.length = 1320 := proofBytes.length_toList
  rw [hpkLen] at hpkNw hpkAp
  dsimp only [vrfStackSize, stackBottom] at hstk hpkAp
  let pkPtr := m0.regs.X0.toBitVec
  let sb := stackBelow m0 vrfStackSize
  let frm := stackBelow m0 192
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp816 : 816 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 816 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 816) (by simpa [UInt64.toNat_toBitVec] using hsp816)
    simpa [sb, stackBelow, vrfStackSize, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 192) (by simpa [UInt64.toNat_toBitVec] using (show 192 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 192 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 816 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 192 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hpkNw' : pkPtr.toNat + 40 ≤ 2 ^ 64 := hpkNw
  have hpkAp' : pkPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 816 ≤ pkPtr.toNat := hpkAp
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 192 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (624 + i) (by show 624 + i < 816; omega))
    change (d.get? (sb + BitVec.ofNat 64 (624 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (624 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (a := sb) (by omega), add_toNat (a := frm) (by omega)]; omega] at this
  -- Step 1: b12 (call memcmp(frm, pkPtr, 40))
  let env12 := Env.ofMachine st12.data [(frm, 192)]
  have hwf12 : env12.WF := Env.wf_of ⟨⟨hfrmMap st12.data.dmem hA.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm12 : Match env12 sFrm st12.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hA.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b12_in_code (by decide) hp) vrf_b12 hwf12 hA.pc hm12
    fun st12b hm12' hpc12b => ?_
  have hd12b : st12b.data.dmem = st12.data.dmem := hm12'.dmem_eq hwf12 rfl
  have hsp12b : st12b.data.regs.SP.toBitVec = frm := (hm12'.sp).trans (BitVec.add_zero frm)
  have hx0_12b : st12b.data.regs.X0.toBitVec = frm := (hm12'.regs .X0 _ rfl).trans (BitVec.add_zero frm)
  have hx1_12b : st12b.data.regs.X1.toBitVec = pkPtr := by
    have h := hm12'.regs .X1 _ rfl; sym_simp at h
    show (st12b.data.regs.getXReg .X1).toBitVec = pkPtr
    rw [h, Env.ofMachine_regs]; exact hA.x20
  have hx2_12b : st12b.data.regs.X2.toNat = 40 := by
    have h := hm12'.regs .X2 _ rfl; sym_simp at h
    show (st12b.data.regs.getXReg .X2).toBitVec.toNat = 40; rw [h]; rfl
  have hx25_29_12b : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st12b.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (Match.reg_eq (r := _) hm12 hm12' rfl rfl).trans (hA.x25_29 _ (by simp))
  have hcmpPre : MemcmpPre st12b.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st12b.data.dmem st12b.data.regs.X0.toBitVec st12b.data.regs.X2.toNat
      rw [hd12b, hx0_12b, hx2_12b]; intro i hi; exact hfrmMap st12.data.dmem hA.kept i (by omega)
    · show Mapped st12b.data.dmem st12b.data.regs.X1.toBitVec st12b.data.regs.X2.toNat
      rw [hd12b, hx1_12b, hx2_12b]; intro i hi
      exact hA.kept _ (by have := hpkB i (by rw [hpkLen]; exact hi); rw [this]; rfl)
    · show NoWrap st12b.data.regs.X0.toBitVec st12b.data.regs.X2.toNat; rw [hx0_12b, hx2_12b]; unfold NoWrap; omega
    · show NoWrap st12b.data.regs.X1.toBitVec st12b.data.regs.X2.toNat; rw [hx1_12b, hx2_12b]; exact hpkNw
    · show Apart st12b.data.regs.X0.toBitVec st12b.data.regs.X2.toNat st12b.data.regs.X1.toBitVec st12b.data.regs.X2.toNat
      rw [hx0_12b, hx1_12b, hx2_12b]; unfold Apart; omega
  refine call_then hpc12b hmemcmp hcmpPre fun st13 hpc13 hcmpPost => ?_
  obtain ⟨hcmpRes, hd13, hsav13⟩ := hcmpPost
  rw [hd12b] at hd13
  rw [hx0_12b, hx1_12b, hx2_12b, hd12b] at hcmpRes
  have hleafLen : (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X2.toNat).length = 40 := by
    unfold LeanVrf.leaf; exact length_shake40_short (by simp [LeanVrf.leafDomain, hpfLen, LeanVrf.littleEndian])
  have hrootLen : (climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X2.toNat) m0.regs.X2.toNat proofBytes.toList 32).length = 40 :=
    length_climbTo hleafLen m0.regs.X2.toNat proofBytes.toList hpfLen 32 (by omega)
  have hrootBytes : EthXmss.Model.Arm.bytesOf st12.data.dmem frm 40 =
      climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X2.toNat) m0.regs.X2.toNat proofBytes.toList 32 :=
    bytesOf_eq_of_bytesAt hA.root hrootLen
  have hpkBytes : EthXmss.Model.Arm.bytesOf st12.data.dmem pkPtr 40 = pkBytes.toList :=
    bytesOf_eq_of_bytesAt (fun i hi => by
      rw [hpkLen] at hi
      rw [hA.same _ (by rw [inRange_iff hsbNw, add_toNat (a := pkPtr) (by omega)]; omega)]
      exact hpkB i (by rw [hpkLen]; exact hi)) hpkLen
  rw [hrootBytes, hpkBytes] at hcmpRes
  have hvrfEq := verify_eq_decide_climbTo pkBytes m0.regs.X2 proofBytes
  generalize climbTo (LeanVrf.leaf (proofBytes.toList.take 40) m0.regs.X2.toNat)
    m0.regs.X2.toNat proofBytes.toList 32 = rootVal at hcmpRes hvrfEq
  have hpc13' : st13.pc = Host.addrOf (k + VrfVerify.b13Offset) := by
    rw [hpc13, Nat.add_assoc, show VrfVerify.b12Offset + VrfVerify.b12.length = VrfVerify.b13Offset by decide]
  have hsp13 : st13.data.regs.SP.toBitVec = frm := by rw [hsav13.2.1, hsp12b]
  have hx25_29_13 : ∀ r, r ∈ [XReg.X25, .X26, .X27, .X28, .X29] →
      st13.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact (hsav13.1 _ (by decide)).trans (hx25_29_12b _ (by simp))
  -- Step 2: b13 (`cmp w0, #0; cset w0, ne`; restore regs & SP; `ret`)
  let env13 := Env.ofMachine st13.data [(frm, 192)]
  have hwf13 : env13.WF := Env.wf_of ⟨⟨fun i hi => by show (st13.data.dmem.get? _).isSome = true; rw [hd13]; exact hfrmMap st12.data.dmem hA.kept i hi, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm13 : Match env13 sFrm st13.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp13.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of VrfVerify.b13_in_code (by decide) hp) vrf_b13 hwf13 hpc13' hm13
    fun st14 hm14 hpc14 => .done _ ?_
  have hd14 : st14.data.dmem = st12.data.dmem := (hm14.dmem_eq hwf13 rfl).trans hd13
  have s30 : WordAt st13.data.dmem (frm + 128#64) m0.regs.X30.toBitVec := by rw [hd13]; exact hA.saved.1
  have s24 : WordAt st13.data.dmem (frm + 144#64) m0.regs.X24.toBitVec := by rw [hd13]; exact hA.saved.2.1
  have s23 : WordAt st13.data.dmem (frm + 152#64) m0.regs.X23.toBitVec := by rw [hd13]; exact hA.saved.2.2.1
  have s22 : WordAt st13.data.dmem (frm + 160#64) m0.regs.X22.toBitVec := by rw [hd13]; exact hA.saved.2.2.2.1
  have s21 : WordAt st13.data.dmem (frm + 168#64) m0.regs.X21.toBitVec := by rw [hd13]; exact hA.saved.2.2.2.2.1
  have s20 : WordAt st13.data.dmem (frm + 176#64) m0.regs.X20.toBitVec := by rw [hd13]; exact hA.saved.2.2.2.2.2.1
  have s19 : WordAt st13.data.dmem (frm + 184#64) m0.regs.X19.toBitVec := by rw [hd13]; exact hA.saved.2.2.2.2.2.2
  refine ⟨?_, ?_, fun p hp' => by rw [hd14]; exact hA.same p hp', ?_, ?_, fun p hp' => by rw [hd14]; exact hA.kept p hp'⟩
  · have hx30 : st14.data.regs.X30 = m0.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm14.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) s30))
    simp only [PcOk] at hpc14; rw [hpc14, retOf, retOf, hx30]
  · apply UInt64.eq_of_toBitVec_eq
    have h := hm14.regs .X0 _ rfl; sym_simp at h
    show (st14.data.regs.getXReg .X0).toBitVec = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hvrfEq]
    by_cases heq : rootVal = pkBytes.toList
    · have hw0 : BitVec.setWidth 32 st13.data.regs.X0.toBitVec = 0#32 := hcmpRes.mpr heq
      simp only [heq, decide_true, ↓reduceIte, hw0, beq_self_eq_true]; rfl
    · have hw0 : BitVec.setWidth 32 st13.data.regs.X0.toBitVec ≠ 0#32 := fun hz => heq (hcmpRes.mp hz)
      simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hw0]; rfl
  · intro r hr
    cases r <;> try exact absurd hr (by decide)
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) s19))
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) s20))
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) s21))
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X22 _ rfl).trans (load_of_wordAt (r := 0) s22))
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X23 _ rfl).trans (load_of_wordAt (r := 0) s23))
    · exact UInt64.eq_of_toBitVec_eq ((hm14.regs .X24 _ rfl).trans (load_of_wordAt (r := 0) s24))
    · exact (Match.reg_eq (r := .X25) hm13 hm14 rfl rfl).trans (hx25_29_13 .X25 (by simp))
    · exact (Match.reg_eq (r := .X26) hm13 hm14 rfl rfl).trans (hx25_29_13 .X26 (by simp))
    · exact (Match.reg_eq (r := .X27) hm13 hm14 rfl rfl).trans (hx25_29_13 .X27 (by simp))
    · exact (Match.reg_eq (r := .X28) hm13 hm14 rfl rfl).trans (hx25_29_13 .X28 (by simp))
    · exact (Match.reg_eq (r := .X29) hm13 hm14 rfl rfl).trans (hx25_29_13 .X29 (by simp))
  · apply UInt64.eq_of_toBitVec_eq
    refine (hm14.sp).trans ?_
    exact BitVec.sub_add_cancel _ _

omit [Host] in
/-- **Full-memory valid-argument correctness of AArch64 `vrf_verify`.** -/
theorem verify_valid_correct : VerifyValidCorrect := by
  intro host hCore pkBytes proofBytes m0 hValid hpre
  obtain ⟨⟨k, hVerify⟩, ⟨_, hMemcmp⟩, ⟨_, hMemcpy⟩, ⟨_, hMemset⟩,
          ⟨_, hKeccakF⟩, ⟨_, hUpdate⟩, ⟨_, hFin⟩, ⟨_, hShake⟩⟩ := hCore
  have hmcSpec := memcmp_spec hMemcmp
  have hcpSpec := memcpy_spec hMemcpy
  have hmsSpec := memset_spec hMemset
  have hkfSpec := keccakF_spec hKeccakF
  have hupSpec : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos) :=
    fun pos _ h => update_short_spec hUpdate hcpSpec h
  have hfinSpec : ∀ {msg : List UInt8},
      Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg) :=
    fun {_} => finalizeShake_spec hFin hmsSpec hkfSpec
  have hshSpec := fun parts => shake256_spec hShake hmsSpec hupSpec hfinSpec parts
  refine Eventually.bind (setup_phase hVerify hcpSpec hshSpec hValid hpre) fun st0 hI0 => ?_
  have hloop := Sym.loop (tr := step1 Host.exe)
    (fun n st => ∃ lvl, n = 32 - lvl ∧ ClimbInv m0 k proofBytes.toList lvl st)
    (fun n st ⟨lvl, hn, hI⟩ => Eventually.mono (climb_step hVerify hcpSpec hshSpec hpre hI)
      fun st' hr => hr.imp id fun hI' => ⟨32 - (lvl + 1), by have := hI.lt; omega, lvl + 1, rfl, hI'⟩)
    ⟨0, rfl, hI0⟩
  exact Eventually.bind hloop fun st12 hA => epilogue_phase hVerify hmcSpec hpre hA

omit [Host] in
/-- Restricting `initState.dmem` to `verifyRegions` preserves `VerifyPre`. -/
theorem verifyPre_restrict [Labels] {stackSize : Nat}
    {pkAddr proofAddr : MachineData → BitVec 64}
    (hpkDmem : ∀ m d, pkAddr { m with dmem := d } = pkAddr m)
    (hpfDmem : ∀ m d, proofAddr { m with dmem := d } = proofAddr m)
    {pkBytes : Vector UInt8 pkSize} {proofBytes : Vector UInt8 proofSize}
    {initState : MachineData}
    (hpre : VerifyPre stackSize pkAddr proofAddr pkBytes proofBytes initState) :
    VerifyPre stackSize pkAddr proofAddr pkBytes proofBytes
      { initState with
        dmem := restrictMemory initState.dmem (verifyRegions stackSize pkAddr proofAddr initState) } := by
  obtain ⟨hStackOk, hLeafDom, hRoundConsts, hPkBuf, hProofBuf⟩ := hpre
  refine ⟨⟨hStackOk.1, hStackOk.2.1, hStackOk.2.2.restrict (by simp [verifyRegions, stackBottom])⟩,
    ReadOnlyBuf.restrict hLeafDom (by simp [verifyRegions, leafDomainSize]),
    ReadOnlyBuf.restrict hRoundConsts (by simp [verifyRegions, roundConstsSize]),
    ?_, ?_⟩
  · rw [hpkDmem]; exact ReadOnlyBuf.restrict hPkBuf (by simp [verifyRegions, pkBytes.length_toList])
  · rw [hpfDmem]; exact ReadOnlyBuf.restrict hProofBuf (by simp [verifyRegions, proofBytes.length_toList])

omit [Host] in
/-- **Memory-confined valid-argument correctness of AArch64 `vrf_verify`.** -/
theorem verify_valid_confined : VerifyValidConfined := by
  intro _ hCore pkBytes proofBytes initState hValid hpre
  exact ⟨fun _ hOut => restrictMemory_outside initState.dmem hOut,
    verify_valid_correct hCore pkBytes proofBytes _ hValid
      (verifyPre_restrict (fun _ _ => rfl) (fun _ _ => rfl) hpre)⟩

end

end EthVRF.Proofs.Arm.VrfVerify
