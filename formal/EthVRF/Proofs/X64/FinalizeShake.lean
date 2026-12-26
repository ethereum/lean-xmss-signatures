module

public import EthVRF.Proofs.X64.FinalizeShakeBlocks
public import EthVRF.Proofs.X64.Mem
public import EthVRF.Proofs.X64.KeccakF.Spec
public import EthVRF.Proofs.Common.ShakeBridge
public import EthXmss.Proofs.Common.HasherBytes
public import EthXmss.Proofs.Elf.X64.Spec.Got
public import EthXmss.Proofs.Elf.X64.Got

/-!
# Verified x86-64 `Hasher::finalize_shake` for leanVRF

Proves `finalizeShake_spec`: given a zero-state hasher `h` holding a buffered short message
`msg` (`msg.length < 136`) and a 40-byte output buffer `out`, `Hasher::finalize_shake(h, out)`
pads the buffer with SHAKE256 (`0x1F` / `0x80`), XORs the 17 rate words, calls `keccak_f(h)`,
writes `LeanVrf.shake40 msg` (40 bytes) to `out`, modifies no memory outside `out`, `h`, and
`[rsp - 304, rsp)`, and preserves callee-saved registers.
-/

namespace EthVRF.Proofs.X64.FinalizeShake

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.KeccakF
open EthVRF.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry RSP used by `Hasher::finalize_shake`: 24 frame + 8 callee ret + 272 `keccak_f`. -/
abbrev finalizeShakeStack : Nat := 304

/-- Precondition for x86-64 `Hasher::finalize_shake(h, out)` on a short buffered message (`msg.length < 136`). -/
def FinalizeShakePre [Labels] (msg : List UInt8) (m : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let out := m.regs.get64 .rsi
  let sb := stackBelow m finalizeShakeStack
  msg.length < 136 ∧
  StackOk m finalizeShakeStack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 sb (finalizeShakeStack + 8)) ∧
  GotAt m finalizeShakeStack [(h, 344)] ["memset"] ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
  Apart h 344 sb (finalizeShakeStack + 8) ∧
  Apart vrfRcAddr 192 h 344 ∧
  BytesAt m.dmem h (List.replicate 200 0) ∧
  BytesAt m.dmem (h + 200#64) msg ∧
  WordAt m.dmem (h + 336#64) (BitVec.ofNat 64 msg.length) ∧
  Mapped m.dmem out 40 ∧ NoWrap out 40 ∧
  Apart out 40 sb (finalizeShakeStack + 8) ∧
  Apart h 344 out 40

/-- Postcondition for x86-64 `Hasher::finalize_shake(h, out)`. -/
def FinalizeShakePost (msg : List UInt8) (m m' : MachineData) : Prop :=
  let h := m.regs.get64 .rdi
  let out := m.regs.get64 .rsi
  BytesAt m'.dmem out (LeanVrf.shake40 msg) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 40 p ∨ InRange h 344 p ∨ InRange (stackBelow m finalizeShakeStack) finalizeShakeStack p) ∧
  Saved m m'

end

public section

private theorem b1a_in_code : b1a.IsInfixAt FinalizeShake.code FinalizeShake.b1Offset := by
  have h : b1a ++ FinalizeShake.b1.drop 1 = FinalizeShake.b1 := List.take_append_drop 1 _
  have := FinalizeShake.b1_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b1b_in_code : b1b.IsInfixAt FinalizeShake.code (FinalizeShake.b1Offset + 1) := by
  have h1 : b1a ++ FinalizeShake.b1.drop 1 = FinalizeShake.b1 := List.take_append_drop 1 _
  have h2 : b1b ++ b1c = FinalizeShake.b1.drop 1 := List.take_append_drop 1 _
  have hinf := FinalizeShake.b1_in_code; rw [← h1] at hinf
  have hdrop := (List.IsInfixAt.append hinf).2
  rw [show b1a.length = 1 from rfl, ← h2] at hdrop
  exact (List.IsInfixAt.append hdrop).1

private theorem b1c_in_code : b1c.IsInfixAt FinalizeShake.code (FinalizeShake.b1Offset + 2) := by
  have h1 : b1a ++ FinalizeShake.b1.drop 1 = FinalizeShake.b1 := List.take_append_drop 1 _
  have h2 : b1b ++ b1c = FinalizeShake.b1.drop 1 := List.take_append_drop 1 _
  have hinf := FinalizeShake.b1_in_code; rw [← h1] at hinf
  have hdrop := (List.IsInfixAt.append hinf).2
  rw [show b1a.length = 1 from rfl, ← h2] at hdrop
  have := (List.IsInfixAt.append hdrop).2
  rwa [show b1b.length = 1 from rfl, Nat.add_assoc] at this

private theorem b1c_next : FinalizeShake.b1Offset + 2 + b1c.length = FinalizeShake.b2Offset := by
  decide +kernel

private theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n i : Nat} (hi : i < n) :
    (EthXmss.Model.X64.bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [EthXmss.Model.X64.bytesOf, List.getD_eq_getElem?_getD, hi]

private theorem env_load1_eq [Labels] (env : Env) (r off : Nat) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat := by
  unfold Env.load
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    Nat.add_zero, Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  have hlt := ((env.mem0.get? (env.base r + BitVec.ofNat 64 off)).getD 0).toNat_lt
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

private theorem byteOf_xor_byte (b : UInt8) (imm : BitVec 64) (c : UInt8)
    (hc : imm.toNat % 256 = c.toNat) :
    byteOf (BinOp.apply .xor .W8 (BitVec.ofNat 64 b.toNat) imm) 0 = b ^^^ c := by
  rw [byteOf_mod]
  apply UInt8.toNat_inj.mp
  have hlt := b.toNat_lt
  have hltC := c.toNat_lt
  have hval : (BinOp.apply .xor .W8 (BitVec.ofNat 64 b.toNat) imm).toNat = b.toNat ^^^ c.toNat := by
    simp only [BinOp.apply, toNat_ext, toNat_low, Width.bits, BitVec.toNat_xor, BitVec.toNat_ofNat]
    rw [show (2 : Nat) ^ 8 = 256 from rfl, show b.toNat % 2 ^ 64 % 256 = b.toNat by omega, hc]
  rw [hval, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_xor]
  have hxorLt : b.toNat ^^^ c.toNat < 256 := Nat.xor_lt_two_pow (n := 8) hlt hltC
  omega

private theorem byteOf_xor_u64 (x y : BitVec 64) (k : Nat) :
    byteOf (x ^^^ y) k = byteOf x k ^^^ byteOf y k := by
  rw [byteOf_mod, byteOf_mod, byteOf_mod]; exact u64_xor_byte

variable [Host] {k : Nat}

/-- **x86-64 `Hasher::finalize_shake` meets its specification on short messages (`msg.length < 136`).** -/
theorem finalizeShake_spec (hp : Placed FinalizeShake.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) VrfMemsetPre VrfMemsetPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    {msg : List UInt8} :
    Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg) := by
  intro m0 hpre
  obtain ⟨hposLt, hstk, ⟨hrcB, hrcNw, hrcAp⟩, hgot, hmapH, hnwH, hapH, hapRcH,
          hzero0, hmsg0, hposW0, hmapO, hnwO, hapO, hapHO⟩ := id hpre
  set h := m0.regs.get64 .rdi
  set out := m0.regs.get64 .rsi
  set sb := stackBelow m0 finalizeShakeStack
  set frm := stackBelow m0 24
  set b0 := stackBelow m0 32
  set pos := msg.length
  have hsp304 : 304 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hsbN : sb.toNat = (rspOf m0).toNat - 304 := sub_toNat hsp304
  have hfrmN : frm.toNat = (rspOf m0).toNat - 24 := sub_toNat (by omega)
  have hb0N : b0.toNat = (rspOf m0).toNat - 32 := sub_toNat (by omega)
  have hsbNw304 : NoWrap sb 304 := by unfold NoWrap; omega
  have hb0Nw40 : NoWrap b0 40 := by unfold NoWrap; omega
  have hfrmNw32 : NoWrap frm 32 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := EthXmss.Proofs.Common.frame_sub_eq _ (n := 32) (m := 24) (by decide)
  have hb0Map0 : Mapped m0.dmem b0 40 := fun i hi => by
    have := hstk.2.2 (272 + i) (by show 272 + i < 304 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 finalizeShakeStack + BitVec.ofNat 64 (272 + i) = b0 + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact EthXmss.Proofs.Common.frame_sub_eq _ (n := 304) (m := 32) (by decide)] at this
  have hfrmMap0 : Mapped m0.dmem frm 32 := fun i hi => by
    have := hb0Map0 (8 + i) (by omega)
    rwa [show b0 + BitVec.ofNat 64 (8 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add, hb0Add8]] at this
  rw [hp.label FinalizeShake.entry_at]
  -- Step 1: b0 (push r15, r14, rbx; pos = min(336(h), 135); call memset(h + 200 + pos, 0, 136 - pos))
  let retAddr0 := Host.addrOf (k + FinalizeShake.entryOffset + FinalizeShake.b0.length)
  let env0 := Env.ofMachine m0 [(b0, 40), (h, 344), (gotAddr "memset", 8)] (fun _ => 0) retAddr0.toBitVec
  have hapB0H : Apart b0 40 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH; omega
  have hnwG : NoWrap (gotAddr "memset") 8 := (hgot.1 "memset" (by simp)).2.1
  have hapG : Apart (gotAddr "memset") 8 sb (finalizeShakeStack + 8) := (hgot.1 "memset" (by simp)).2.2.1
  have hapB0G : Apart b0 40 (gotAddr "memset") 8 := by
    unfold Apart at hapG ⊢
    change (gotAddr "memset").toNat + 8 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ (gotAddr "memset").toNat at hapG; omega
  have hapHG : Apart h 344 (gotAddr "memset") 8 := ((hgot.1 "memset" (by simp)).2.2.2 (h, 344) (by simp)).symm
  have hwf0 : env0.WF := Env.wf_of
    ⟨⟨hb0Map0, hb0Nw40⟩, ⟨hmapH, hnwH⟩, ⟨GotAt.mapped hgot (by simp), hnwG⟩, trivial⟩
    (by
      refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr hapHG)
      intro _ h'; simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl; exact hapB0H; exact hapB0G)
  have hm0 : Match env0 startB0 m0 := by
    have hm := match_ofMachine (m := m0) (regions := [(b0, 40), (h, 344), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := retAddr0.toBitVec) (sregions := [40, 344, 8])
      (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 2, 0)])
      ⟨rfl, rfl, rfl, trivial⟩
      ⟨show rspOf m0 = b0 + BitVec.ofInt 64 32 from (BitVec.sub_add_cancel _ _).symm,
       (BitVec.add_zero h).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memset")
    intro j hj
    show m0.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) =
      some (byteOf (Labels.label "memset").toBitVec j)
    rw [Nat.zero_add]; exact GotAt.byte hgot (l := "memset") (by simp) hj
  have hposLoad0 : env0.load 1 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 1) hposW0
  refine exec_then (infix_of FinalizeShake.b0_in_code (by simp [FinalizeShake.b0]) hp) fin_b0 hwf0
    (fun _ _ => rfl) hm0 fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (b0, 40) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange b0 32) :=
    same_region hm0' hwf0 hb0_0 (by decide) (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 0#64) (m0.regs.get64 .rbx) ∧
      WordAt st0.data.dmem (frm + 8#64) (m0.regs.get64 .r14) ∧
      WordAt st0.data.dmem (frm + 16#64) (m0.regs.get64 .r15) :=
    ⟨by have hw : WordAt st0.data.dmem (b0 + 8#64) (m0.regs.get64 .rbx) :=
          wordAt_write hm0' hb0_0 (o := 8) (by decide) rfl
        rw [hb0Add8] at hw; simpa [BitVec.add_zero] using hw,
     by have hw : WordAt st0.data.dmem (b0 + 16#64) (m0.regs.get64 .r14) :=
          wordAt_write hm0' hb0_0 (o := 16) (by decide) rfl
        rwa [show b0 + 16#64 = frm + 8#64 by rw [← hb0Add8, addr_add]] at hw,
     by have hw : WordAt st0.data.dmem (b0 + 24#64) (m0.regs.get64 .r15) :=
          wordAt_write hm0' hb0_0 (o := 24) (by decide) rfl
        rwa [show b0 + 24#64 = frm + 16#64 by rw [← hb0Add8, addr_add]] at hw⟩
  have hmin135 : (Sym.ite (.cmp .ult .W64 (.load 1 336 8) (.lit 135))
      (.load 1 336 8) (.lit 135)).eval env0 = BitVec.ofNat 64 pos := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hposLoad0,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 135 < 2 ^ 64)]
    by_cases h135 : pos = 135
    · rw [h135]; simp
    · simp [show pos < 135 by omega]
  have hrsp0 : rspOf st0.data = b0 := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrbx0 : st0.data.regs.get64 .rbx = h := (hm0'.regs .rbx _ rfl).trans (BitVec.add_zero _)
  have hr14_0 : st0.data.regs.get64 .r14 = out := hm0'.regs .r14 _ rfl
  have hr15_0 : st0.data.regs.get64 .r15 = BitVec.ofNat 64 pos := (hm0'.regs .r15 _ rfl).trans hmin135
  have hrdi0 : st0.data.regs.get64 .rdi = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm0'.regs .rdi _ rfl
    change st0.data.regs.get64 .rdi =
      200#64 + ((Sym.ite (.cmp .ult .W64 (.load 1 336 8) (.lit 135)) (.load 1 336 8) (.lit 135)).eval env0 + (h + 0#64)) at h'
    rw [h', BitVec.add_zero, hmin135, BitVec.add_comm (BitVec.ofNat 64 pos) h,
      BitVec.add_comm 200#64, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 pos), BitVec.ofNat_add]
  have hrsi0 : st0.data.regs.get64 .rsi = 0#64 := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = BitVec.ofNat 64 (136 - pos) := by
    have h' := hm0'.regs .rdx _ rfl
    change st0.data.regs.get64 .rdx =
      136#64 - (Sym.ite (.cmp .ult .W64 (.load 1 336 8) (.lit 135)) (.load 1 336 8) (.lit 135)).eval env0 at h'
    rw [h', hmin135]; apply BitVec.eq_of_toNat_eq
    rw [sub_toNat (by simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 136 - pos < 2 ^ 64)]
  -- Call memset(h + 200 + pos, 0, 136 - pos)
  have hrdx0N : (st0.data.regs.get64 .rdx).toNat = 136 - pos := by
    rw [hrdx0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 136 - pos < 2 ^ 64)]
  have hb0Sub8 : b0 - 8#64 = rspOf m0 - BitVec.ofNat 64 40 := by
    have := EthXmss.Proofs.Common.frame_sub_eq (rspOf m0) (n := 40) (m := 32) (by decide)
    have heq := congrArg (· - 8#64) this.symm
    simpa [b0, stackBelow, BitVec.add_sub_cancel] using heq
  have hmsPre : VrfMemsetPre st0.data := by
    refine ⟨⟨by rw [hrsp0]; omega, by rw [hrsp0]; omega, fun j hj => by
        rw [hrsp0]; have := hstk.2.2 (264 + j) (by show 264 + j < 304 + 8; omega)
        rwa [show rspOf m0 - BitVec.ofNat 64 finalizeShakeStack + BitVec.ofNat 64 (264 + j) = b0 - 8#64 + BitVec.ofNat 64 j by
          rw [← addr_add, hb0Sub8]; congr 1; exact EthXmss.Proofs.Common.frame_sub_eq _ (n := 304) (m := 40) (by decide)] at this
        |> hke0 _⟩, ?_, ?_, ?_⟩
    · show Mapped st0.data.dmem (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0N]; intro j hj; rw [addr_add]; exact hke0 _ (hmapH _ (by omega))
    · show NoWrap (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0N]; unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
    · show Apart (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat (stackBelow st0.data 8) 16
      rw [hrdi0, hrdx0N, show stackBelow st0.data 8 = b0 - 8#64 by unfold stackBelow; rw [hrsp0]]
      unfold Apart at hapH ⊢; unfold NoWrap at hnwH
      change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH
      rw [add_toNat (by omega), sub_toNat (by omega)]; omega
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hrsp1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  dsimp only [EthXmss.Model.X64.reg] at hfil1 hsame1_0
  rw [hrdi0, hrsi0, hrdx0N] at hfil1
  rw [hrdi0, hrdx0N, show stackBelow st0.data 8 = b0 - 8#64 by unfold stackBelow; rw [hrsp0]] at hsame1_0
  have hpc1a : st1.pc = Host.addrOf (k + FinalizeShake.b1Offset) := by
    rw [hpc1, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [FinalizeShake.entryOffset, FinalizeShake.b0, FinalizeShake.b1Offset])
  have hrsp1' : st1.data.regs.get64 .rsp = frm := by
    rw [show st1.data.regs.get64 .rsp = rspOf st1.data from rfl, hrsp1, hrsp0, hb0Add8]
  have hrbx1 := (hsav1.1 .rbx (by decide)).trans hrbx0
  have hr14_1 := (hsav1.1 .r14 (by decide)).trans hr14_0
  have hr15_1 := (hsav1.1 .r15 (by decide)).trans hr15_0
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2 p (hke0 p hp')
  have hsame1_st0 : SameOutside st0.data.dmem st1.data.dmem (fun p => InRange h 344 p ∨ InRange sb 280 p) := fun p hp' =>
    hsame1_0 p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · exact hp' (.inr (by rw [inRange_iff (by rw [sub_toNat (by omega)]; omega),
          sub_toNat (by omega)] at h2; rw [inRange_iff (by omega)]; omega)))
  -- Step 2a: b1a (xorb $31, 200(%rbx,%r15))
  let padAddr := h + BitVec.ofNat 64 (200 + pos)
  have hpadNw : NoWrap padAddr 1 := by unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
  let env1a := Env.ofMachine st1.data [(padAddr, 1)]
  have hwf1a : env1a.WF := Env.wf_of ⟨⟨fun j hj => by
    rw [show j = 0 by omega, BitVec.add_zero]; exact hke1 _ (hmapH (200 + pos) (by omega)), hpadNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1a : Match env1a startB1a st1.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨by simp [Sym.eval, BinOp.apply, Env.ofMachine_regs, hrbx1, hr15_1, padAddr,
        BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 pos), BitVec.ofNat_add], trivial⟩
  refine exec_at (infix_of b1a_in_code (by decide) hp) fin_b1a hwf1a nofun hpc1a hm1a
    fun st1a hm1a' hpc1a' => ?_
  have hpc1b : st1a.pc = Host.addrOf (k + (FinalizeShake.b1Offset + 1)) := by
    simp only [PcOk] at hpc1a'; rw [hpc1a', Nat.add_assoc]; rfl
  have hrsp1a := (keep hm1a hm1a' .rsp rfl rfl).trans hrsp1'
  have hrbx1a := (keep hm1a hm1a' .rbx rfl rfl).trans hrbx1
  have hr14_1a := (keep hm1a hm1a' .r14 rfl rfl).trans hr14_1
  have hke1a : Kept m0.dmem st1a.data.dmem := fun p hp' => hm1a'.kept hwf1a p (hke1 p hp')
  have hsame1a_1 : SameOutside st1.data.dmem st1a.data.dmem (InRange padAddr 1) := fun p hp' =>
    hm1a'.get?_mem0 hwf1a fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head => cases hb; dsimp only at h1 h2; exact hp' ((inRange_iff hpadNw).mpr (by omega))
      | tail _ hw => cases hw
  have hpadByte1a : st1a.data.dmem.get? padAddr = some 0x1F := by
    have hm_0 := hm1a'.mem 0 padAddr 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hm_0; rw [hm_0]
    change some (byteOf (BinOp.apply .xor .W8 (env1a.load 0 0 1) 31#64) 0) = some 0x1F
    rw [env_load1_eq]
    have hz0 : (env1a.mem0.get? (env1a.base 0 + 0#64)).getD 0 = 0 := by
      show (st1.data.dmem.get? (padAddr + 0#64)).getD 0 = 0
      have := hfil1 0 (by simp; omega)
      rw [BitVec.add_zero, List.getElem_replicate] at this
      rw [BitVec.add_zero, this]; rfl
    rw [hz0]; rfl
  -- Step 2b: b1b (xorb $-128, 335(%rbx))
  let env1b := Env.ofMachine st1a.data [(h, 344)]
  have hwf1b : env1b.WF := Env.wf_of ⟨⟨fun j hj => hke1a _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1b : Match env1b startB1b st1a.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrbx1a.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1b_in_code (by decide) hp) fin_b1b hwf1b nofun hpc1b hm1b
    fun st1b hm1b' hpc1b' => ?_
  have hpc1c : st1b.pc = Host.addrOf (k + (FinalizeShake.b1Offset + 2)) := by
    simp only [PcOk] at hpc1b'; rw [hpc1b', Nat.add_assoc]; rfl
  have hrsp1b := (keep hm1b hm1b' .rsp rfl rfl).trans hrsp1a
  have hrbx1b : st1b.data.regs.get64 .rbx = h := (hm1b'.regs .rbx _ rfl).trans (BitVec.add_zero _)
  have hr14_1b := (keep hm1b hm1b' .r14 rfl rfl).trans hr14_1a
  have hke1b : Kept m0.dmem st1b.data.dmem := fun p hp' => hm1b'.kept hwf1b p (hke1a p hp')
  have hsame1b_1a : SameOutside st1a.data.dmem st1b.data.dmem (InRange (h + 335#64) 1) := fun p hp' =>
    hm1b'.get?_mem0 hwf1b fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      cases hw with
      | head => cases hb; dsimp only at h1 h2; apply hp'
                unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
                  add_toNat (by omega)]; omega
      | tail _ hw => cases hw
  have hsame1b_st0 : SameOutside st0.data.dmem st1b.data.dmem (fun p => InRange h 344 p ∨ InRange sb 280 p) := fun p hp' => by
    rw [hsame1b_1a p (fun h1 => hp' (.inl (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))),
      hsame1a_1 p (fun h1 => hp' (.inl (by
          unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega)] at h1
          rw [inRange_iff hnwH]; omega))),
      hsame1_st0 p hp']
  -- Characterize state `[h..h+200)` (still 0) and buffer `[h+200..h+336)` (`EthVRF.Shake.padBlock msg`)
  have hstUnch1b : ∀ j < 200, st1b.data.dmem.get? (h + BitVec.ofNat 64 j) = some 0 := fun j hj => by
    rw [hsame1b_1a _ (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame1a_1 _ (by
          unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega),
          add_toNat (by omega)]; omega),
      hsame1_0 _ (by
        rintro (h1 | h2)
        · unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)] at h1; omega
        · unfold NoWrap at hnwH; unfold Apart at hapH
          change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH
          rw [inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega),
            add_toNat (by omega)] at h2; omega),
      hsame0 _ (by
        unfold NoWrap at hnwH; unfold Apart at hapB0H
        rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega), add_toNat (by omega)]; omega)]
    have hz := hzero0 j (by rw [List.length_replicate]; exact hj)
    rwa [List.getElem_replicate] at hz
  have hbuf1b : ∀ j < 136,
      (st1b.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0 =
        (EthVRF.Shake.padBlock msg).getD j 0 := fun j hj => by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [padBlock_length hposLt]; exact hj), Option.getD_some,
      padBlock_getElem hposLt (by rw [padBlock_length hposLt]; exact hj)]
    by_cases h135 : j = 135
    · subst h135
      have hm_335 := hm1b'.mem 0 h 344 rfl 335 (by decide)
      rw [hm_335]
      change byteOf (BinOp.apply .xor .W8 (env1b.load 0 335 1) 18446744073709551488#64) 0 = _
      rw [env_load1_eq]
      have hb335 : (env1b.mem0.get? (env1b.base 0 + 335#64)).getD 0 =
          if pos = 135 then (0x1F : UInt8) else 0 := by
        show (st1a.data.dmem.get? (h + 335#64)).getD 0 = _
        by_cases hp135 : pos = 135
        · simp only [hp135, ↓reduceIte]
          have : h + 335#64 = padAddr := by simp [padAddr, hp135]
          rw [this, hpadByte1a]; rfl
        · simp only [hp135, ↓reduceIte]
          rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega)]
          have hf := hfil1 (135 - pos) (by simp; omega)
          rw [addr_add, show 200 + pos + (135 - pos) = 335 by omega, List.getElem_replicate] at hf
          rw [hf]; rfl
      rw [hb335, byteOf_xor_byte _ 18446744073709551488#64 0x80 (by decide)]
      unfold padByte
      by_cases hp135 : pos = 135
      · have hm135 : msg.length = 135 := hp135
        simp only [hp135, hm135, ↓reduceIte, Nat.lt_irrefl]; rfl
      · have hnotlt : ¬(135 < msg.length) := by omega
        have hm135 : (135 : Nat) ≠ msg.length := fun h => hp135 h.symm
        simp only [hp135, hnotlt, hm135, ↓reduceIte]
    · rw [hsame1b_1a _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega)]
      by_cases hlt : j < pos
      · rw [hsame1a_1 _ (by
            unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hsame1_0 _ (by
            rintro (h1 | h2)
            · unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
                add_toNat (by omega), add_toNat (by omega)] at h1; omega
            · unfold NoWrap at hnwH; unfold Apart at hapH
              change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH
              rw [inRange_iff (by rw [sub_toNat (by omega)]; omega), sub_toNat (by omega),
                add_toNat (by omega)] at h2; omega),
          hsame0 _ (by
            unfold NoWrap at hnwH; unfold Apart at hapB0H
            rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega), add_toNat (by omega)]; omega)]
        have hm := hmsg0 j hlt
        rw [addr_add] at hm
        rw [hm, Option.getD_some]
        have hltM : j < msg.length := hlt
        have hne : j ≠ msg.length := by omega
        simp only [padByte, hltM, hne, h135, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hltM, Option.getD_some]
      · by_cases heq : j = pos
        · subst heq
          have : h + BitVec.ofNat 64 (200 + pos) = padAddr := rfl
          rw [this, hpadByte1a, Option.getD_some]
          have hnotlt : ¬(msg.length < msg.length) := by omega
          simp only [padByte, pos, hnotlt, h135, ↓reduceIte]; decide
        · rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega)]
          have hf := hfil1 (j - pos) (by simp; omega)
          rw [addr_add, show 200 + pos + (j - pos) = 200 + j by omega, List.getElem_replicate] at hf
          rw [hf, Option.getD_some]
          have hltM : ¬(j < msg.length) := hlt
          have hneM : j ≠ msg.length := heq
          simp only [padByte, hltM, hneM, h135, ↓reduceIte]; rfl
  -- Step 2c: b1c (17-word XOR + call keccak_f(h))
  let retAddr1c := Host.addrOf (k + (FinalizeShake.b1Offset + 2) + b1c.length)
  let env1c := Env.ofMachine st1b.data [(b0, 40), (h, 344)] (fun _ => 0) retAddr1c.toBitVec
  have hwf1c : env1c.WF := Env.wf_of
    ⟨⟨fun j hj => hke1b _ (hb0Map0 j hj), hb0Nw40⟩,
     ⟨fun j hj => hke1b _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_pair.mpr hapB0H)
  have hm1c : Match env1c startB1c st1b.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hrsp1b.trans hb0Add8.symm, hrbx1b.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  refine exec_at (infix_of b1c_in_code (by decide) hp) fin_b1c hwf1c (fun _ _ => rfl)
    hpc1c hm1c fun st1c hm1c' hpc1c' => ?_
  have hb1c_0 : env1c.regions[0]? = some (b0, 40) := rfl
  have hb1c_1 : env1c.regions[1]? = some (h, 344) := rfl
  have hsame1c_1b : SameOutside st1b.data.dmem st1c.data.dmem (fun p => InRange h 136 p ∨ InRange b0 8 p) :=
    fun p hp' => hm1c'.get?_mem0 hwf1c fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      have hbounds : (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ (w.r = 1 ∧ w.off + w.n ≤ 136) := by
        clear hb h1 h2; revert w hw; decide
      rcases hbounds with ⟨hwr, hwn⟩ | ⟨hwr, hwn⟩
      · rw [hwr, hb1c_0] at hb; cases hb
        exact hp' (.inr ((inRange_iff (by unfold NoWrap at hb0Nw40; omega)).mpr (by omega)))
      · rw [hwr, hb1c_1] at hb; cases hb
        exact hp' (.inl ((inRange_iff (by unfold NoWrap at hnwH; omega)).mpr (by omega)))
  have hsame1c_st0 : SameOutside st0.data.dmem st1c.data.dmem (fun p => InRange h 344 p ∨ InRange sb 280 p) := fun p hp' => by
    rw [hsame1c_1b p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · exact hp' (.inr (by rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega)] at h2; rw [inRange_iff (by omega)]; omega))),
      hsame1b_st0 p hp']
  have hke1c : Kept m0.dmem st1c.data.dmem := fun p hp' => hm1c'.kept hwf1c p (hke1b p hp')
  have hrsp1c : rspOf st1c.data = b0 := (hm1c'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi1c : st1c.data.regs.get64 .rdi = h := (hm1c'.regs .rdi _ rfl).trans (BitVec.add_zero _)
  have hrbx1c : st1c.data.regs.get64 .rbx = h := (hm1c'.regs .rbx _ rfl).trans (BitVec.add_zero _)
  have hr14_1c := (keep hm1c hm1c' .r14 rfl rfl).trans hr14_1b
  have hxorWord : ∀ q < 17, ∀ t < 8,
      st1c.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t)) =
        some ((st1b.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0 ^^^
              (st1b.data.dmem.get? (h + BitVec.ofNat 64 (200 + 8 * q + t))).getD 0) := fun q hq t ht => by
    have hbyteEq : ∀ {S : SState} (_hm : Match env1c S st1c.data) (wOff bOff : Nat),
        firstOverlap 1 wOff 8 S.mem =
          some ⟨1, wOff, 8, .bin .xor .W64 (.load 1 wOff 8) (.load 1 bOff 8)⟩ →
        wOff = 8 * q → bOff = 200 + 8 * q →
        st1c.data.dmem.get? (h + BitVec.ofNat 64 (wOff + t)) =
          some ((st1b.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0 ^^^
                (st1b.data.dmem.get? (h + BitVec.ofNat 64 (200 + 8 * q + t))).getD 0) := by
      intro S hm wOff bOff hfo hwOff hbOff
      have hbw := wordAt_write hm hb1c_1 (o := wOff) (by omega) hfo t (by simp [ht])
      simp only [List.getElem_map, List.getElem_range] at hbw
      rw [addr_add] at hbw; rw [hbw]; congr 1
      change byteOf (env1c.load 1 wOff 8 ^^^ env1c.load 1 bOff 8) t = _
      rw [byteOf_xor_u64, byteOf_load ht (by decide), byteOf_load ht (by decide), hwOff, hbOff]; rfl
    interval_cases q <;> exact hbyteEq hm1c' _ _ rfl rfl rfl
  have hxor200 : EthXmss.Model.X64.bytesOf st1c.data.dmem h 200 =
      xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock msg) := by
    apply ext_getD (by simp [EthXmss.Model.X64.bytesOf, xorBlock, length_stateBytes])
    intro j hj
    have hj200 : j < 200 := by simpa [EthXmss.Model.X64.bytesOf] using hj
    rw [getD_bytesOf _ _ hj200, getD_xorBlock _ _ hj200]
    have hrep0 : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hj200),
        List.getElem_replicate, Option.getD_some]
    by_cases h136 : j < 136
    · rw [if_pos_eq h136, hrep0]
      have hw := hxorWord (j / 8) (by omega) (j % 8) (by omega)
      rw [show 8 * (j / 8) + j % 8 = j by omega, show 200 + 8 * (j / 8) + j % 8 = 200 + j by omega] at hw
      rw [hw, Option.getD_some, hstUnch1b j hj200, Option.getD_some, hbuf1b j h136]
    · rw [if_neg_eq h136, hrep0]
      rw [hsame1c_1b _ (by
        rintro (h1 | h2)
        · unfold NoWrap at hnwH; rw [inRange_iff (by omega), add_toNat (by omega)] at h1; omega
        · unfold NoWrap at hnwH; unfold Apart at hapB0H
          rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega), add_toNat (by omega)] at h2; omega),
        hstUnch1b j hj200, Option.getD_some]
  -- Call keccak_f(h)
  have hsbKf : stackBelow st1c.data vrfKeccakFStack = sb := by
    unfold stackBelow; rw [hrsp1c]; change (rspOf m0 - 32#64) - 272#64 = rspOf m0 - 304#64
    rw [BitVec.sub_sub]; rfl
  have hsbNw280 : NoWrap sb 280 := by unfold NoWrap; omega
  have hkfPre : VrfKeccakFPre st1c.data := by
    refine ⟨⟨by rw [hrsp1c]; change 272 ≤ b0.toNat; omega,
        by rw [hrsp1c]; omega, fun j hj => by
        rw [show rspOf st1c.data - BitVec.ofNat 64 vrfKeccakFStack = sb from hsbKf]
        exact hke1c _ (hstk.2.2 j (by change j < 272 + 8 at hj; show j < 304 + 8; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by decide +kernel
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hsame1c_st0 _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH hrcNw; unfold Apart at hapRcH
            rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hrcNw; unfold Apart at hrcAp
            change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ vrfRcAddr.toNat at hrcAp
            rw [inRange_iff hsbNw280, add_toNat (by omega)] at h2; omega),
          hsame0 _ (by
            unfold NoWrap at hrcNw; unfold Apart at hrcAp
            change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ vrfRcAddr.toNat at hrcAp
            rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega), add_toNat (by omega)]; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbKf]; unfold Apart at hrcAp ⊢
          change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ vrfRcAddr.toNat at hrcAp
          change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + (272 + 8) ≤ vrfRcAddr.toNat; omega⟩,
      by rw [hrdi1c]; exact fun j hj => hke1c _ (hmapH j (by omega)),
      by rw [hrdi1c]; unfold NoWrap at hnwH ⊢; omega,
      by rw [hrdi1c, hsbKf]; unfold Apart at hapH ⊢
         change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH
         change h.toNat + 200 ≤ sb.toNat ∨ sb.toNat + (272 + 8) ≤ h.toNat; omega⟩
  refine call_then hpc1c' hkf hkfPre fun st2 hpc2 hrsp2 hkfPost => ?_
  obtain ⟨hkfOut, hsame2_1c, hsav2⟩ := hkfPost
  rw [hrdi1c] at hkfOut
  rw [hrdi1c, hsbKf] at hsame2_1c
  have hpc2' : st2.pc = Host.addrOf (k + FinalizeShake.b2Offset) := by
    rw [hpc2, Nat.add_assoc, b1c_next]
  have hrsp2' : st2.data.regs.get64 .rsp = frm := by
    rw [show st2.data.regs.get64 .rsp = rspOf st2.data from rfl, hrsp2, hrsp1c, hb0Add8]
  have hrbx2 := (hsav2.1 .rbx (by decide)).trans hrbx1c
  have hr14_2 := (hsav2.1 .r14 (by decide)).trans hr14_1c
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hsav2.2 p (hke1c p hp')
  have hsame2_st0 : SameOutside st0.data.dmem st2.data.dmem (fun p => InRange h 344 p ∨ InRange sb 280 p) := fun p hp' => by
    rw [hsame2_1c p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · change InRange sb 272 p at h2
        exact hp' (.inr (by rw [inRange_iff (by unfold NoWrap at hsbNw304; omega)] at h2; rw [inRange_iff hsbNw280]; omega))),
      hsame1c_st0 p hp']
  have hsame2 : SameOutside m0.dmem st2.data.dmem (fun p => InRange h 344 p ∨ InRange sb finalizeShakeStack p) := fun p hp' => by
    rw [hsame2_st0 p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      rw [inRange_iff hsbNw280] at hb; rw [inRange_iff hsbNw304]; omega)))),
      hsame0 p (fun h32 => hp' (.inr (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega)] at h32; rw [inRange_iff hsbNw304]; omega)))]
  -- Step 3: b2 (copy 40 bytes from [h..h+40) to [out..out+40), pop rbx, r14, r15, retq)
  have hapFrmH : Apart frm 32 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ h.toNat at hapH; omega
  have hapFrmO : Apart frm 32 out 40 := by
    unfold Apart at hapO ⊢
    change out.toNat + 40 ≤ sb.toNat ∨ sb.toNat + (304 + 8) ≤ out.toNat at hapO; omega
  let env2 := Env.ofMachine st2.data [(frm, 32), (h, 344), (out, 40)]
  have hwf2 : env2.WF := Env.wf_of
    ⟨⟨fun j hj => hke2 _ (hfrmMap0 j hj), hfrmNw32⟩,
     ⟨fun j hj => hke2 _ (hmapH j hj), hnwH⟩,
     ⟨fun j hj => hke2 _ (hmapO j hj), hnwO⟩, trivial⟩
    (by
      refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr hapHO)
      intro _ h'; simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl; exact hapFrmH; exact hapFrmO)
  have hm2 : Match env2 startB2 st2.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨hrsp2'.trans (BitVec.add_zero _).symm, hrbx2.trans (BitVec.add_zero _).symm,
       hr14_2.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hfrmUnch : ∀ j < 32, st2.data.dmem.get? (frm + BitVec.ofNat 64 j) =
      st0.data.dmem.get? (frm + BitVec.ofNat 64 j) := fun j hj =>
    hsame2_st0 _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwH; unfold Apart at hapFrmH
        rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
      · rw [inRange_iff (by omega), add_toNat (by omega), hfrmN, hsbN] at h2; omega)
  have liftSlot : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 24 →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st2.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hfrmUnch (o + j) (by omega), ← addr_add]
    exact hw j (by simp [hj])
  have hloadRbx : env2.load 0 0 8 = m0.regs.get64 .rbx :=
    load_of_wordAt (r := 0) (liftSlot (by decide) hslots0.1)
  have hloadR14 : env2.load 0 8 8 = m0.regs.get64 .r14 :=
    load_of_wordAt (r := 0) (liftSlot (by decide) hslots0.2.1)
  have hloadR15 : env2.load 0 16 8 = m0.regs.get64 .r15 :=
    load_of_wordAt (r := 0) (liftSlot (by decide) hslots0.2.2)
  have hloadRet : env2.load 0 24 8 = (retOf m0).toBitVec := by
    have hget : ∀ t < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t)).getD 0) := fun t ht => by
      have hmt := hfrmMap0 (24 + t) (by omega)
      rw [show frm + BitVec.ofNat 64 (24 + t) = rspOf m0 + BitVec.ofNat 64 t by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _] at hmt
      revert hmt; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) <;> simp
    have hretDef : (retOf m0).toBitVec = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
      simp [retOf]
    rw [hretDef, loadInt_of_get? m0.dmem (rspOf m0) 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    show (st2.data.dmem.get? (frm + BitVec.ofNat 64 (24 + j))).getD 0 = _
    rw [hfrmUnch (24 + j) (by omega),
      hsame0 _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw40; omega), add_toNat (by omega), hfrmN, hb0N]; omega),
      show frm + BitVec.ofNat 64 (24 + j) = rspOf m0 + BitVec.ofNat 64 j by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _]
  refine exec_at (infix_of FinalizeShake.b2_in_code (by simp [FinalizeShake.b2]) hp) fin_b2 hwf2 nofun
    hpc2' hm2 fun st3 hm3 hpc3 => .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc3; rw [hpc3, hloadRet, Int64.ofBitVec_toBitVec]
  · have h' := hm3.regs .rsp _ rfl
    change rspOf st3.data = frm + BitVec.ofInt 64 32 at h'
    rw [h', show BitVec.ofInt 64 32 = 24#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [frm, stackBelow]; rw [BitVec.sub_add_cancel]
  · -- Digest bytes at `out` = `LeanVrf.shake40 msg`!
    rw [shake40_short hposLt]
    have hb2_2 : env2.regions[2]? = some (out, 40) := rfl
    intro j hj
    have hj40 : j < 40 := by
      simpa [keccakF, length_stateBytes] using hj
    have hwordOut : ∀ q < 5, ∀ t < 8,
        st3.data.dmem.get? (out + BitVec.ofNat 64 (8 * q + t)) =
          some ((st2.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0) := fun q hq t ht => by
      have hbyteEq : ∀ {S : SState} (_hm : Match env2 S st3.data) (off : Nat),
          firstOverlap 2 off 8 S.mem = some ⟨2, off, 8, .load 1 off 8⟩ → off = 8 * q →
          st3.data.dmem.get? (out + BitVec.ofNat 64 (off + t)) =
            some ((st2.data.dmem.get? (h + BitVec.ofNat 64 (8 * q + t))).getD 0) := by
        intro S hm off hfo hoff
        have hbw := wordAt_write hm hb2_2 (o := off) (by omega) hfo t (by simp [ht])
        simp only [List.getElem_map, List.getElem_range] at hbw
        rw [addr_add] at hbw; rw [hbw]; congr 1
        change byteOf (env2.load 1 off 8) t = _
        rw [byteOf_load ht (by decide), hoff]; rfl
      interval_cases q <;> exact hbyteEq hm3 _ rfl rfl
    have hw := hwordOut (j / 8) (by omega) (j % 8) (by omega)
    rw [show 8 * (j / 8) + j % 8 = j by omega] at hw
    rw [hw]
    have hkfJ := hkfOut j (by rw [keccakF, length_stateBytes]; omega)
    rw [hkfJ, Option.getD_some, hxor200, List.getElem_take]
  · -- SameOutside
    have hb2_2 : env2.regions[2]? = some (out, 40) := rfl
    have hsame3_2 : SameOutside st2.data.dmem st3.data.dmem (InRange out 40) :=
      same_region hm3 hwf2 hb2_2 (by decide) (by decide)
    intro p hp'
    rw [hsame3_2 p (fun h1 => hp' (.inl h1)), hsame2 p (fun h1 => h1.elim (fun ha => hp' (.inr (.inl ha)))
      (fun hb => hp' (.inr (.inr hb))))]
  · -- Saved
    refine ⟨fun r hr => ?_, fun p hp' => hm3.kept hwf2 p (hke2 p hp')⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact (hm3.regs .rbx _ rfl).trans hloadRbx
    · exact (keep hm2 hm3 .rbp rfl rfl).trans ((hsav2.1 .rbp (by decide)).trans
        ((keep hm1c hm1c' .rbp rfl rfl).trans ((keep hm1b hm1b' .rbp rfl rfl).trans
        ((keep hm1a hm1a' .rbp rfl rfl).trans ((hsav1.1 .rbp (by decide)).trans
        (keep hm0 hm0' .rbp rfl rfl))))))
    · exact (keep hm2 hm3 .r12 rfl rfl).trans ((hsav2.1 .r12 (by decide)).trans
        ((keep hm1c hm1c' .r12 rfl rfl).trans ((keep hm1b hm1b' .r12 rfl rfl).trans
        ((keep hm1a hm1a' .r12 rfl rfl).trans ((hsav1.1 .r12 (by decide)).trans
        (keep hm0 hm0' .r12 rfl rfl))))))
    · exact (keep hm2 hm3 .r13 rfl rfl).trans ((hsav2.1 .r13 (by decide)).trans
        ((keep hm1c hm1c' .r13 rfl rfl).trans ((keep hm1b hm1b' .r13 rfl rfl).trans
        ((keep hm1a hm1a' .r13 rfl rfl).trans ((hsav1.1 .r13 (by decide)).trans
        (keep hm0 hm0' .r13 rfl rfl))))))
    · exact (hm3.regs .r14 _ rfl).trans hloadR14
    · exact (hm3.regs .r15 _ rfl).trans hloadR15

end

end EthVRF.Proofs.X64.FinalizeShake
