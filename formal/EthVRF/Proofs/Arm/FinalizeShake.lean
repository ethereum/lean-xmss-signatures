module

public import EthVRF.Proofs.Arm.FinalizeShakeBlocks
public import EthVRF.Proofs.Arm.Mem
public import EthVRF.Proofs.Arm.KeccakF.Spec
public import EthVRF.Proofs.Common.ShakeBridge
public import EthXmss.Proofs.Common.HasherBytes

/-!
# Verified AArch64 `Hasher::finalize_shake` for leanVRF

Proves `finalizeShake_spec`: given a zero-state hasher `h` holding a buffered short message
`msg` (`msg.length < 136`) and a 40-byte output buffer `out`, `Hasher::finalize_shake(h, out)`
pads the buffer via `memset` + two `eor` bytes (`0x1F` / `0x80`), XORs the 17 rate words in
`.LFinalizeShake_1`, invokes `keccak_f(h)`, stores the first 40 state bytes to `out`, restores its
32-byte frame, and returns.
-/

namespace EthVRF.Proofs.Arm.FinalizeShake

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.KeccakF
open EthVRF.Proofs.Common EthXmss.Proofs.Common.HasherBytes

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `Hasher::finalize_shake`: 32 frame + 192 `keccak_f`. -/
abbrev finalizeShakeStack : Nat := 224

/-- Precondition for AArch64 `Hasher::finalize_shake(h, out)` on a short buffered message (`msg.length < 136`). -/
def FinalizeShakePre [Labels] (msg : List UInt8) (m : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let out := m.regs.X1.toBitVec
  let sb := stackBelow m finalizeShakeStack
  msg.length < 136 ∧
  StackOk m finalizeShakeStack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 sb finalizeShakeStack) ∧
  Mapped m.dmem h 344 ∧ NoWrap h 344 ∧
  Apart h 344 sb finalizeShakeStack ∧
  Apart vrfRcAddr 192 h 344 ∧
  BytesAt m.dmem h (List.replicate 200 0) ∧
  BytesAt m.dmem (h + 200#64) msg ∧
  WordAt m.dmem (h + 336#64) (BitVec.ofNat 64 msg.length) ∧
  Mapped m.dmem out 40 ∧ NoWrap out 40 ∧
  Apart out 40 sb finalizeShakeStack ∧
  Apart h 344 out 40

/-- Postcondition for AArch64 `Hasher::finalize_shake(h, out)`. -/
def FinalizeShakePost (msg : List UInt8) (m m' : MachineData) : Prop :=
  let h := m.regs.X0.toBitVec
  let out := m.regs.X1.toBitVec
  BytesAt m'.dmem out (LeanVrf.shake40 msg) ∧
  SameOutside m.dmem m'.dmem (fun p =>
    InRange out 40 p ∨ InRange h 344 p ∨ InRange (stackBelow m finalizeShakeStack) finalizeShakeStack p) ∧
  Saved m m'

end

public section

private theorem b1a_in_code : b1a.IsInfixAt FinalizeShake.code FinalizeShake.b1Offset := by
  have h : b1a ++ b1b = FinalizeShake.b1 := List.take_append_drop 4 _
  have := FinalizeShake.b1_in_code; rw [← h] at this; exact (List.IsInfixAt.append this).1

private theorem b1b_in_code : b1b.IsInfixAt FinalizeShake.code (FinalizeShake.b1Offset + 4) := by
  have h : b1a ++ b1b = FinalizeShake.b1 := List.take_append_drop 4 _
  have := FinalizeShake.b1_in_code; rw [← h] at this
  have h2 := (List.IsInfixAt.append this).2
  rwa [show b1a.length = 4 from rfl] at h2

private theorem b1b_next : FinalizeShake.b1Offset + 4 + b1b.length = FinalizeShake.b2Offset := by decide

private theorem getD_bytesOf (d : DataMem) (a : BitVec 64) {n i : Nat} (hi : i < n) :
    (EthXmss.Model.Arm.bytesOf d a n).getD i 0 = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [EthXmss.Model.Arm.bytesOf, List.getD_eq_getElem?_getD, hi]

private theorem byteOf_mod' (x : BitVec 64) (k : Nat) :
    byteOf x k = UInt8.ofNat (x.toNat / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  simp only [byteOf, UInt8.toNat_ofNat']; omega

private theorem byteOf_xor_u64 (x y : BitVec 64) (k : Nat) :
    byteOf (x ^^^ y) k = byteOf x k ^^^ byteOf y k := by
  rw [byteOf_mod', byteOf_mod', byteOf_mod']; exact u64_xor_byte

private theorem byteOf_load8 {env : Env} {r k : Nat} {b : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (b, sz)) (hk : k < 8) :
    byteOf (env.load r 0 8) k = (env.mem0.get? (b + BitVec.ofNat 64 k)).getD 0 := by
  have h := EthXmss.Model.Arm.Sym.byteOf_load (env := env) (r := r) (off := 0) (n := 8) (t := k) hk (by decide)
  rw [show env.base r = b by simp [Env.base, hr], Nat.zero_add] at h; exact h

private theorem load1_eq (env : Env) {r off : Nat} {a : BitVec 64} {sz : Nat}
    (hr : env.regions[r]? = some (a, sz)) :
    env.load r off 1 = BitVec.ofNat 64 ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat := by
  unfold Env.load
  simp only [Env.base, hr, Option.map_some, Option.getD_some, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, Int.ofBytes, List.foldr]
  apply BitVec.eq_of_toNat_eq
  have hlt := ((env.mem0.get? (a + BitVec.ofNat 64 off)).getD 0).toNat_lt
  simp only [Int.zero_mul, Int.zero_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]; omega

private theorem byteOf_evalUBFM_lsr (x : BitVec 64) {k : Nat} (hk : k < 8) :
    byteOf (evalUBFM (w := .W64) x (8 * k) 63) 0 = byteOf x k := by
  have hmod : (8 * k) % 64 = 8 * k := Nat.mod_eq_of_lt (by omega)
  have hge : (63 : Nat) ≥ 8 * k := by omega
  have hlt : x.toNat / 2 ^ (8 * k) < 2 ^ (63 - 8 * k + 1) := by
    have := x.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 63 - 8 * k + 1 + 8 * k = 64 by omega]; exact this
  have hlt64 : x.toNat / 2 ^ (8 * k) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
  simp [byteOf, evalUBFM, BitVec.take, hmod, hge, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt]
  congr 1; exact Nat.mod_eq_of_lt hlt64

private theorem findWrite_b4_mem {L : List Write}
    (hL : ∀ j ∈ List.range 40,
      findWrite 2 j L =
        some (if j % 8 = 0 then .load 1 (8 * (j / 8)) 8
              else .un (.ubfm (8 * (j % 8)) 63) .W64 (.load 1 (8 * (j / 8)) 8), 0))
    {i : Nat} (hi : i < 40) :
    findWrite 2 i L =
      some (if i % 8 = 0 then .load 1 (8 * (i / 8)) 8
            else .un (.ubfm (8 * (i % 8)) 63) .W64 (.load 1 (8 * (i / 8)) 8), 0) :=
  hL i (List.mem_range.mpr hi)

variable [Host] {k : Nat}

/-- Run the 17-iteration XOR loop `FinalizeShake.b2` from `q = 0` to `q = 17` (exiting to `b3`). -/
private theorem xor_loop_spec (hp : Placed FinalizeShake.code k) {h : BitVec 64} {st0 : MachineState}
    (hpc0 : st0.pc = Host.addrOf (k + FinalizeShake.b2Offset))
    (hmap : Mapped st0.data.dmem h 344) (hnw : NoWrap h 344)
    (hx20 : st0.data.regs.X20.toBitVec = h) (hx8 : st0.data.regs.X8.toBitVec = 0#64) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + FinalizeShake.b3Offset) ∧
        (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
        st.data.regs.SP = st0.data.regs.SP ∧
        (∀ j < 136, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
          some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
        SameOutside st0.data.dmem st.data.dmem (InRange h 136) ∧
        Kept st0.data.dmem st.data.dmem) st0 := by
  let Inv (q : Nat) (st : MachineState) : Prop :=
    st.pc = Host.addrOf (k + FinalizeShake.b2Offset) ∧ q < 17 ∧
    st.data.regs.X20.toBitVec = h ∧ st.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * q) ∧
    (∀ r, calleeSaved r = true → st.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
    st.data.regs.SP = st0.data.regs.SP ∧
    (∀ j < 8 * q, st.data.dmem.get? (h + BitVec.ofNat 64 j) =
      some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
            (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
    SameOutside st0.data.dmem st.data.dmem (InRange h (8 * q)) ∧
    Kept st0.data.dmem st.data.dmem
  have step : ∀ q st, Inv q st →
      Eventually (step1 Host.exe) (fun st' =>
        (st'.pc = Host.addrOf (k + FinalizeShake.b3Offset) ∧
          (∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r) ∧
          st'.data.regs.SP = st0.data.regs.SP ∧
          (∀ j < 136, st'.data.dmem.get? (h + BitVec.ofNat 64 j) =
            some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
                  (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0)) ∧
          SameOutside st0.data.dmem st'.data.dmem (InRange h 136) ∧
          Kept st0.data.dmem st'.data.dmem) ∨ Inv (q + 1) st') st := by
    intro q st ⟨hpc, hlt, hx20s, hx8s, hcal, hsp, hxored, hsame, hkept⟩
    unfold NoWrap at hnw
    let p0 := h + BitVec.ofNat 64 (8 * q)
    let p1 := h + BitVec.ofNat 64 (200 + 8 * q)
    have hp0N : p0.toNat = h.toNat + 8 * q := add_toNat (by omega)
    have hp1N : p1.toNat = h.toNat + (200 + 8 * q) := add_toNat (by omega)
    let env := Env.ofMachine st.data [(p0, 8), (p1, 8)]
    have hwf : env.WF := Env.wf_of
      ⟨⟨fun j hj => by rw [addr_add]; exact hkept _ (hmap _ (by omega)), by unfold NoWrap; dsimp only; omega⟩,
       ⟨fun j hj => by rw [addr_add]; exact hkept _ (hmap _ (by omega)), by unfold NoWrap; dsimp only; omega⟩, trivial⟩
      (List.pairwise_pair.mpr (by unfold Apart; dsimp only; omega))
    have hm : Match env sB2 st.data := match_ofMachine ⟨rfl, nofun, rfl, nofun, trivial⟩ rfl trivial trivial trivial
      ⟨by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx20s, hx8s, p0],
       by sym_simp; simp [Env.ofMachine_regs, Reg64s.getXReg, hx20s, hx8s, p1, BitVec.add_assoc,
            BitVec.add_comm (BitVec.ofNat 64 (8 * q)), ← BitVec.ofNat_add], trivial⟩
    refine exec_at (infix_of FinalizeShake.b2_in_code (by decide) hp) fin_b2 hwf hpc hm
      fun st' hm' hpc' => ?_
    have hsav := Match.saved hm hm' hwf rfl rfl
    have hcal' : ∀ r, calleeSaved r = true → st'.data.regs.getXReg r = st0.data.regs.getXReg r :=
      fun r hr => (hsav.1 r hr).trans (hcal r hr)
    have hsp' : st'.data.regs.SP = st0.data.regs.SP := hsav.2.1.trans hsp
    have hx20' : st'.data.regs.X20.toBitVec = h := by
      rw [show st'.data.regs.X20 = st.data.regs.X20 from hsav.1 .X20 (by decide), hx20s]
    have hx8' : st'.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * (q + 1)) := by
      have h' := hm'.regs .X8 _ rfl; sym_simp at h'
      show (st'.data.regs.getXReg .X8).toBitVec = _
      rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx8s, ← BitVec.ofNat_add, Nat.mul_succ]
    have hkept' : Kept st0.data.dmem st'.data.dmem := fun p hp' => hm'.kept hwf p (hkept p hp')
    have hsame'_s : SameOutside st.data.dmem st'.data.dmem (InRange p0 8) := fun p hp' =>
      hm'.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        simp only [env, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
        dsimp only at h1 h2; exact hp' ((inRange_iff (by omega)).mpr (by omega))
    have hsame' : SameOutside st0.data.dmem st'.data.dmem (InRange h (8 * (q + 1))) := fun p hp' => by
      rw [hsame'_s p (fun h8 => hp' (by rw [inRange_iff (by omega), hp0N] at h8; rw [inRange_iff (by omega)]; omega)),
        hsame p (fun hq => hp' (by rw [inRange_iff (by omega)] at hq; rw [inRange_iff (by omega)]; omega))]
    have hxored' : ∀ j < 8 * (q + 1), st'.data.dmem.get? (h + BitVec.ofNat 64 j) =
        some ((st0.data.dmem.get? (h + BitVec.ofNat 64 j)).getD 0 ^^^
              (st0.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0) := fun j hj => by
      by_cases hltq : j < 8 * q
      · rw [hsame'_s _ (by rw [inRange_iff (by omega), hp0N, add_toNat (by omega)]; omega)]
        exact hxored j hltq
      · have hk : j - 8 * q < 8 := by omega
        have hm_j := hm'.mem 0 p0 8 rfl (j - 8 * q) hk
        rw [addr_add, show 8 * q + (j - 8 * q) = j by omega] at hm_j
        rw [hm_j]; simp only [memByte, findWrite, Nat.zero_le, Nat.zero_add, hk, and_self, ↓reduceIte, Nat.sub_zero]
        congr 1; sym_simp
        rw [byteOf_xor_u64, byteOf_load8 (r := 1) rfl hk, byteOf_load8 (r := 0) rfl hk]
        simp only [env, Env.ofMachine_mem0, p0, p1, addr_add,
          show 8 * q + (j - 8 * q) = j by omega, show 200 + 8 * q + (j - 8 * q) = 200 + j by omega]
        rw [hsame _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega),
          hsame _ (by rw [inRange_iff (by omega), add_toNat (by omega)]; omega), UInt8.xor_comm]
    simp only [PcOk] at hpc'; sym_simp at hpc'
    simp only [env, Env.ofMachine_regs, Reg64s.getXReg, hx8s] at hpc'
    have hcmp : (BitVec.ofNat 64 (8 * q) + 8#64 == 136#64) = decide (q + 1 = 17) := by
      rw [← BitVec.ofNat_add, show 8 * q + 8 = 8 * (q + 1) by omega]
      by_cases h17 : q + 1 = 17
      · rw [h17]; decide
      · simp only [h17, decide_false, beq_eq_false_iff_ne]
        intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
    rw [hcmp] at hpc'
    by_cases h17 : q + 1 = 17
    · simp only [h17, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
      rw [h17] at hxored' hsame'
      exact .done _ (.inl ⟨by rw [hpc', Nat.add_assoc, show FinalizeShake.b2Offset + FinalizeShake.b2.length = FinalizeShake.b3Offset by decide],
        hcal', hsp', hxored', hsame', hkept'⟩)
    · simp only [h17, decide_false, Bool.not_false, ↓reduceIte] at hpc'
      exact .done _ (.inr ⟨hpc'.trans (hp.label FinalizeShake.label_1_at), by omega,
        hx20', hx8', hcal', hsp', hxored', hsame', hkept'⟩)
  exact Sym.loop (fun μ st => ∃ q, μ = 17 - q ∧ Inv q st)
    (fun _ _ ⟨q, _, hI⟩ => Eventually.mono (step q _ hI) fun st' h =>
      h.imp_right fun h' => ⟨17 - (q + 1), by have := hI.2.1; omega, q + 1, rfl, h'⟩)
    ⟨0, rfl, ⟨hpc0, by decide, hx20, hx8, fun _ _ => rfl, rfl, fun _ hj => absurd hj (by omega),
      (fun _ _ => rfl), fun _ h => h⟩⟩

/-- Phase 1 of `Hasher::finalize_shake`: save frame, `memset` tail to 0, write `0x1F` and `0x80` pad bytes,
arriving at `FinalizeShake.b2Offset`. -/
private theorem pad_spec (hp : Placed FinalizeShake.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    {msg : List UInt8} (m0 : MachineData) (hpre : FinalizeShakePre msg m0) :
    let h := m0.regs.X0.toBitVec
    let frm := stackBelow m0 32
    Eventually (step1 Host.exe) (fun st1b =>
      st1b.pc = Host.addrOf (k + FinalizeShake.b2Offset) ∧
      st1b.data.regs.SP.toBitVec = frm ∧
      st1b.data.regs.X20.toBitVec = h ∧
      st1b.data.regs.X19 = m0.regs.X1 ∧
      st1b.data.regs.X8.toBitVec = 0#64 ∧
      (∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
        st1b.data.regs.getXReg r = m0.regs.getXReg r) ∧
      WordAt st1b.data.dmem (frm + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st1b.data.dmem (frm + 8#64) m0.regs.X21.toBitVec ∧
      WordAt st1b.data.dmem (frm + 16#64) m0.regs.X20.toBitVec ∧
      WordAt st1b.data.dmem (frm + 24#64) m0.regs.X19.toBitVec ∧
      (∀ j < 200, st1b.data.dmem.get? (h + BitVec.ofNat 64 j) = some 0) ∧
      (∀ j < 136, (st1b.data.dmem.get? (h + BitVec.ofNat 64 (200 + j))).getD 0 =
        (EthVRF.Shake.padBlock msg).getD j 0) ∧
      SameOutside m0.dmem st1b.data.dmem (fun p => InRange h 344 p ∨ InRange frm 32 p) ∧
      Kept m0.dmem st1b.data.dmem) { pc := Host.addrOf (k + FinalizeShake.entryOffset), data := m0 } := by
  obtain ⟨hposLt, hstk, _, hmapH, hnwH, hapH, _, hzero0, hmsg0, hposW0, _, _, _, _⟩ := id hpre
  set h := m0.regs.X0.toBitVec
  set sb := stackBelow m0 finalizeShakeStack
  set frm := stackBelow m0 32
  set pos := msg.length
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp224 : 224 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 224) (by simpa [UInt64.toNat_toBitVec] using hsp224)
    simpa [sb, stackBelow, finalizeShakeStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 32 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 32) (by
      have : 32 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hfrmNw : NoWrap frm 32 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 32 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 finalizeShakeStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact EthXmss.Proofs.Common.frame_sub_eq _ (n := 224) (m := 32) (by decide)] at this
  have hapFrmH : Apart frm 32 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH; omega
  let env0 := Env.ofMachine m0 [(frm, 32), (h, 344)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap0, hfrmNw⟩, ⟨hmapH, hnwH⟩, trivial⟩
    (List.pairwise_pair.mpr hapFrmH)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, nofun, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 32 from (BitVec.sub_add_cancel _ _).symm)
      ⟨(BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  have hposLoad0 : env0.load 1 336 8 = BitVec.ofNat 64 pos := load_of_wordAt (r := 1) hposW0
  refine exec_at (infix_of FinalizeShake.b0_in_code (by decide) hp) fin_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (frm, 32) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange frm 32) :=
    same_region hm0' hwf0 hb0_0 (by decide)
  have hslots0 :
      WordAt st0.data.dmem (frm + 0#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 8#64) m0.regs.X21.toBitVec ∧
      WordAt st0.data.dmem (frm + 16#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 24#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 0) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 8) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 16) (by decide) rfl) (by sym_simp; rfl),
     wordAt_of_eq (wordAt_write hm0' hb0_0 (o := 24) (by decide) rfl) (by sym_simp; rfl)⟩
  have hcalHigh0 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hmin135 : (if (BitVec.ofNat 64 pos).ult 135#64 = true then BitVec.ofNat 64 pos else 135#64) =
      BitVec.ofNat 64 pos := by
    by_cases h135 : pos = 135
    · rw [h135]; decide
    · have : (BitVec.ofNat 64 pos).ult 135#64 = true := by simp [BitVec.ult, BitVec.toNat_ofNat]; omega
      simp [this]
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero _)
  have hx20_0 : st0.data.regs.X20.toBitVec = h := (hm0'.regs .X20 _ rfl).trans (BitVec.add_zero _)
  have hx19_0 : st0.data.regs.X19 = m0.regs.X1 :=
    UInt64.toBitVec_inj.mp (by have h' := hm0'.regs .X19 _ rfl; sym_simp at h'; exact h')
  have hx21_0 : st0.data.regs.X21.toBitVec = h + BitVec.ofNat 64 pos := by
    have h' := hm0'.regs .X21 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135, show env0.base 1 = h from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
    exact h'
  have hx0_0 : st0.data.regs.X0.toBitVec = h + BitVec.ofNat 64 (200 + pos) := by
    have h' := hm0'.regs .X0 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135, show env0.base 1 = h from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at h'
    show (st0.data.regs.getXReg .X0).toBitVec = _
    rw [h', BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 pos), ← BitVec.ofNat_add]
  have hx1_0 : st0.data.regs.X1.toBitVec = 0#64 := by
    have h' := hm0'.regs .X1 _ rfl; sym_simp at h'; exact h'
  have hx2_0 : st0.data.regs.X2.toBitVec = BitVec.ofNat 64 (136 - pos) := by
    have h' := hm0'.regs .X2 _ rfl; sym_simp at h'
    rw [hposLoad0, hmin135] at h'
    show (st0.data.regs.getXReg .X2).toBitVec = _; rw [h']
    apply BitVec.eq_of_toNat_eq; rw [sub_toNat (by simp [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 136 - pos < 2 ^ 64)]
  have hx2_0N : st0.data.regs.X2.toNat = 136 - pos := by
    show st0.data.regs.X2.toBitVec.toNat = _; rw [hx2_0, BitVec.toNat_ofNat]; omega
  have hmsPre : MemsetPre st0.data :=
    ⟨by show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
        rw [hx0_0, hx2_0N]; intro j hj; rw [addr_add]; exact hke0 _ (hmapH _ (by omega)),
     by show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
        rw [hx0_0, hx2_0N]; unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  rw [hx0_0, hx2_0N, show st0.data.regs.X1.toUInt8 = 0 by
    show UInt8.ofNat st0.data.regs.X1.toBitVec.toNat = 0; rw [hx1_0]; rfl] at hfil1
  rw [hx0_0, hx2_0N] at hsame1_0
  have hpc1a : st1.pc = Host.addrOf (k + FinalizeShake.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show FinalizeShake.b0Offset + FinalizeShake.b0.length = FinalizeShake.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx20_1 : st1.data.regs.X20.toBitVec = h := by
    rw [show st1.data.regs.X20 = st0.data.regs.X20 from hsav1.1 .X20 (by decide), hx20_0]
  have hx19_1 : st1.data.regs.X19 = m0.regs.X1 := (hsav1.1 .X19 (by decide)).trans hx19_0
  have hx21_1 : st1.data.regs.X21.toBitVec = h + BitVec.ofNat 64 pos := by
    rw [show st1.data.regs.X21 = st0.data.regs.X21 from hsav1.1 .X21 (by decide), hx21_0]
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  let padAddr := h + BitVec.ofNat 64 (200 + pos)
  have hpadNw : NoWrap padAddr 1 := by unfold NoWrap at hnwH ⊢; rw [add_toNat (by omega)]; omega
  let env1a := Env.ofMachine st1.data [(padAddr, 1)]
  have hwf1a : env1a.WF := Env.wf_of ⟨⟨fun j hj => by
    rw [show j = 0 by omega, BitVec.add_zero]; exact hke1 _ (hmapH (200 + pos) (by omega)), hpadNw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1a : Match env1a sB1a st1.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨by show (st1.data.regs.getXReg .X21).toBitVec = _
        sym_simp
        rw [show (st1.data.regs.getXReg .X21).toBitVec = h + BitVec.ofNat 64 pos from hx21_1,
          show env1a.base 0 = padAddr from rfl]
        simp only [padAddr]
        rw [BitVec.ofNat_add, BitVec.add_comm (200#64 : BitVec 64), ← BitVec.add_assoc h,
          BitVec.add_assoc (h + BitVec.ofNat 64 pos),
          show (200#64 : BitVec 64) + BitVec.ofInt 64 (-200) = 0#64 by decide,
          BitVec.add_zero], trivial⟩
    trivial trivial trivial
  refine exec_at (infix_of b1a_in_code (by decide) hp) fin_b1a hwf1a hpc1a hm1a
    fun st1a hm1a' hpc1a' => ?_
  have hpc1b : st1a.pc = Host.addrOf (k + (FinalizeShake.b1Offset + 4)) := by
    simp only [PcOk] at hpc1a'; rw [hpc1a', Nat.add_assoc]; rfl
  have hsav1a := Match.saved hm1a hm1a' hwf1a rfl rfl
  have hsp1a : st1a.data.regs.SP.toBitVec = frm := by rw [hsav1a.2.1, hsp1]
  have hx20_1a : st1a.data.regs.X20.toBitVec = h := by
    rw [show st1a.data.regs.X20 = st1.data.regs.X20 from hsav1a.1 .X20 (by decide), hx20_1]
  have hx19_1a : st1a.data.regs.X19 = m0.regs.X1 := (hsav1a.1 .X19 (by decide)).trans hx19_1
  have hx8_1a : st1a.data.regs.X8.toBitVec = 0#64 := by
    have h' := hm1a'.regs .X8 _ rfl; sym_simp at h'; exact h'
  have hke1a : Kept m0.dmem st1a.data.dmem := fun p hp' => hm1a'.kept hwf1a p (hke1 p hp')
  have hsame1a_1 : SameOutside st1.data.dmem st1a.data.dmem (InRange padAddr 1) := fun p hp' =>
    hm1a'.get?_mem0 hwf1a fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      simp only [env1a, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
      dsimp only at h1 h2; exact hp' ((inRange_iff hpadNw).mpr (by omega))
  have hpadByte1a : st1a.data.dmem.get? padAddr = some 0x1F := by
    have hm_0 := hm1a'.mem 0 padAddr 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at hm_0; rw [hm_0]
    simp only [memByte, findWrite]
    have hl0 : env1a.load 0 0 1 = 0#64 := by
      rw [load1_eq env1a (r := 0) (off := 0) rfl]; simp only [env1a, Env.ofMachine_mem0, BitVec.add_zero]
      have hf := hfil1 0 (by simp; omega); rw [BitVec.add_zero, List.getElem_replicate] at hf
      rw [hf]; rfl
    change some (byteOf (Sym.eval env1a (.bin .eor .W32 (.load 0 0 1) (.lit 31))) 0) = some 0x1F
    sym_simp; rw [hl0]; rfl
  let env1b := Env.ofMachine st1a.data [(h, 344)]
  have hwf1b : env1b.WF := Env.wf_of ⟨⟨fun j hj => hke1a _ (hmapH j hj), hnwH⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm1b : Match env1b sB1b st1a.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨hx20_1a.trans (BitVec.add_zero h).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b1b_in_code (by decide) hp) fin_b1b hwf1b hpc1b hm1b
    fun st1b hm1b' hpc1b' => ?_
  have hsav1b := Match.saved hm1b hm1b' hwf1b rfl rfl
  have hsame1b_1a : SameOutside st1a.data.dmem st1b.data.dmem (InRange (h + 335#64) 1) := fun p hp' =>
    hm1b'.get?_mem0 hwf1b fun ⟨w, hw, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
      simp only [env1b, Env.ofMachine, List.getElem?_cons_zero] at hb; cases hb
      dsimp only at h1 h2; apply hp'
      unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)]; omega
  have hsame1b_st0 : SameOutside st0.data.dmem st1b.data.dmem (InRange h 344) := fun p hp' => by
    rw [hsame1b_1a p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega)),
      hsame1a_1 p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega)] at h1
          rw [inRange_iff hnwH]; omega)),
      hsame1_0 p (fun h1 => hp' (by
          unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; rw [inRange_iff hnwH]; omega))]
  have liftSlot1b : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 32 →
      WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame1b_st0 _ (by
      unfold NoWrap at hnwH; unfold Apart at hapFrmH
      rw [inRange_iff hnwH, add_toNat (by omega)]; omega), ← addr_add]
    exact hw j (by simp [hj])
  refine .done _ ⟨?_, by rw [hsav1b.2.1, hsp1a],
    by rw [show st1b.data.regs.X20 = st1a.data.regs.X20 from hsav1b.1 .X20 (by decide), hx20_1a],
    (hsav1b.1 .X19 (by decide)).trans hx19_1a,
    by show (st1b.data.regs.getXReg .X8).toBitVec = _
       rw [Match.reg_eq (r := .X8) hm1b hm1b' rfl rfl]; exact hx8_1a,
    fun r hr => by
      have hcal : calleeSaved r = true := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hsav1b.1 r hcal).trans ((hsav1a.1 r hcal).trans ((hsav1.1 r hcal).trans (hcalHigh0 r hr))),
    liftSlot1b (by decide) hslots0.1, liftSlot1b (by decide) hslots0.2.1,
    liftSlot1b (by decide) hslots0.2.2.1, liftSlot1b (by decide) hslots0.2.2.2,
    ?_, ?_, ?_, fun p hp' => hm1b'.kept hwf1b p (hke1a p hp')⟩
  · simp only [PcOk] at hpc1b'; rw [hpc1b', Nat.add_assoc, b1b_next]
  · intro j hj
    rw [hsame1b_1a _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw, add_toNat (by omega),
          add_toNat (by omega)]; omega),
      hsame1_0 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega),
      hsame0 _ (by unfold NoWrap at hnwH; unfold Apart at hapFrmH; rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega)]
    have hz := hzero0 j (by rw [List.length_replicate]; exact hj)
    rwa [List.getElem_replicate] at hz
  · intro j hj
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [padBlock_length hposLt]; exact hj), Option.getD_some,
      padBlock_getElem hposLt (by rw [padBlock_length hposLt]; exact hj)]
    by_cases h135 : j = 135
    · subst h135
      have hm_335 := hm1b'.mem 0 h 344 rfl 335 (by decide)
      rw [hm_335]; simp only [memByte, findWrite, Nat.le_refl, show (335 : Nat) < 335 + 1 by decide,
        and_self, ↓reduceIte, Nat.sub_self, Option.getD_some]
      have hl335 := load1_eq env1b (r := 0) (off := 335) rfl
      have hb335 : (st1a.data.dmem.get? (h + 335#64)).getD 0 =
          if pos = 135 then (0x1F : UInt8) else 0 := by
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
      change byteOf (Sym.eval env1b (.bin .eor .W32 (.load 0 335 1) (.lit 128))) 0 = _
      sym_simp; rw [hl335]; simp only [env1b, Env.ofMachine_mem0, hb335]
      unfold padByte
      by_cases hp135 : pos = 135
      · have hm135 : msg.length = 135 := hp135
        simp only [hp135, hm135, ↓reduceIte, Nat.lt_irrefl]; rfl
      · have hnotlt : ¬(135 < msg.length) := by omega
        have hm135 : (135 : Nat) ≠ msg.length := fun h => hp135 h.symm
        simp only [hp135, hnotlt, hm135, ↓reduceIte]; rfl
    · rw [hsame1b_1a _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega), add_toNat (by omega)]; omega)]
      by_cases hlt : j < pos
      · rw [hsame1a_1 _ (by unfold NoWrap at hnwH; rw [inRange_iff hpadNw,
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hsame1_0 _ (by unfold NoWrap at hnwH; rw [inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)]; omega),
          hsame0 _ (by unfold NoWrap at hnwH; unfold Apart at hapFrmH; rw [inRange_iff hfrmNw, add_toNat (by omega)]; omega)]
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
          simp only [padByte, hltM, hneM, h135, ↓reduceIte]
  · intro p hp'
    rw [hsame1b_st0 p (fun h1 => hp' (.inl h1)), hsame0 p (fun h1 => hp' (.inr h1))]

/-- **AArch64 `Hasher::finalize_shake` meets its specification on short messages (`msg.length < 136`).** -/
theorem finalizeShake_spec (hp : Placed FinalizeShake.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label KeccakF.entryLabel) VrfKeccakFPre VrfKeccakFPost)
    {msg : List UInt8} :
    Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg) := by
  intro m0 hpre
  obtain ⟨hposLt, hstk, ⟨hrcB, hrcNw, hrcAp⟩, hmapH, hnwH, hapH, hapRcH,
          _, _, _, hmapO, hnwO, hapO, hapHO⟩ := id hpre
  set h := m0.regs.X0.toBitVec
  set out := m0.regs.X1.toBitVec
  set sb := stackBelow m0 finalizeShakeStack
  set frm := stackBelow m0 32
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp224 : 224 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 224) (by simpa [UInt64.toNat_toBitVec] using hsp224)
    simpa [sb, stackBelow, finalizeShakeStack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = m0.regs.SP.toNat - 32 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 32) (by
      have : 32 ≤ m0.regs.SP.toNat := by omega
      simpa [UInt64.toNat_toBitVec] using this)
    simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
  have hsbNw224 : NoWrap sb 224 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 32 := by unfold NoWrap; omega
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 32 := fun i hi => by
    have := hstk.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 finalizeShakeStack + BitVec.ofNat 64 (192 + i) = frm + BitVec.ofNat 64 i by
      rw [← addr_add]; congr 1; exact EthXmss.Proofs.Common.frame_sub_eq _ (n := 224) (m := 32) (by decide)] at this
  have hapFrmH : Apart frm 32 h 344 := by
    unfold Apart at hapH ⊢
    change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH; omega
  have hapFrmO : Apart frm 32 out 40 := by
    unfold Apart at hapO ⊢
    change out.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 224 ≤ out.toNat at hapO; omega
  rw [hp.label FinalizeShake.entry_at]
  refine Eventually.bind (pad_spec hp hmemset m0 hpre)
    fun st1b ⟨hpc2, hsp1b, hx20_1b, hx19_1b, hx8_1b, hcalHigh1b, hs1_0, hs1_8, hs1_16, hs1_24,
              hstUnch1b, hbuf1b, hsame1b, hke1b⟩ => ?_
  refine Eventually.bind (xor_loop_spec hp hpc2 (fun j hj => hke1b _ (hmapH j hj)) hnwH hx20_1b hx8_1b)
    fun st3 ⟨hpc3, hcal3_1b, hsp3_1b, hxored3, hsame3_1b, hkept3_1b⟩ => ?_
  have hsp3 : st3.data.regs.SP.toBitVec = frm := by rw [hsp3_1b, hsp1b]
  have hx20_3 : st3.data.regs.X20.toBitVec = h := by
    rw [show st3.data.regs.X20 = st1b.data.regs.X20 from hcal3_1b .X20 (by decide), hx20_1b]
  have hx19_3 : st3.data.regs.X19 = m0.regs.X1 := (hcal3_1b .X19 (by decide)).trans hx19_1b
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hkept3_1b p (hke1b p hp')
  have hsame3 : SameOutside m0.dmem st3.data.dmem (fun p => InRange h 344 p ∨ InRange sb finalizeShakeStack p) := fun p hp' => by
    rw [hsame3_1b p (fun h1 => hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))),
      hsame1b p (fun h1 => h1.elim (fun ha => hp' (.inl ha))
        (fun hb => hp' (.inr (by rw [inRange_iff hfrmNw] at hb; rw [inRange_iff hsbNw224]; omega))))]
  have hxor200 : EthXmss.Model.Arm.bytesOf st3.data.dmem h 200 =
      xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock msg) := by
    apply ext_getD (by simp [EthXmss.Model.Arm.bytesOf, xorBlock, length_stateBytes])
    intro j hj
    have hj200 : j < 200 := by simpa [EthXmss.Model.Arm.bytesOf] using hj
    rw [getD_bytesOf _ _ hj200, getD_xorBlock _ _ hj200]
    have hrep0 : (List.replicate 200 (0 : UInt8)).getD j 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hj200),
        List.getElem_replicate, Option.getD_some]
    by_cases h136 : j < 136
    · rw [if_pos_eq h136, hrep0, hxored3 j h136, Option.getD_some, hstUnch1b j hj200, Option.getD_some, hbuf1b j h136]
    · rw [if_neg_eq h136, hrep0, hsame3_1b _ (by
        unfold NoWrap at hnwH
        rw [inRange_iff (by omega), add_toNat (by omega)]; omega), hstUnch1b j hj200, Option.getD_some]
  refine exec_at (infix_of FinalizeShake.b3_in_code (by decide) hp) fin_b3 (Env.wf_nil _) hpc3
    (match_nil _) fun st3b hm3b hpc3b => ?_
  have hd3b : st3b.data.dmem = st3.data.dmem := hm3b.dmem_eq (Env.wf_nil _) rfl
  have hsav3b := Match.saved (match_nil _) hm3b (Env.wf_nil _) rfl rfl
  have hsp3b : st3b.data.regs.SP.toBitVec = frm := by rw [hsav3b.2.1, hsp3]
  have hx20_3b : st3b.data.regs.X20.toBitVec = h := by
    rw [show st3b.data.regs.X20 = st3.data.regs.X20 from hsav3b.1 .X20 (by decide), hx20_3]
  have hx19_3b : st3b.data.regs.X19 = m0.regs.X1 := (hsav3b.1 .X19 (by decide)).trans hx19_3
  have hx0_3b : st3b.data.regs.X0.toBitVec = h := by
    have h' := hm3b.regs .X0 _ rfl; sym_simp at h'
    show (st3b.data.regs.getXReg .X0).toBitVec = _
    rw [h', Env.ofMachine_regs, Reg64s.getXReg, hx20_3]
  have hsbKf : stackBelow st3b.data vrfKeccakFStack = sb := by
    unfold stackBelow; rw [hsp3b]; change (m0.regs.SP.toBitVec - 32#64) - 192#64 = m0.regs.SP.toBitVec - 224#64
    rw [BitVec.sub_sub]; rfl
  have hkfPre : VrfKeccakFPre st3b.data := by
    refine ⟨⟨by show st3b.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp3b]; exact hfrmAl,
      by show 192 ≤ st3b.data.regs.SP.toBitVec.toNat; rw [hsp3b]; omega, fun j hj => by
        rw [show st3b.data.regs.SP.toBitVec - BitVec.ofNat 64 vrfKeccakFStack = sb from hsbKf, hd3b]
        exact hke3 _ (hstk.2.2 j (by change j < 192 at hj; show j < 224; omega))⟩,
      ⟨fun j hj => by
        have hrcL : rcBytes.length = 192 := by
          rw [show rcBytes = Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
            Native.Keccak.Proof.length_wordsBytes]; rfl
        have hj192 : j < 192 := hrcL ▸ hj
        rw [hd3b, hsame3 _ (by
          rintro (h1 | h2)
          · unfold NoWrap at hnwH hrcNw; unfold Apart at hapRcH
            rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
          · unfold NoWrap at hrcNw; unfold Apart at hrcAp
            change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 224 ≤ vrfRcAddr.toNat at hrcAp
            rw [inRange_iff hsbNw224, add_toNat (by omega)] at h2; omega)]
        exact hrcB j hj, hrcNw, by
          rw [hsbKf]; unfold Apart at hrcAp ⊢
          change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 224 ≤ vrfRcAddr.toNat at hrcAp
          change vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 192 ≤ vrfRcAddr.toNat; omega⟩,
      by rw [hx0_3b, hd3b]; exact fun j hj => hke3 _ (hmapH j (by omega)),
      by rw [hx0_3b]; unfold NoWrap at hnwH ⊢; omega,
      by rw [hx0_3b, hsbKf]; unfold Apart at hapH ⊢
         change h.toNat + 344 ≤ sb.toNat ∨ sb.toNat + 224 ≤ h.toNat at hapH
         change h.toNat + 200 ≤ sb.toNat ∨ sb.toNat + 192 ≤ h.toNat; omega,
      by rw [hx0_3b]; unfold Apart at hapRcH ⊢; omega⟩
  refine call_then hpc3b hkf hkfPre fun st4 hpc4 hkfPost => ?_
  obtain ⟨hkfOut, hsame4_3b, hsav4⟩ := hkfPost
  rw [hx0_3b, hd3b, hxor200] at hkfOut
  rw [hx0_3b, hsbKf, hd3b] at hsame4_3b
  have hpc4' : st4.pc = Host.addrOf (k + FinalizeShake.b4Offset) := by
    rw [hpc4, Nat.add_assoc, show FinalizeShake.b3Offset + FinalizeShake.b3.length = FinalizeShake.b4Offset by decide]
  have hsp4 : st4.data.regs.SP.toBitVec = frm := by rw [hsav4.2.1, hsp3b]
  have hx20_4 : st4.data.regs.X20.toBitVec = h := by
    rw [show st4.data.regs.X20 = st3b.data.regs.X20 from hsav4.1 .X20 (by decide), hx20_3b]
  have hx19_4 : st4.data.regs.X19 = m0.regs.X1 := (hsav4.1 .X19 (by decide)).trans hx19_3b
  have hcalHigh4 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29] →
      st4.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    have hcal : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hsav4.1 r hcal).trans ((hsav3b.1 r hcal).trans ((hcal3_1b r hcal).trans (hcalHigh1b r hr)))
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hsav4.2.2 p (by rw [hd3b]; exact hke3 p hp')
  have hsame4_1b : SameOutside st1b.data.dmem st4.data.dmem (fun p => InRange h 344 p ∨ InRange sb 192 p) := fun p hp' => by
    rw [hsame4_3b p (by
      rintro (h1 | h2)
      · exact hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega))
      · exact hp' (.inr h2)),
      hsame3_1b p (fun h1 => hp' (.inl (by unfold NoWrap at hnwH; rw [inRange_iff (by omega)] at h1; rw [inRange_iff hnwH]; omega)))]
  have hsame4 : SameOutside m0.dmem st4.data.dmem (fun p => InRange h 344 p ∨ InRange sb finalizeShakeStack p) := fun p hp' => by
    rw [hsame4_1b p (fun h1 => h1.elim (fun ha => hp' (.inl ha)) (fun hb => hp' (.inr (by
      change InRange sb 192 p at hb
      rw [inRange_iff (by unfold NoWrap at hsbNw224; omega)] at hb; rw [inRange_iff hsbNw224]; omega)))),
      hsame1b p (fun h1 => h1.elim (fun ha => hp' (.inl ha))
        (fun hb => hp' (.inr (by rw [inRange_iff hfrmNw] at hb; rw [inRange_iff hsbNw224]; omega))))]
  have liftSlot4 : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 32 →
      WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st4.data.dmem (frm + BitVec.ofNat 64 o) v := by
    intro o v ho hw j hj; simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame4_1b _ (by
      rintro (h1 | h2)
      · unfold NoWrap at hnwH; unfold Apart at hapFrmH
        rw [inRange_iff hnwH, add_toNat (by omega)] at h1; omega
      · rw [inRange_iff (by omega), add_toNat (by omega), hfrmN, hsbN] at h2; omega), ← addr_add]
    exact hw j (by simp [hj])
  have s30 := liftSlot4 (by decide) hs1_0
  have s21 := liftSlot4 (by decide) hs1_8
  have s20 := liftSlot4 (by decide) hs1_16
  have s19 := liftSlot4 (by decide) hs1_24
  -- Step 4: b4 (store 40 bytes from [h..h+40) to [out..out+40), restore x20, x19, x30, x21, sp += 32, ret)
  let env4 := Env.ofMachine st4.data [(frm, 32), (h, 344), (out, 40)]
  have hwf4 : env4.WF := Env.wf_of
    ⟨⟨fun j hj => hke4 _ (hfrmMap0 j hj), hfrmNw⟩,
     ⟨fun j hj => hke4 _ (hmapH j hj), hnwH⟩,
     ⟨fun j hj => hke4 _ (hmapO j hj), hnwO⟩, trivial⟩
    (by
      refine List.Pairwise.cons ?_ (List.pairwise_pair.mpr hapHO)
      intro _ h'; simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl; exact hapFrmH; exact hapFrmO)
  have hm4 : Match env4 sB4 st4.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, nofun, rfl, nofun, trivial⟩
      (hsp4.trans (BitVec.add_zero _).symm)
      ⟨hx20_4.trans (BitVec.add_zero _).symm,
       by show st4.data.regs.X19.toBitVec = _; rw [hx19_4]; exact (BitVec.add_zero out).symm, trivial⟩
      trivial trivial trivial
  have hkfLen : (keccakF (xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock msg))).length = 200 := by
    rw [keccakF, length_stateBytes]
  have hshake40Eq : LeanVrf.shake40 msg =
      (keccakF (xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock msg))).take 40 :=
    shake40_short hposLt
  generalize keccakF (xorBlock (List.replicate 200 0) (EthVRF.Shake.padBlock msg)) = kfOut at hkfOut hkfLen hshake40Eq
  have hkfByte : ∀ o t (ht : t < 8) (ho : o + 8 ≤ 40),
      byteOf (evalUBFM (w := .W64) (env4.load 1 o 8) (8 * t) 63) 0 = kfOut[o + t]'(by omega) := fun o t ht ho => by
    rw [byteOf_evalUBFM_lsr _ ht]
    have hbl := byteOf_load (env := env4) (r := 1) (off := o) (n := 8) ht (by decide)
    rw [hbl, Env.base_ofMachine _ _ _ rfl, show env4.mem0 = st4.data.dmem from rfl]
    rw [hkfOut (o + t) (by omega), Option.getD_some]
  have hkfByte0 : ∀ o (ho : o + 8 ≤ 40),
      byteOf (env4.load 1 o 8) 0 = kfOut[o]'(by omega) := fun o ho => by
    have hbl := byteOf_load (env := env4) (r := 1) (off := o) (n := 8) (by decide : 0 < 8) (by decide)
    rw [hbl, Env.base_ofMachine _ _ _ rfl, show env4.mem0 = st4.data.dmem from rfl, Nat.add_zero]
    rw [hkfOut o (by omega), Option.getD_some]
  refine exec_at (infix_of FinalizeShake.b4_in_code (by decide) hp) fin_b4 hwf4 hpc4' hm4
    fun st5 hm5 hpc5 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have hx30 : st5.data.regs.X30 = m0.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm5.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) s30))
    simp only [PcOk] at hpc5; rw [hpc5, retOf, retOf, hx30]
  · rw [hshake40Eq]
    intro i hi
    have hi40 : i < 40 := by rw [List.length_take, hkfLen] at hi; omega
    simp only [List.getElem_take]
    rw [hm5.mem 2 out 40 rfl i hi40, memByte, findWrite_b4_mem (by decide +kernel) hi40]
    dsimp only
    congr 1
    split_ifs with hmod
    · have hiEq : 8 * (i / 8) = i := by omega
      have hres := hkfByte0 (8 * (i / 8)) (by omega)
      simpa only [Sym.eval, hiEq] using hres
    · have hiEq : 8 * (i / 8) + i % 8 = i := by omega
      have hres := hkfByte (8 * (i / 8)) (i % 8) (by omega) (by omega)
      simpa only [Sym.eval, UnOp.apply, low_W64, ext_W64, hiEq] using hres
  · have hb4_2 : env4.regions[2]? = some (out, 40) := rfl
    intro p hp'
    rw [same_region hm5 hwf4 hb4_2 (by decide) p (fun h => hp' (.inl h)),
        show env4.mem0 = st4.data.dmem from rfl,
        hsame4 p (fun h1 => h1.elim (fun ha => hp' (.inr (.inl ha))) (fun hb => hp' (.inr (.inr hb))))]
  · refine ⟨?_, ?_, fun p hp' => hm5.kept hwf4 p (hke4 p hp')⟩
    · intro r hr
      cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
      · exact UInt64.eq_of_toBitVec_eq ((hm5.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) s19))
      · exact UInt64.eq_of_toBitVec_eq ((hm5.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) s20))
      · exact UInt64.eq_of_toBitVec_eq ((hm5.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) s21))
      · exact (Match.reg_eq (r := .X22) hm4 hm5 rfl rfl).trans (hcalHigh4 .X22 (by simp))
      · exact (Match.reg_eq (r := .X23) hm4 hm5 rfl rfl).trans (hcalHigh4 .X23 (by simp))
      · exact (Match.reg_eq (r := .X24) hm4 hm5 rfl rfl).trans (hcalHigh4 .X24 (by simp))
      · exact (Match.reg_eq (r := .X25) hm4 hm5 rfl rfl).trans (hcalHigh4 .X25 (by simp))
      · exact (Match.reg_eq (r := .X26) hm4 hm5 rfl rfl).trans (hcalHigh4 .X26 (by simp))
      · exact (Match.reg_eq (r := .X27) hm4 hm5 rfl rfl).trans (hcalHigh4 .X27 (by simp))
      · exact (Match.reg_eq (r := .X28) hm4 hm5 rfl rfl).trans (hcalHigh4 .X28 (by simp))
      · exact (Match.reg_eq (r := .X29) hm4 hm5 rfl rfl).trans (hcalHigh4 .X29 (by simp))
    · apply UInt64.eq_of_toBitVec_eq
      refine (hm5.sp).trans ?_
      exact BitVec.sub_add_cancel _ _

end

end EthVRF.Proofs.Arm.FinalizeShake
