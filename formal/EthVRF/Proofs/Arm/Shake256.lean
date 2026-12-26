module

public import EthVRF.Proofs.Arm.Shake256Blocks
public import EthVRF.Proofs.Arm.Mem
public import EthVRF.Proofs.Arm.Update
public import EthVRF.Proofs.Arm.FinalizeShake
public import EthVRF.Proofs.Common.ShakeBridge

/-!
# Verified AArch64 `shake256` (2-or-3-part short-message specialization)

Proves `shake256_spec`: on 2 or 3 non-empty byte parts whose total length is `< 136`, AArch64
`shake256(parts, count, out)` zeroes a local `Hasher` at `sp + 8`, absorbs each part via
`Hasher::update`, calls `Hasher::finalize_shake(&mut hasher, out)` to write
`LeanVrf.shake40 (parts.flatMap Prod.snd)` to `out[0..40)`, modifies no memory outside `out[0..40)`
and its 624-byte stack frame, and preserves AAPCS64 callee-saved registers and SP.
-/

namespace EthVRF.Proofs.Arm.Shake256

open EthXmss.Model EthXmss.Model.Keccak EthXmss.Model.Arm EthXmss.Model.Arm.Sym EthXmss.Model.Arm.KeccakF
open EthVRF.Asm.Arm.Vrf EthVRF.Proofs.Arm.Mem EthVRF.Proofs.Arm.KeccakF
open EthVRF.Proofs.Arm.Update EthVRF.Proofs.Arm.FinalizeShake EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry SP used by AArch64 `shake256`: 400 frame + 224 (`finalize_shake`). -/
abbrev shake256Stack : Nat := 624

/-- Precondition for AArch64 `shake256(parts, count, out)`. -/
def Shake256Pre [Labels] (parts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop :=
  let partsPtr := m.regs.X0.toBitVec
  let count := m.regs.X1.toNat
  let outPtr := m.regs.X2.toBitVec
  let sb := stackBelow m shake256Stack
  (parts.length = 2 ∨ parts.length = 3) ∧
  count = parts.length ∧
  (∀ p ∈ parts, 0 < p.2.length) ∧
  (parts.flatMap Prod.snd).length < 136 ∧
  StackOk m shake256Stack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 sb shake256Stack) ∧
  NoWrap partsPtr (16 * parts.length) ∧
  Apart partsPtr (16 * parts.length) sb shake256Stack ∧
  (∀ i (hi : i < parts.length),
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * i)) (parts[i]'hi).1 ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * i + 8)) (BitVec.ofNat 64 (parts[i]'hi).2.length) ∧
    BytesAt m.dmem (parts[i]'hi).1 (parts[i]'hi).2 ∧
    NoWrap (parts[i]'hi).1 (parts[i]'hi).2.length ∧
    Apart (parts[i]'hi).1 (parts[i]'hi).2.length sb shake256Stack) ∧
  Mapped m.dmem outPtr 40 ∧ NoWrap outPtr 40 ∧ Apart outPtr 40 sb shake256Stack

/-- Postcondition for AArch64 `shake256(parts, count, out)`. -/
def Shake256Post (parts : List (BitVec 64 × List UInt8)) (m m' : MachineData) : Prop :=
  let outPtr := m.regs.X2.toBitVec
  let sb := stackBelow m shake256Stack
  BytesAt m'.dmem outPtr (LeanVrf.shake40 (parts.flatMap Prod.snd)) ∧
  SameOutside m.dmem m'.dmem (fun a => InRange outPtr 40 a ∨ InRange sb shake256Stack a) ∧
  Saved m m'

end

public section

private theorem rcBytes_length : rcBytes.length = 192 := by
  show (EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes).length = 192
  rw [show EthXmss.Parameters.keccakRC.flatMap EthXmss.Protocol.KeccakHash.wordBytes =
    Native.Keccak.wordsBytes EthXmss.Parameters.keccakRC from rfl,
    Native.Keccak.Proof.length_wordsBytes]; rfl

private theorem wordAt_zero_of_bytesAt {d : DataMem} {a : BitVec 64}
    (h : BytesAt d a (List.replicate 8 0)) : WordAt d a 0#64 := fun i hi => by
  simp only [List.length_map, List.length_range] at hi
  have := h i (by simp only [List.length_replicate]; exact hi)
  simp only [List.getElem_replicate] at this
  simpa [byteOf] using this

private theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (hx : BytesAt d a xs) (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) :
    BytesAt d a (xs ++ ys) := fun i hi => by
  rw [List.length_append] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]; exact hx i hlt
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by omega)
    rwa [addr_add, show xs.length + (i - xs.length) = i by omega] at this

private theorem flatMap_len_two {α β : Type} (f : α → List β) {l : List α} (h : l.length = 2) :
    l.flatMap f = f (l[0]'(by omega)) ++ f (l[1]'(by omega)) := by
  match l, h with | [a, b], _ => simp

private theorem flatMap_len_three {α β : Type} (f : α → List β) {l : List α} (h : l.length = 3) :
    l.flatMap f = f (l[0]'(by omega)) ++ f (l[1]'(by omega)) ++ f (l[2]'(by omega)) := by
  match l, h with | [a, b, c], _ => simp [List.append_assoc]

/-- Helper: state at `.LShake256_2` (`b5Offset`) after absorbing all parts. -/
private structure AfterAbsorb [Host] (m0 : MachineData) (msg : List UInt8) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b5Offset)
  sp : st.data.regs.SP.toBitVec = stackBelow m0 400
  x19 : st.data.regs.X19 = m0.regs.X2
  x22_28 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
    st.data.regs.getXReg r = m0.regs.getXReg r
  saved :
    WordAt st.data.dmem (stackBelow m0 400 + 352#64) m0.regs.X29.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 368#64) m0.regs.X30.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 376#64) m0.regs.X21.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 384#64) m0.regs.X20.toBitVec ∧
    WordAt st.data.dmem (stackBelow m0 400 + 392#64) m0.regs.X19.toBitVec
  state0 : BytesAt st.data.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0)
  buf : BytesAt st.data.dmem (stackBelow m0 400 + 208#64) msg
  pos : WordAt st.data.dmem (stackBelow m0 400 + 344#64) (BitVec.ofNat 64 msg.length)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem

/-- Run one `update` call (`b1`, `b2`, or `b4`) on part `idx`. -/
private theorem run_update_part [Host] {k : Nat}
    (hp : Placed Shake256.code k)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    {m0 st : MachineData} {parts : List (BitVec 64 × List UInt8)}
    (hpre : Shake256Pre parts m0)
    {blk : List Directive} {blkOff nextOff szP : Nat} {S' : SState}
    (hInfix : blk.IsInfixAt Shake256.code blkOff) (hne : blk ≠ [])
    (hszP : szP ≤ 16 * parts.length)
    (hExec : exec blk (init [(400, true), (szP, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]) =
      some (S', .call Update.entryLabel))
    (hNext : blkOff + blk.length = nextOff)
    {idx : Nat} (hidx : idx < parts.length)
    (hS'sp : S'.sp = .ptr 0 0)
    (hS'mem : S'.mem = [])
    (hS'x0 : S'.reg .X0 = some (.ptr 0 8))
    (hS'x1 : S'.reg .X1 = some (.load 1 (16 * idx) 8))
    (hS'x2 : S'.reg .X2 = some (.load 1 (16 * idx + 8) 8))
    (hS'x20 : S'.reg .X20 = some (.ptr 1 0))
    (hS'keep : ∀ r, r ∈ [XReg.X19, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      S'.reg r = some (.reg r))
    {acc : List UInt8} (hsum : acc.length + (parts[idx]'hidx).2.length < 136)
    (hsp : st.regs.SP.toBitVec = stackBelow m0 400)
    (hx20 : st.regs.X20 = m0.regs.X0)
    (hstate : BytesAt st.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0))
    (hbuf : BytesAt st.dmem (stackBelow m0 400 + 208#64) acc)
    (hpos : WordAt st.dmem (stackBelow m0 400 + 344#64) (BitVec.ofNat 64 acc.length))
    (hsame : SameOutside m0.dmem st.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack))
    (hkept : Kept m0.dmem st.dmem) :
    Eventually (step1 Host.exe) (fun st' =>
      st'.pc = Host.addrOf (k + nextOff) ∧
      st'.data.regs.SP.toBitVec = stackBelow m0 400 ∧
      (∀ r, r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
        st'.data.regs.getXReg r = st.regs.getXReg r) ∧
      (∀ o, 352 ≤ o → o < 400 →
        st'.data.dmem.get? (stackBelow m0 400 + BitVec.ofNat 64 o) =
        st.dmem.get? (stackBelow m0 400 + BitVec.ofNat 64 o)) ∧
      BytesAt st'.data.dmem (stackBelow m0 400 + 8#64) (List.replicate 200 0) ∧
      BytesAt st'.data.dmem (stackBelow m0 400 + 208#64) (acc ++ (parts[idx]'hidx).2) ∧
      WordAt st'.data.dmem (stackBelow m0 400 + 344#64)
        (BitVec.ofNat 64 (acc.length + (parts[idx]'hidx).2.length)) ∧
      SameOutside m0.dmem st'.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack) ∧
      Kept m0.dmem st'.data.dmem)
      ⟨st, Host.addrOf (k + blkOff)⟩ := by
  obtain ⟨_, _, hNonEmpty, _, hstk, _, hnwP, hapP, hParts, _, _, _⟩ := id hpre
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  let pPtr := m0.regs.X0.toBitVec
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp624 : 624 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 624) (by simpa [UInt64.toNat_toBitVec] using hsp624)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 624 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmN' : (stackBelow m0 400).toNat = sb.toNat + 224 := hfrmN
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hnwP' : pPtr.toNat + 16 * parts.length ≤ 2 ^ 64 := hnwP
  have hapP' : pPtr.toNat + 16 * parts.length ≤ sb.toNat ∨ sb.toNat + 624 ≤ pPtr.toNat := hapP
  have hfrmMap : Mapped st.dmem frm 400 := fun i hi => by
    have := hkept _ (hstk.2.2 (224 + i) (by show 224 + i < 624; omega))
    change (st.dmem.get? (sb + BitVec.ofNat 64 (224 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (224 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hPmap : Mapped st.dmem pPtr szP := fun i hi => by
    have hq : i / 16 < parts.length := by omega
    obtain ⟨hw0, hw1, -, -, -⟩ := hParts (i / 16) hq
    by_cases hr8 : i % 16 < 8
    · have := hw0 (i % 16) (by simp [hr8])
      rw [addr_add, show 16 * (i / 16) + i % 16 = i by omega] at this
      exact hkept _ (by rw [this]; rfl)
    · have := hw1 (i % 16 - 8) (by simp; omega)
      rw [addr_add, show 16 * (i / 16) + 8 + (i % 16 - 8) = i by omega] at this
      exact hkept _ (by rw [this]; rfl)
  let env := Env.ofMachine st [(frm, 400), (pPtr, szP)]
  have hwf : env.WF := Env.wf_of
    ⟨⟨hfrmMap, hfrmNw⟩, ⟨hPmap, by dsimp only; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by dsimp only; unfold Apart; omega))
  have hm : Match env (init [(400, true), (szP, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]) st :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, rfl, fun h => absurd h (by decide), trivial⟩
      (hsp.trans (BitVec.add_zero frm).symm)
      ⟨by show st.regs.X20.toBitVec = _; rw [hx20]; exact (BitVec.add_zero pPtr).symm, trivial⟩
      trivial trivial trivial
  obtain ⟨hpW0, hpW1, hpB, hpNw, hpAp⟩ := hParts idx hidx
  have hpLenPos : 0 < (parts[idx]'hidx).2.length := hNonEmpty _ (List.getElem_mem hidx)
  have hpNw' : (parts[idx]'hidx).1.toNat + (parts[idx]'hidx).2.length ≤ 2 ^ 64 := hpNw
  have hpAp' : (parts[idx]'hidx).1.toNat + (parts[idx]'hidx).2.length ≤ sb.toNat ∨
      sb.toNat + 624 ≤ (parts[idx]'hidx).1.toNat := hpAp
  have hw0St : WordAt st.dmem (pPtr + BitVec.ofNat 64 (16 * idx)) (parts[idx]'hidx).1 := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), ← addr_add]
    exact hpW0 j (by simp [hj])
  have hw1St : WordAt st.dmem (pPtr + BitVec.ofNat 64 (16 * idx + 8)) (BitVec.ofNat 64 (parts[idx]'hidx).2.length) := fun j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), ← addr_add]
    exact hpW1 j (by simp [hj])
  refine exec_at (infix_of hInfix hne hp) hExec hwf rfl hm fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = st.dmem := hm1.dmem_eq hwf hS'mem
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by
    have := hm1.sp; rw [hS'sp] at this; exact this.trans (BitVec.add_zero frm)
  have hx0_1 : st1.data.regs.X0.toBitVec = frm + 8#64 := hm1.regs .X0 _ hS'x0
  have hx1_1 : st1.data.regs.X1.toBitVec = (parts[idx]'hidx).1 :=
    (hm1.regs .X1 _ hS'x1).trans (load_of_wordAt (r := 1) hw0St)
  have hx2_1 : st1.data.regs.X2.toBitVec = BitVec.ofNat 64 (parts[idx]'hidx).2.length :=
    (hm1.regs .X2 _ hS'x2).trans (load_of_wordAt (r := 1) hw1St)
  have hx2Nat : st1.data.regs.X2.toNat = (parts[idx]'hidx).2.length := by
    show st1.data.regs.X2.toBitVec.toNat = _
    rw [hx2_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hkeep1 : ∀ r, r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st1.data.regs.getXReg r = st.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X19 _ (hS'keep .X19 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (((hm1.regs .X20 _ hS'x20).trans (BitVec.add_zero _)).trans (by show pPtr = st.regs.X20.toBitVec; rw [hx20]))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X21 _ (hS'keep .X21 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X22 _ (hS'keep .X22 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X23 _ (hS'keep .X23 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X24 _ (hS'keep .X24 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X25 _ (hS'keep .X25 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X26 _ (hS'keep .X26 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X27 _ (hS'keep .X27 (by simp)))
    · exact UInt64.eq_of_toBitVec_eq (hm1.regs .X28 _ (hS'keep .X28 (by simp)))
  -- Call update_short_spec(frm + 8, part.ptr, part.len)
  have hsbU : stackBelow st1.data updateShortStack = sb + 160#64 := by
    apply BitVec.eq_of_toNat_eq
    change (st1.data.regs.SP.toBitVec - 64#64).toNat = (sb + 160#64).toNat
    rw [hsp1, sub_toNat (by omega), add_toNat (by omega)]; omega
  have hupPre : UpdateShortPre acc.length st1.data := by
    refine ⟨by omega, by omega, ⟨by show st1.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp1]; exact hfrmAl,
        by show 64 ≤ st1.data.regs.SP.toBitVec.toNat; rw [hsp1]; omega, fun i hi => by
          dsimp only [updateShortStack] at hi
          show (st1.data.dmem.get? (stackBelow st1.data updateShortStack + BitVec.ofNat 64 i)).isSome = true
          rw [hd1, hsbU, addr_add]; exact hkept _ (hstk.2.2 (160 + i) (by show 160 + i < 624; omega))⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Mapped st1.data.dmem st1.data.regs.X0.toBitVec 344
      rw [hd1, hx0_1]; intro i hi; rw [addr_add]; exact hfrmMap (8 + i) (by omega)
    · show NoWrap st1.data.regs.X0.toBitVec 344
      rw [hx0_1]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · show Apart st1.data.regs.X0.toBitVec 344 (stackBelow st1.data updateShortStack) 64
      rw [hx0_1, hsbU]; unfold Apart; rw [add_toNat (by omega), add_toNat (by omega)]; omega
    · show WordAt st1.data.dmem (st1.data.regs.X0.toBitVec + 336#64) (BitVec.ofNat 64 acc.length)
      rw [hd1, hx0_1, addr_add]; exact hpos
    · show Mapped st1.data.dmem st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hd1, hx1_1, hx2Nat]; intro i hi
      exact hkept _ (by have := hpB i hi; rw [this]; rfl)
    · show NoWrap st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx1_1, hx2Nat]; exact hpNw
    · show Apart st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat (stackBelow st1.data updateShortStack) 64
      rw [hx1_1, hx2Nat, hsbU]; unfold Apart; rw [add_toNat (by omega)]; omega
    · show Apart st1.data.regs.X0.toBitVec 344 st1.data.regs.X1.toBitVec st1.data.regs.X2.toNat
      rw [hx0_1, hx1_1, hx2Nat]; unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc1 (hupdate acc.length) hupPre fun st2 hpc2 hupPost => ?_
  obtain ⟨hcop2, hpos2, hsame2_1, hsav2⟩ := hupPost
  rw [hx0_1, hx1_1, hx2Nat, hd1] at hcop2
  rw [hx0_1, hx2Nat, hsbU, hd1] at hsame2_1
  rw [hx0_1, hx2Nat] at hpos2
  rw [addr_add] at hpos2
  have hpartBytes : EthXmss.Model.Arm.bytesOf st.dmem (parts[idx]'hidx).1 (parts[idx]'hidx).2.length =
      (parts[idx]'hidx).2 := by
    apply List.ext_getElem (by simp [EthXmss.Model.Arm.bytesOf])
    intro i hi1 hi2
    simp only [EthXmss.Model.Arm.bytesOf, List.getElem_map, List.getElem_range]
    rw [hsame _ (by rw [inRange_iff hsbNw, add_toNat (by omega)]; omega), hpB i hi2, Option.getD_some]
  rw [hpartBytes] at hcop2
  have hsame2_sub : ∀ p, ¬InRange (frm + BitVec.ofNat 64 (208 + acc.length)) (parts[idx]'hidx).2.length p →
      ¬InRange (frm + 344#64) 8 p → ¬InRange (sb + 160#64) 64 p →
      st2.data.dmem.get? p = st.dmem.get? p := fun p h1 h2 h3 => by
    apply hsame2_1 p
    rintro (ha | hb | hc)
    · rw [addr_add, show 8 + (200 + acc.length) = 208 + acc.length by omega] at ha; exact h1 ha
    · rw [addr_add] at hb; exact h2 hb
    · exact h3 hc
  refine .done _ ⟨by rw [hpc2, Nat.add_assoc, hNext], by rw [hsav2.2.1, hsp1],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hsav2.1 _ (by decide)).trans (hkeep1 _ (by simp)),
    fun o ho1 ho2 => by
      apply hsame2_sub
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega,
    fun i hi => by
      have hi200 : i < 200 := by simpa only [List.length_replicate] using hi
      rw [addr_add, hsame2_sub _
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        ← addr_add]
      exact hstate i hi,
    bytesAt_append (fun i hi => by
      rw [addr_add, hsame2_sub _
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
        (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega),
        ← addr_add]
      exact hbuf i hi) (by
        rw [addr_add]; rw [addr_add, show 8 + (200 + acc.length) = 208 + acc.length by omega] at hcop2; exact hcop2),
    hpos2,
    fun p hp' => by
      rw [hsame2_sub p
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega))
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega))
        (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame p hp'],
    fun p hp' => hsav2.2.2 p (by rw [hd1]; exact hkept p hp')⟩

/-- Phase 1: `b0` (`memset`), `b1` (part 0), `b2` (part 1), `b3` (branch on count = 2), optional `b4` (part 2). -/
private theorem absorb_phase [Host] {k : Nat}
    (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData}
    (hpre : Shake256Pre parts m0) :
    Eventually (step1 Host.exe) (AfterAbsorb m0 (parts.flatMap Prod.snd) k)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hLen23, hCnt, _, hMsgLt, hstk, _, _, _, _, _, _, _⟩ := id hpre
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp624 : 624 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 624) (by simpa [UInt64.toNat_toBitVec] using hsp624)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 624 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmN' : (stackBelow m0 400).toNat = sb.toNat + 224 := hfrmN
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hfrmMap0 : Mapped m0.dmem frm 400 := fun i hi => by
    have := hstk.2.2 (224 + i) (by show 224 + i < 624; omega)
    change (m0.dmem.get? (sb + BitVec.ofNat 64 (224 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (224 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  -- Step 1: b0 (sub sp, #400; save regs; call memset(frm + 8, 0, 344))
  let env0 := Env.ofMachine m0 [(frm, 400)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hfrmMap0, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 sB0 m0 :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩
      (show m0.regs.SP.toBitVec = frm + BitVec.ofInt 64 400 from (BitVec.sub_add_cancel _ _).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Shake256.b0_in_code (by decide) hp) shk_b0 hwf0 rfl hm0
    fun st0 hm0' hpc0 => ?_
  have hb0 : env0.regions[0]? = some (frm, 400) := rfl
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange sb 624) := fun p hp' =>
    same_region hm0' hwf0 hb0 (by decide) p (fun h => hp' (by
      rw [inRange_iff hfrmNw] at h; rw [inRange_iff hsbNw]; omega))
  have hsp0 : st0.data.regs.SP.toBitVec = frm := (hm0'.sp).trans (BitVec.add_zero frm)
  have hx0_0 : st0.data.regs.X0.toBitVec = frm + 8#64 := hm0'.regs .X0 _ rfl
  have hx1_0 : st0.data.regs.X1.toBitVec = 0#64 := by
    have h := hm0'.regs .X1 _ rfl; sym_simp at h; exact h
  have hx2_0 : st0.data.regs.X2.toBitVec = 344#64 := by
    have h := hm0'.regs .X2 _ rfl; sym_simp at h; exact h
  have hx19_0 : st0.data.regs.X19 = m0.regs.X2 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X19 _ rfl; sym_simp at h; exact h)
  have hx20_0 : st0.data.regs.X20 = m0.regs.X0 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X20 _ rfl; sym_simp at h; exact h)
  have hx21_0 : st0.data.regs.X21 = m0.regs.X1 := UInt64.eq_of_toBitVec_eq (by
    have h := hm0'.regs .X21 _ rfl; sym_simp at h; exact h)
  have hx22_28_0 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st0.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq (r := _) hm0 hm0' rfl rfl
  have hslots0 :
      WordAt st0.data.dmem (frm + 352#64) m0.regs.X29.toBitVec ∧
      WordAt st0.data.dmem (frm + 368#64) m0.regs.X30.toBitVec ∧
      WordAt st0.data.dmem (frm + 376#64) m0.regs.X21.toBitVec ∧
      WordAt st0.data.dmem (frm + 384#64) m0.regs.X20.toBitVec ∧
      WordAt st0.data.dmem (frm + 392#64) m0.regs.X19.toBitVec :=
    ⟨wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl,
     wordAt_of_eq (wordAt_write hm0' hb0 (by decide) rfl) rfl⟩
  -- Call memset(frm + 8, 0, 344)
  have hmsPre : MemsetPre st0.data := by
    have hx2N : st0.data.regs.X2.toNat = 344 := by
      show st0.data.regs.X2.toBitVec.toNat = 344; rw [hx2_0]; rfl
    refine ⟨?_, ?_⟩
    · show Mapped st0.data.dmem st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx2N]; intro i hi; rw [addr_add]; exact hke0 _ (hfrmMap0 (8 + i) (by omega))
    · show NoWrap st0.data.regs.X0.toBitVec st0.data.regs.X2.toNat
      rw [hx0_0, hx2N]; unfold NoWrap; rw [add_toNat (by omega)]; omega
  refine call_then hpc0 hmemset hmsPre fun st1 hpc1 hmsPost => ?_
  obtain ⟨-, hfil1, hsame1_0, hsav1⟩ := hmsPost
  have hx2N0 : st0.data.regs.X2.toNat = 344 := by
    show st0.data.regs.X2.toBitVec.toNat = 344; rw [hx2_0]; rfl
  have hx1U8 : st0.data.regs.X1.toUInt8 = 0 := by
    show UInt8.ofNat st0.data.regs.X1.toBitVec.toNat = 0; rw [hx1_0]; rfl
  rw [hx0_0, hx2N0, hx1U8] at hfil1
  rw [hx0_0, hx2N0] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Shake256.b1Offset) := by
    rw [hpc1, Nat.add_assoc, show Shake256.b0Offset + Shake256.b0.length = Shake256.b1Offset by decide]
  have hsp1 : st1.data.regs.SP.toBitVec = frm := by rw [hsav1.2.1, hsp0]
  have hx19_1 : st1.data.regs.X19 = m0.regs.X2 := (hsav1.1 .X19 (by decide)).trans hx19_0
  have hx20_1 : st1.data.regs.X20 = m0.regs.X0 := (hsav1.1 .X20 (by decide)).trans hx20_0
  have hx21_1 : st1.data.regs.X21 = m0.regs.X1 := (hsav1.1 .X21 (by decide)).trans hx21_0
  have hx22_28_1 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st1.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav1.1 _ (by decide)).trans (hx22_28_0 _ (by simp))
  have hsame1 : SameOutside m0.dmem st1.data.dmem (InRange sb 624) := fun p hp' => by
    rw [hsame1_0 p (fun h => hp' (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h; rw [inRange_iff hsbNw]; omega)),
        hsame0 p hp']
  have hke1 : Kept m0.dmem st1.data.dmem := fun p hp' => hsav1.2.2 p (hke0 p hp')
  have hslotsEq1 : ∀ o, 352 ≤ o → o < 400 →
      st1.data.dmem.get? (frm + BitVec.ofNat 64 o) = st0.data.dmem.get? (frm + BitVec.ofNat 64 o) := fun o ho1 ho2 =>
    hsame1_0 _ (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)]; omega)
  have liftSlots : ∀ {d1 d2 : DataMem},
      (∀ o, 352 ≤ o → o < 400 → d2.get? (frm + BitVec.ofNat 64 o) = d1.get? (frm + BitVec.ofNat 64 o)) →
      (WordAt d1 (frm + 352#64) m0.regs.X29.toBitVec ∧ WordAt d1 (frm + 368#64) m0.regs.X30.toBitVec ∧
       WordAt d1 (frm + 376#64) m0.regs.X21.toBitVec ∧ WordAt d1 (frm + 384#64) m0.regs.X20.toBitVec ∧
       WordAt d1 (frm + 392#64) m0.regs.X19.toBitVec) →
      (WordAt d2 (frm + 352#64) m0.regs.X29.toBitVec ∧ WordAt d2 (frm + 368#64) m0.regs.X30.toBitVec ∧
       WordAt d2 (frm + 376#64) m0.regs.X21.toBitVec ∧ WordAt d2 (frm + 384#64) m0.regs.X20.toBitVec ∧
       WordAt d2 (frm + 392#64) m0.regs.X19.toBitVec) := by
    intro d1 d2 heq ⟨w0, w1, w2, w3, w4⟩
    have lw : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
        WordAt d1 (frm + BitVec.ofNat 64 o) v → WordAt d2 (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [addr_add, heq (o + i) (by omega) (by omega), ← addr_add]; exact w i (by simp [hi])
    exact ⟨lw (by decide) (by decide) w0, lw (by decide) (by decide) w1, lw (by decide) (by decide) w2,
      lw (by decide) (by decide) w3, lw (by decide) (by decide) w4⟩
  have hslots1 := liftSlots hslotsEq1 hslots0
  have hst1_0 : BytesAt st1.data.dmem (frm + 8#64) (List.replicate 200 0) := fun i hi => by
    have hi200 : i < 200 := by simpa only [List.length_replicate] using hi
    have := hfil1 i (by simp only [List.length_replicate]; omega)
    simp only [List.getElem_replicate] at this ⊢
    exact this
  have hpos1 : WordAt st1.data.dmem (frm + 344#64) (BitVec.ofNat 64 ([] : List UInt8).length) := by
    apply wordAt_zero_of_bytesAt; intro i hi
    have hi8 : i < 8 := by simpa only [List.length_replicate] using hi
    rw [addr_add]
    have := hfil1 (336 + i) (by simp only [List.length_replicate]; omega)
    rw [addr_add, show 8 + (336 + i) = 344 + i by omega] at this
    simp only [List.getElem_replicate] at this ⊢
    exact this
  have hbuf1 : BytesAt st1.data.dmem (frm + 208#64) [] := fun _ h => absurd h (by simp)
  -- Length bounds for parts 0, 1 (and 2 if present)
  have h0lt : 0 < parts.length := by omega
  have h1lt : 1 < parts.length := by omega
  have hlen01 : (parts[0]'h0lt).2.length + (parts[1]'h1lt).2.length < 136 := by
    rcases hLen23 with h2 | h3
    · rw [flatMap_len_two Prod.snd h2, List.length_append] at hMsgLt; exact hMsgLt
    · rw [flatMap_len_three Prod.snd h3, List.length_append, List.length_append] at hMsgLt; omega
  -- Step 2: b1 (update part 0)
  have hst1Eq : st1 = ⟨st1.data, Host.addrOf (k + Shake256.b1Offset)⟩ := by cases st1; congr
  rw [hst1Eq]
  refine Eventually.bind (run_update_part (nextOff := Shake256.b2Offset) (szP := 32) hp hupdate hpre Shake256.b1_in_code (by decide) (by omega)
    shk_b1 (by decide) h0lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (acc := []) (by simp; omega) hsp1 hx20_1 hst1_0 hbuf1 hpos1 hsame1 hke1) fun st2 h2 => ?_
  obtain ⟨hpc2, hsp2, hkeep2, hsl2Eq, hst2_0, hbuf2, hpos2, hsame2, hke2⟩ := h2
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hbuf2 hpos2
  have hslots2 := liftSlots hsl2Eq hslots1
  have hx19_2 : st2.data.regs.X19 = m0.regs.X2 := (hkeep2 .X19 (by simp)).trans hx19_1
  have hx20_2 : st2.data.regs.X20 = m0.regs.X0 := (hkeep2 .X20 (by simp)).trans hx20_1
  have hx21_2 : st2.data.regs.X21 = m0.regs.X1 := (hkeep2 .X21 (by simp)).trans hx21_1
  have hx22_28_2 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st2.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep2 _ (by simp)).trans (hx22_28_1 _ (by simp))
  -- Step 3: b2 (update part 1)
  have hst2Eq : st2 = ⟨st2.data, Host.addrOf (k + Shake256.b2Offset)⟩ := by cases st2; congr
  rw [hst2Eq]
  refine Eventually.bind (run_update_part (nextOff := Shake256.b3Offset) (szP := 32) hp hupdate hpre Shake256.b2_in_code (by decide) (by omega)
    shk_b2 (by decide) h1lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
    (acc := (parts[0]'h0lt).2) (by omega) hsp2 hx20_2 hst2_0 hbuf2 hpos2 hsame2 hke2) fun st3 h3 => ?_
  obtain ⟨hpc3, hsp3, hkeep3, hsl3Eq, hst3_0, hbuf3, hpos3, hsame3, hke3⟩ := h3
  have hslots3 := liftSlots hsl3Eq hslots2
  have hx19_3 : st3.data.regs.X19 = m0.regs.X2 := (hkeep3 .X19 (by simp)).trans hx19_2
  have hx20_3 : st3.data.regs.X20 = m0.regs.X0 := (hkeep3 .X20 (by simp)).trans hx20_2
  have hx21_3 : st3.data.regs.X21 = m0.regs.X1 := (hkeep3 .X21 (by simp)).trans hx21_2
  have hx22_28_3 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st3.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep3 _ (by simp)).trans (hx22_28_2 _ (by simp))
  -- Step 4: b3 (cmp x21, #2; b.eq .LShake256_2)
  refine exec_at (infix_of Shake256.b3_in_code (by decide) hp) shk_b3 (Env.wf_nil _) hpc3 (match_nil _)
    fun st4 hm4 hpc4 => ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq (Env.wf_nil _) rfl
  have hsp4 : st4.data.regs.SP.toBitVec = frm := by
    have h : st4.data.regs.SP = st3.data.regs.SP := Match.sp_eq (match_nil _) hm4 rfl; rw [h, hsp3]
  have hx19_4 : st4.data.regs.X19 = m0.regs.X2 := (Match.reg_eq (r := .X19) (match_nil _) hm4 rfl rfl).trans hx19_3
  have hx20_4 : st4.data.regs.X20 = m0.regs.X0 := (Match.reg_eq (r := .X20) (match_nil _) hm4 rfl rfl).trans hx20_3
  have hx22_28_4 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st4.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) (match_nil _) hm4 rfl rfl).trans (hx22_28_3 _ (by simp))
  simp only [PcOk] at hpc4; sym_simp at hpc4
  simp only [Env.ofMachine_regs, Reg64s.getXReg, hx21_3] at hpc4
  rcases hLen23 with hlen2 | hlen3
  · have hx1Eq2 : m0.regs.X1.toBitVec = 2#64 :=
      BitVec.eq_of_toNat_eq (by simp [UInt64.toNat_toBitVec, hCnt, hlen2])
    simp only [hx1Eq2, beq_self_eq_true, ↓reduceIte] at hpc4
    have hfm := flatMap_len_two Prod.snd hlen2
    refine .done _ ⟨hpc4.trans (hp.label Shake256.label_2_at), hsp4, hx19_4, hx22_28_4,
      by rw [hd4]; exact hslots3, by rw [hd4]; exact hst3_0,
      by rw [hd4, hfm]; exact hbuf3,
      by rw [hd4, hfm, List.length_append]; exact hpos3,
      fun p hp' => by rw [hd4]; exact hsame3 p hp',
      fun p hp' => by rw [hd4]; exact hke3 p hp'⟩
  · have hx1Ne2 : (m0.regs.X1.toBitVec == 2#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq; simp [UInt64.toNat_toBitVec, hCnt, hlen3] at this
    simp only [hx1Ne2, Bool.false_eq_true, ↓reduceIte] at hpc4
    have hpc4' : st4.pc = Host.addrOf (k + Shake256.b4Offset) := by
      rw [hpc4, Nat.add_assoc, show Shake256.b3Offset + Shake256.b3.length = Shake256.b4Offset by decide]
    have hst4Eq : st4 = ⟨st4.data, Host.addrOf (k + Shake256.b4Offset)⟩ := by cases st4; congr
    rw [hst4Eq]
    have h2lt : 2 < parts.length := by omega
    have hfm := flatMap_len_three Prod.snd hlen3
    refine Eventually.mono (run_update_part (nextOff := Shake256.b5Offset) (szP := 48) hp hupdate hpre Shake256.b4_in_code (by decide) (by omega)
      shk_b4 (by decide) h2lt rfl rfl rfl rfl rfl rfl (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
      (acc := (parts[0]'h0lt).2 ++ (parts[1]'h1lt).2) (by rw [hfm, List.length_append] at hMsgLt; omega)
      hsp4 hx20_4 (by rw [hd4]; exact hst3_0) (by rw [hd4]; exact hbuf3)
      (by rw [hd4, List.length_append]; exact hpos3)
      (fun p hp' => by rw [hd4]; exact hsame3 p hp')
      (fun p hp' => by rw [hd4]; exact hke3 p hp')) fun st5 h5 => ?_
    obtain ⟨hpc5, hsp5, hkeep5, hsl5Eq, hst5_0, hbuf5, hpos5, hsame5, hke5⟩ := h5
    refine ⟨hpc5, hsp5, (hkeep5 .X19 (by simp)).trans hx19_4,
      fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hkeep5 _ (by simp)).trans (hx22_28_4 _ (by simp)),
      liftSlots hsl5Eq (by rw [hd4]; exact hslots3), hst5_0,
      by rw [hfm]; exact hbuf5, by rw [hfm, List.length_append]; exact hpos5, hsame5, hke5⟩

/-- **AArch64 `shake256` meets its contract (2 or 3 non-empty parts, total length < 136).** -/
theorem shake256_spec [Host] {k : Nat} (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) MemsetPre MemsetPost)
    (hupdate : ∀ pos, Spec (Labels.label Update.entryLabel) (UpdateShortPre pos) (UpdateShortPost pos))
    (hfin : ∀ {msg : List UInt8},
      Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg))
    (parts : List (BitVec 64 × List UInt8)) :
    Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts) := by
  intro m0 hpre
  rw [hp.label Shake256.entry_at, show Shake256.entryOffset = 0 from rfl, Nat.add_zero]
  refine Eventually.bind (absorb_phase hp hmemset hupdate hpre) fun st5 hA => ?_
  obtain ⟨_, _, _, hMsgLt, hstk, ⟨hrcB, hrcNw, hrcAp⟩, _, _, _, hmapOut, hnwOut, hapOut⟩ := id hpre
  let msg := parts.flatMap Prod.snd
  let sb := stackBelow m0 shake256Stack
  let frm := stackBelow m0 400
  let outPtr := m0.regs.X2.toBitVec
  have hspAl : m0.regs.SP.toNat % 16 = 0 := hstk.1
  have hsp624 : 624 ≤ m0.regs.SP.toNat := hstk.2.1
  have hspLt : m0.regs.SP.toNat < 2 ^ 64 := m0.regs.SP.toNat_lt
  have hsbN : sb.toNat = m0.regs.SP.toNat - 624 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 624) (by simpa [UInt64.toNat_toBitVec] using hsp624)
    simpa [sb, stackBelow, shake256Stack, UInt64.toNat_toBitVec] using this
  have hfrmN : frm.toNat = sb.toNat + 224 := by
    have := sub_toNat (a := m0.regs.SP.toBitVec) (n := 400) (by simpa [UInt64.toNat_toBitVec] using (show 400 ≤ m0.regs.SP.toNat by omega))
    have : frm.toNat = m0.regs.SP.toNat - 400 := by simpa [frm, stackBelow, UInt64.toNat_toBitVec] using this
    omega
  have hsbNw : NoWrap sb 624 := by unfold NoWrap; omega
  have hfrmNw : NoWrap frm 400 := by unfold NoWrap; omega
  have hfrmN' : (stackBelow m0 400).toNat = sb.toNat + 224 := hfrmN
  have hfrmAl : frm.toNat % 16 = 0 := by omega
  have hnwOut' : outPtr.toNat + 40 ≤ 2 ^ 64 := hnwOut
  have hapOut' : outPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 624 ≤ outPtr.toNat := hapOut
  have hfrmMap : ∀ d, Kept m0.dmem d → Mapped d frm 400 := fun d hk i hi => by
    have := hk _ (hstk.2.2 (224 + i) (by show 224 + i < 624; omega))
    change (d.get? (sb + BitVec.ofNat 64 (224 + i))).isSome = true at this
    rwa [show sb + BitVec.ofNat 64 (224 + i) = frm + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  -- Step 1: b5 (add x0, sp, #8; mov x1, x19; bl finalize_shake)
  let env5 := Env.ofMachine st5.data [(frm, 400)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨hfrmMap st5.data.dmem hA.kept, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm5 : Match env5 sB5 st5.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hA.sp.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Shake256.b5_in_code (by decide) hp) shk_b5 hwf5 hA.pc hm5
    fun st6 hm6 hpc6 => ?_
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 rfl
  have hsp6 : st6.data.regs.SP.toBitVec = frm := (hm6.sp).trans (BitVec.add_zero frm)
  have hx0_6 : st6.data.regs.X0.toBitVec = frm + 8#64 := hm6.regs .X0 _ rfl
  have hx1_6 : st6.data.regs.X1.toBitVec = outPtr := by
    have h := hm6.regs .X1 _ rfl; sym_simp at h
    show (st6.data.regs.getXReg .X1).toBitVec = _
    rw [h, Env.ofMachine_regs, Reg64s.getXReg, hA.x19]
  have hx22_28_6 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st6.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (r := _) hm5 hm6 rfl rfl).trans (hA.x22_28 _ (by simp))
  -- Call finalize_shake(frm + 8, outPtr)
  have hsbFin : stackBelow st6.data finalizeShakeStack = sb := by
    apply BitVec.eq_of_toNat_eq
    change (st6.data.regs.SP.toBitVec - 224#64).toNat = sb.toNat
    rw [hsp6, sub_toNat (by omega)]; omega
  have hfinPre : FinalizeShakePre msg st6.data := by
    unfold FinalizeShakePre; dsimp only [finalizeShakeStack]
    have hsbFin' : stackBelow st6.data 224 = sb := hsbFin
    have hrcAp' : vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 624 ≤ vrfRcAddr.toNat := hrcAp
    have hrcNw' : vrfRcAddr.toNat + 192 ≤ 2 ^ 64 := hrcNw
    refine ⟨hMsgLt,
      ⟨by show st6.data.regs.SP.toBitVec.toNat % 16 = 0; rw [hsp6]; exact hfrmAl,
       by show 224 ≤ st6.data.regs.SP.toBitVec.toNat; rw [hsp6]; omega, fun i hi => by
         show (st6.data.dmem.get? (stackBelow st6.data 224 + BitVec.ofNat 64 i)).isSome = true
         rw [hd6, hsbFin']; exact hA.kept _ (hstk.2.2 i (by show i < 624; omega))⟩,
      ⟨fun i hi => by
         have hi192 : i < 192 := by rwa [rcBytes_length] at hi
         rw [hd6, hA.same _ (by rw [inRange_iff hsbNw, add_toNat (a := vrfRcAddr) (by omega)]; omega)]
         exact hrcB i hi,
       hrcNw, by rw [hsbFin']; unfold Apart; omega⟩,
      by rw [hd6, hx0_6]; intro i hi; rw [addr_add]; exact hfrmMap st5.data.dmem hA.kept (8 + i) (by omega),
      by rw [hx0_6]; unfold NoWrap; rw [add_toNat (by omega)]; omega,
      by rw [hx0_6, hsbFin']; unfold Apart; rw [add_toNat (by omega)]; omega,
      by rw [hx0_6]; unfold Apart; rw [add_toNat (by omega)]; omega,
      by rw [hd6, hx0_6]; exact hA.state0,
      by rw [hd6, hx0_6, addr_add]; exact hA.buf,
      by rw [hd6, hx0_6, addr_add]; exact hA.pos,
      by rw [hd6, hx1_6]; intro i hi; exact hA.kept _ (hmapOut i hi),
      by rw [hx1_6]; exact hnwOut,
      by rw [hx1_6, hsbFin']; unfold Apart; omega,
      by rw [hx0_6, hx1_6]; unfold Apart; rw [add_toNat (by omega)]; omega⟩
  refine call_then hpc6 hfin hfinPre fun st7 hpc7 hfinPost => ?_
  obtain ⟨hout7, hsame7_6, hsav7⟩ := hfinPost
  rw [hx1_6] at hout7
  rw [hx0_6, hx1_6, hsbFin, hd6] at hsame7_6
  dsimp only [finalizeShakeStack] at hsame7_6
  have hpc7' : st7.pc = Host.addrOf (k + Shake256.b6Offset) := by
    rw [hpc7, Nat.add_assoc, show Shake256.b5Offset + Shake256.b5.length = Shake256.b6Offset by decide]
  have hsp7 : st7.data.regs.SP.toBitVec = frm := by rw [hsav7.2.1, hsp6]
  have hx22_28_7 : ∀ r, r ∈ [XReg.X22, .X23, .X24, .X25, .X26, .X27, .X28] →
      st7.data.regs.getXReg r = m0.regs.getXReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (hsav7.1 _ (by decide)).trans (hx22_28_6 _ (by simp))
  have hsame7 : SameOutside m0.dmem st7.data.dmem (fun a => InRange outPtr 40 a ∨ InRange sb 624 a) := fun p hp' => by
    rw [hsame7_6 p (by
      rintro (h1 | h2 | h3)
      · exact hp' (.inl h1)
      · exact hp' (.inr (by rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega)] at h2; rw [inRange_iff hsbNw]; omega))
      · exact hp' (.inr (by rw [inRange_iff (by omega)] at h3; rw [inRange_iff hsbNw]; omega))),
      hA.same p (fun h => hp' (.inr h))]
  have hke7 : Kept m0.dmem st7.data.dmem := fun p hp' => hsav7.2.2 p (by rw [hd6]; exact hA.kept p hp')
  have liftS7 : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 400 →
      WordAt st5.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st7.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o} {v} h1 h2 w t ht => by
    simp only [List.length_map, List.length_range] at ht
    rw [addr_add, hsame7_6 _ (by
      rintro (ha | hb | hc)
      · rw [inRange_iff hnwOut, add_toNat (a := frm) (by omega)] at ha
        dsimp only [outPtr] at hapOut'; omega
      · rw [inRange_iff (by rw [add_toNat (a := frm) (by omega)]; omega), add_toNat (a := frm) (by omega), add_toNat (a := frm) (by omega)] at hb; omega
      · rw [inRange_iff (by omega), add_toNat (a := frm) (by omega)] at hc; omega), ← addr_add]
    exact w t (by simp [ht])
  have s29 := liftS7 (by decide) (by decide) hA.saved.1
  have s30 := liftS7 (by decide) (by decide) hA.saved.2.1
  have s21 := liftS7 (by decide) (by decide) hA.saved.2.2.1
  have s20 := liftS7 (by decide) (by decide) hA.saved.2.2.2.1
  have s19 := liftS7 (by decide) (by decide) hA.saved.2.2.2.2
  -- Step 2: b6 (restore x20, x19, x29, x30, x21; add sp, sp, #400; ret)
  let env6 := Env.ofMachine st7.data [(frm, 400)]
  have hwf6 : env6.WF := Env.wf_of ⟨⟨hfrmMap st7.data.dmem hke7, hfrmNw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm6' : Match env6 sB6 st7.data :=
    match_ofMachine ⟨rfl, fun _ => hfrmAl, trivial⟩ (hsp7.trans (BitVec.add_zero frm).symm)
      trivial trivial trivial trivial
  refine exec_at (infix_of Shake256.b6_in_code (by decide) hp) shk_b6 hwf6 hpc7' hm6'
    fun st8 hm8 hpc8 => .done _ ⟨?_, ?_, ?_, ?_⟩
  · have hx30 : st8.data.regs.X30 = m0.regs.X30 :=
      UInt64.eq_of_toBitVec_eq ((hm8.regs .X30 _ rfl).trans (load_of_wordAt (r := 0) s30))
    simp only [PcOk] at hpc8; rw [hpc8, retOf, retOf, hx30]
  · have hd8 : st8.data.dmem = st7.data.dmem := hm8.dmem_eq hwf6 rfl
    rw [hd8]; exact hout7
  · have hd8 : st8.data.dmem = st7.data.dmem := hm8.dmem_eq hwf6 rfl
    intro p hp'; rw [hd8]; exact hsame7 p hp'
  · have hd8 : st8.data.dmem = st7.data.dmem := hm8.dmem_eq hwf6 rfl
    refine ⟨?_, ?_, fun p hp' => by rw [hd8]; exact hke7 p hp'⟩
    · intro r hr
      cases r <;> try exact absurd hr (by decide)
      · exact UInt64.eq_of_toBitVec_eq ((hm8.regs .X19 _ rfl).trans (load_of_wordAt (r := 0) s19))
      · exact UInt64.eq_of_toBitVec_eq ((hm8.regs .X20 _ rfl).trans (load_of_wordAt (r := 0) s20))
      · exact UInt64.eq_of_toBitVec_eq ((hm8.regs .X21 _ rfl).trans (load_of_wordAt (r := 0) s21))
      · exact (Match.reg_eq (r := .X22) hm6' hm8 rfl rfl).trans (hx22_28_7 .X22 (by simp))
      · exact (Match.reg_eq (r := .X23) hm6' hm8 rfl rfl).trans (hx22_28_7 .X23 (by simp))
      · exact (Match.reg_eq (r := .X24) hm6' hm8 rfl rfl).trans (hx22_28_7 .X24 (by simp))
      · exact (Match.reg_eq (r := .X25) hm6' hm8 rfl rfl).trans (hx22_28_7 .X25 (by simp))
      · exact (Match.reg_eq (r := .X26) hm6' hm8 rfl rfl).trans (hx22_28_7 .X26 (by simp))
      · exact (Match.reg_eq (r := .X27) hm6' hm8 rfl rfl).trans (hx22_28_7 .X27 (by simp))
      · exact (Match.reg_eq (r := .X28) hm6' hm8 rfl rfl).trans (hx22_28_7 .X28 (by simp))
      · exact UInt64.eq_of_toBitVec_eq ((hm8.regs .X29 _ rfl).trans (load_of_wordAt (r := 0) s29))
    · apply UInt64.eq_of_toBitVec_eq
      refine (hm8.sp).trans ?_
      exact BitVec.sub_add_cancel _ _

end

end EthVRF.Proofs.Arm.Shake256
