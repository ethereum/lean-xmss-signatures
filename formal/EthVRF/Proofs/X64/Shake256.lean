module

public import EthVRF.Proofs.X64.Shake256Blocks
public import EthVRF.Proofs.X64.Update
public import EthVRF.Proofs.X64.FinalizeShake
public import EthVRF.Proofs.Common.ShakeBridge

/-!
# Verified x86-64 `shake256` for leanVRF (short-input slices, total length < 136)

Proves `shake256_spec`: given a non-empty slice of `(ptr, len)` pairs with positive lengths and
total length `< 136`, `shake256(parts_ptr, count, out_ptr)` zeroes a local `Hasher` at `8(%rsp)`,
absorbs each part via `Hasher::update`, calls `Hasher::finalize_shake(&mut hasher, out_ptr)` to
write `LeanVrf.shake40 (parts.flatten)` (40 bytes) to `out_ptr`, modifies no memory outside
`[out_ptr, out_ptr + 40)` and its 704-byte stack frame below entry RSP, and preserves callee-saved
registers.
-/

namespace EthVRF.Proofs.X64.Shake256

open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.Sym EthXmss.Model.X64.KeccakF
open EthVRF.Asm.X64.Vrf EthVRF.Proofs.X64.Mem EthVRF.Proofs.X64.KeccakF
open EthVRF.Proofs.X64.Update EthVRF.Proofs.X64.FinalizeShake EthVRF.Proofs.Common

@[expose] public section

/-- Stack bytes below entry RSP used by `shake256`: 392 frame + 8 callee ret + 304 `finalize_shake`. -/
abbrev shake256Stack : Nat := 704

/-- Each slice entry `(ptr, bytes)` is readable, non-wrapping, non-empty, and disjoint from the
stack frame and output buffer. -/
def PartsOk (m : MachineData) (partsPtr outPtr : BitVec 64)
    (parts : List (BitVec 64 × List UInt8)) : Prop :=
  0 < parts.length ∧
  (parts.map (·.2.length)).sum < 136 ∧
  NoWrap partsPtr (16 * parts.length) ∧
  Apart partsPtr (16 * parts.length) (stackBelow m shake256Stack) (shake256Stack + 8) ∧
  Apart partsPtr (16 * parts.length) outPtr 40 ∧
  (∀ idx (h : idx < parts.length),
    let p := parts[idx]
    0 < p.2.length ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * idx)) p.1 ∧
    WordAt m.dmem (partsPtr + BitVec.ofNat 64 (16 * idx + 8)) (BitVec.ofNat 64 p.2.length) ∧
    BytesAt m.dmem p.1 p.2 ∧
    NoWrap p.1 p.2.length ∧
    Apart p.1 p.2.length (stackBelow m shake256Stack) (shake256Stack + 8) ∧
    Apart p.1 p.2.length outPtr 40)

/-- Precondition for `shake256(partsPtr, count, outPtr)`. -/
def Shake256Pre [Labels] (parts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop :=
  let partsPtr := m.regs.get64 .rdi
  let outPtr := m.regs.get64 .rdx
  m.regs.get64 .rsi = BitVec.ofNat 64 parts.length ∧
  StackOk m shake256Stack ∧
  (BytesAt m.dmem vrfRcAddr rcBytes ∧ NoWrap vrfRcAddr 192 ∧
    Apart vrfRcAddr 192 (stackBelow m shake256Stack) (shake256Stack + 8)) ∧
  GotAt m shake256Stack [] ["memcpy", "memset"] ∧
  Mapped m.dmem outPtr 40 ∧ NoWrap outPtr 40 ∧
  Apart outPtr 40 (stackBelow m shake256Stack) (shake256Stack + 8) ∧
  PartsOk m partsPtr outPtr parts

/-- Postcondition for `shake256(partsPtr, count, outPtr)`. -/
def Shake256Post (parts : List (BitVec 64 × List UInt8)) (m m' : MachineData) : Prop :=
  let outPtr := m.regs.get64 .rdx
  BytesAt m'.dmem outPtr (LeanVrf.shake40 (parts.map (·.2)).flatten) ∧
  SameOutside m.dmem m'.dmem
    (fun a => InRange outPtr 40 a ∨ InRange (stackBelow m shake256Stack) shake256Stack a) ∧
  Saved m m'

end

public section

private theorem list_sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  conv_rhs => rw [← List.take_append_drop i l, List.sum_append]
  omega

private theorem flatten_take_succ {α : Type} (l : List (List α)) {i : Nat} (hi : i < l.length) :
    (l.take (i + 1)).flatten = (l.take i).flatten ++ l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.flatten_append, List.flatten_singleton]

private theorem length_flatten_eq_sum {α : Type} (l : List (List α)) :
    l.flatten.length = (l.map List.length).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatten_cons, ih]

private theorem parts_length_lt {parts : List (BitVec 64 × List UInt8)}
    (hsum : (parts.map (·.2.length)).sum < 136)
    (hpos : ∀ idx (h : idx < parts.length), 0 < parts[idx].2.length) :
    parts.length < 136 := by
  have hle : parts.length ≤ (parts.map (·.2.length)).sum := by
    clear hsum
    induction parts with
    | nil => simp
    | cons p ps ih =>
      have hp : 0 < p.2.length := hpos 0 (by simp)
      have hps : ps.length ≤ (ps.map (·.2.length)).sum :=
        ih (fun idx h => hpos (idx + 1) (by simpa using h))
      simp; omega
  omega

private theorem list_getElem_le_sum : ∀ (l : List Nat) (i : Nat) (hi : i < l.length), l[i] ≤ l.sum
  | [], _, hi => absurd hi (by simp)
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, hi => by
    have := list_getElem_le_sum t i (by simpa using hi)
    simp; omega

variable [Host]

/-- Loop invariant at `.LShake256_1` (`b2`) after absorbing `idx` parts (`idx < parts.length`). -/
private structure LoopInv (m0 : MachineData) (k : Nat)
    (parts : List (BitVec 64 × List UInt8)) (idx : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b2Offset)
  lt : idx < parts.length
  rsp : st.data.regs.get64 .rsp = stackBelow m0 392
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx
  r12 : st.data.regs.get64 .r12 = m0.regs.get64 .rdi + BitVec.ofNat 64 (16 * idx)
  r14 : st.data.regs.get64 .r14 = m0.regs.get64 .rdi + BitVec.ofNat 64 (16 * parts.length)
  r15 : st.data.regs.get64 .r15 = stackBelow m0 392 + 8#64
  stateZero : BytesAt st.data.dmem (stackBelow m0 392 + 8#64) (List.replicate 200 0)
  bufBytes : BytesAt st.data.dmem (stackBelow m0 392 + 208#64) ((parts.take idx).map (·.2)).flatten
  posWord : WordAt st.data.dmem (stackBelow m0 392 + 344#64)
    (BitVec.ofNat 64 ((parts.take idx).map (·.2)).flatten.length)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 392 + 352#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 360#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 368#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 376#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 384#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

/-- Post-loop state at `b4` after absorbing all `parts.length` parts. -/
private structure AfterLoop (m0 : MachineData) (k : Nat)
    (parts : List (BitVec 64 × List UInt8)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b4Offset)
  rsp : st.data.regs.get64 .rsp = stackBelow m0 392
  rbx : st.data.regs.get64 .rbx = m0.regs.get64 .rdx
  stateZero : BytesAt st.data.dmem (stackBelow m0 392 + 8#64) (List.replicate 200 0)
  bufBytes : BytesAt st.data.dmem (stackBelow m0 392 + 208#64) (parts.map (·.2)).flatten
  posWord : WordAt st.data.dmem (stackBelow m0 392 + 344#64)
    (BitVec.ofNat 64 (parts.map (·.2)).flatten.length)
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 392 + 352#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 360#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 368#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 376#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 384#64) (m0.regs.get64 .r15)
  same : SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 shake256Stack) shake256Stack)
  kept : Kept m0.dmem st.data.dmem
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp

variable {k : Nat}

private theorem loop_step (hp : Placed Shake256.code k)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0)
    {idx : Nat} {st : MachineState} (hI : LoopInv m0 k parts idx st) :
    Eventually (step1 Host.exe) (fun st' => AfterLoop m0 k parts st' ∨ LoopInv m0 k parts (idx + 1) st') st := by
  obtain ⟨-, hstk, -, hgot, -, -, -, hparts⟩ := id hpre
  obtain ⟨-, hsumLt, hnwP, hapP, -, hpartAt⟩ := hparts
  have hsp704 : 704 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let partsPtr := m0.regs.get64 .rdi
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 400
  let frm := stackBelow m0 392
  have hspSb : (rspOf m0).toNat = sb.toNat + 704 := by
    have := sub_toNat hsp704; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 304 := by
    have := sub_toNat (a := rspOf m0) (n := 400) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 312 := by
    have := sub_toNat (a := rspOf m0) (n := 392) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 712 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 408 := by unfold NoWrap; omega
  have hsbNw704 : NoWrap sb 704 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hnwP' : partsPtr.toNat + 16 * parts.length ≤ 2 ^ 64 := hnwP
  have hapP' : partsPtr.toNat + 16 * parts.length ≤ sb.toNat ∨ sb.toNat + 712 ≤ partsPtr.toNat := hapP
  have hb0Map : Mapped st.data.dmem b0 408 := fun i hi => by
    have := hstk.2.2 (304 + i) (by show 304 + i < 704 + 8; omega)
    rw [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (304 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (304 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
    exact hI.kept _ this
  -- Current part slice entry
  have hidxLt := hI.lt
  obtain ⟨hpPos, hpPtrW, hpLenW, hpBytes, hpNw, hpApartS, _⟩ := hpartAt idx hidxLt
  let curP := parts[idx]
  have hplenLt : curP.2.length < 136 := by
    have hle := list_getElem_le_sum (parts.map (·.2.length)) idx (by simp [hidxLt])
    simp only [List.getElem_map] at hle
    exact Nat.lt_of_le_of_lt hle hsumLt
  have hentryNw : NoWrap (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := by
    unfold NoWrap; rw [add_toNat (by omega)]; omega
  have hentryApart : Apart b0 408 (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := by
    unfold Apart; rw [add_toNat (by omega)]; omega
  have hentryUnch : ∀ i < 16,
      st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 i) =
      m0.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 i) := fun i hi => by
    apply hI.same
    rw [inRange_iff hsbNw704, addr_add, add_toNat (by omega)]
    omega
  have hentryMap : Mapped st.data.dmem (partsPtr + BitVec.ofNat 64 (16 * idx)) 16 := fun i hi => by
    rw [hentryUnch i hi]
    by_cases h8 : i < 8
    · have := hpPtrW i (by simp [h8]); rw [this]; rfl
    · have := hpLenW (i - 8) (by simp; omega)
      rw [addr_add, show 16 * idx + 8 + (i - 8) = 16 * idx + i by omega, ← addr_add] at this
      rw [this]; rfl
  -- Step A: b2 (load (ptr, len), call update)
  let retAddr2 := Host.addrOf (k + Shake256.b2Offset + Shake256.b2.length)
  let env2 := Env.ofMachine st.data [(b0, 408), (partsPtr + BitVec.ofNat 64 (16 * idx), 16)]
    (fun _ => 0) retAddr2.toBitVec
  have hwf2 : env2.WF := Env.wf_of ⟨⟨hb0Map, hb0Nw⟩, ⟨hentryMap, hentryNw⟩, trivial⟩
    (List.pairwise_pair.mpr hentryApart)
  have hm2 : Match env2 startB2 st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hI.rsp.trans hb0Add8.symm, hI.r12.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have hptrLoad : env2.load 1 0 8 = curP.1 := by
    apply load_of_wordAt (r := 1)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) = _
    rw [BitVec.add_zero, hentryUnch i (by omega)]
    exact hpPtrW i (by simp [hi])
  have hlenLoad : env2.load 1 8 8 = BitVec.ofNat 64 curP.2.length := by
    apply load_of_wordAt (r := 1)
    intro i hi; simp only [List.length_map, List.length_range] at hi
    show st.data.dmem.get? (partsPtr + BitVec.ofNat 64 (16 * idx) + 8#64 + BitVec.ofNat 64 i) = _
    rw [addr_add, hentryUnch (8 + i) (by omega), addr_add, ← Nat.add_assoc, ← addr_add]
    exact hpLenW i (by simp [hi])
  refine exec_at (infix_of Shake256.b2_in_code (by simp [Shake256.b2]) hp) shk_b2 hwf2 (fun _ _ => rfl)
    hI.pc hm2 fun st2 hm2' hpc2 => ?_
  have hb2_0 : env2.regions[0]? = some (b0, 408) := rfl
  have hsame2_1 : SameOutside st.data.dmem st2.data.dmem (InRange b0 8) :=
    same_region hm2' hwf2 hb2_0 (by decide) (by decide)
  have hsame2 : SameOutside m0.dmem st2.data.dmem (InRange sb 704) := fun p hp' => by
    rw [hsame2_1 p (fun h8 => hp' (by
      have h8' := (inRange_iff (by unfold NoWrap at hb0Nw; omega)).mp h8
      rw [inRange_iff hsbNw704]; omega)),
      hI.same p hp']
  have hke2 : Kept m0.dmem st2.data.dmem := fun p hp' => hm2'.kept hwf2 p (hI.kept p hp')
  have hrsp2 : rspOf st2.data = b0 := (hm2'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi2 : st2.data.regs.get64 .rdi = frm + 8#64 := (hm2'.regs .rdi _ rfl).trans hI.r15
  have hrsi2 : st2.data.regs.get64 .rsi = curP.1 := (hm2'.regs .rsi _ rfl).trans hptrLoad
  have hrdx2 : st2.data.regs.get64 .rdx = BitVec.ofNat 64 curP.2.length := (hm2'.regs .rdx _ rfl).trans hlenLoad
  have hrdx2N : (st2.data.regs.get64 .rdx).toNat = curP.2.length := by
    rw [hrdx2]; show (BitVec.ofNat 64 curP.2.length).toNat = curP.2.length
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrbx2 := (keep hm2 hm2' .rbx rfl rfl).trans hI.rbx
  have hr14_2 := (keep hm2 hm2' .r14 rfl rfl).trans hI.r14
  have hr15_2 := (keep hm2 hm2' .r15 rfl rfl).trans hI.r15
  have hrbp2 := (keep hm2 hm2' .rbp rfl rfl).trans hI.rbp
  have hr13_2 : st2.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) := by
    have h' := hm2'.regs .r13 _ rfl
    change st2.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * idx) + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, addr_add]
    congr 2
  -- Call update_short_spec
  let prevFlat := ((parts.take idx).map (·.2)).flatten
  let pos := prevFlat.length
  have hposSum : pos = ((parts.map (·.2.length)).take idx).sum := by
    simp only [pos, prevFlat, length_flatten_eq_sum, List.map_map, List.map_take]; rfl
  have hsumNext : pos + curP.2.length < 136 := by
    have h1 : ((parts.map (·.2.length)).take (idx + 1)).sum = pos + curP.2.length := by
      rw [List.take_succ_eq_append_getElem (by simp [hidxLt]), List.sum_append, List.sum_singleton, hposSum]
      simp [curP]
    have h2 := list_sum_take_le (parts.map (·.2.length)) (idx + 1)
    omega
  have hsb2N : (stackBelow st2.data 72).toNat = sb.toNat + 232 := by
    unfold stackBelow; rw [hrsp2, sub_toNat (by omega)]; omega
  have hsb2Eq : stackBelow st2.data 72 = sb + 232#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hsb2N, add_toNat (by omega)]
  have hpApartS' : curP.1.toNat + curP.2.length ≤ sb.toNat ∨ sb.toNat + 712 ≤ curP.1.toNat := hpApartS
  have hupdPre : UpdateShortPre pos st2.data := by
    unfold UpdateShortPre
    dsimp only [updateShortStack]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrdx2N]; exact hpPos
    · rw [hrdx2N]; exact hsumNext
    · refine ⟨by rw [hrsp2]; omega, by rw [hrsp2]; omega, fun i hi => ?_⟩
      show (st2.data.dmem.get? (stackBelow st2.data 72 + BitVec.ofNat 64 i)).isSome = true
      rw [hsb2Eq, addr_add]
      exact hke2 _ (hstk.2.2 (232 + i) (by show 232 + i < 704 + 8; omega))
    · have hgotMc := GotAt.symbols hgot (show ["memcpy"].Sublist ["memcpy", "memset"] by decide)
      refine GotAt.transport hgotMc (fun l hl i hi => ?_) (fun l hl => ?_) (fun l hl a ha => ?_)
      · apply hsame2
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgotMc.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        rw [inRange_iff hsbNw704, add_toNat (by omega)]
        omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        unfold Apart
        rw [show rspOf st2.data - BitVec.ofNat 64 72 = stackBelow st2.data 72 from rfl, hsb2N]
        omega
      · simp only [List.mem_singleton] at ha
        subst ha
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMc.1 l hl).2.2.1
        unfold Apart
        rw [hrdi2, add_toNat (by omega)]; omega
    · rw [hrdi2]; intro i hi
      rw [show frm + 8#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (16 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hm2'.kept hwf2 _ (hb0Map (16 + i) (by omega))
    · rw [hrdi2]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdi2]; unfold Apart; rw [add_toNat (by omega), hsb2N]; right; omega
    · rw [hrdi2, addr_add]
      intro i hi; simp only [List.length_map, List.length_range] at hi
      rw [hsame2_1 _ (fun h8 => by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), addr_add, add_toNat (by omega)] at h8
        omega)]
      exact hI.posWord i (by simp [hi])
    · rw [hrsi2, hrdx2N]
      intro i hi; exact hke2 _ (by have := hpBytes i hi; rw [this]; rfl)
    · rw [hrsi2, hrdx2N]; exact hpNw
    · rw [hrsi2, hrdx2N]
      unfold Apart; rw [hsb2N]; omega
    · rw [hrdi2, hrsi2, hrdx2N]
      unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc2 (fun {m} hm => hupd hm) hupdPre fun st3 hpc3 hrsp3 hupdPost => ?_
  obtain ⟨hbufNew, hposNew, hsame3_2, hsav3⟩ := hupdPost
  dsimp only [updateShortStack] at hsame3_2
  rw [hrdi2, hrsi2, hrdx2N] at hbufNew
  rw [hrdi2, hrdx2N] at hposNew hsame3_2
  have hpc3' : st3.pc = Host.addrOf (k + Shake256.b3Offset) := by
    rw [hpc3, Nat.add_assoc, Shake256.b2_next]
  have hrsp3' : st3.data.regs.get64 .rsp = frm := by
    rw [show st3.data.regs.get64 .rsp = rspOf st3.data from rfl, hrsp3, hrsp2, hb0Add8]
  have hrbx3 : st3.data.regs.get64 .rbx = outPtr := (hsav3.1 .rbx (by decide)).trans hrbx2
  have hr13_3 : st3.data.regs.get64 .r13 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) :=
    (hsav3.1 .r13 (by decide)).trans hr13_2
  have hr14_3 : st3.data.regs.get64 .r14 = partsPtr + BitVec.ofNat 64 (16 * parts.length) :=
    (hsav3.1 .r14 (by decide)).trans hr14_2
  have hr15_3 : st3.data.regs.get64 .r15 = frm + 8#64 := (hsav3.1 .r15 (by decide)).trans hr15_2
  have hrbp3 : st3.data.regs.get64 .rbp = m0.regs.get64 .rbp := (hsav3.1 .rbp (by decide)).trans hrbp2
  have hke3 : Kept m0.dmem st3.data.dmem := fun p hp' => hsav3.2 p (hke2 p hp')
  have hupdInSb : ∀ p,
      (InRange (frm + 8#64 + BitVec.ofNat 64 (200 + pos)) curP.2.length p ∨
       InRange (frm + 8#64 + 336#64) 8 p ∨
       InRange (stackBelow st2.data 72) 72 p) →
      InRange sb 704 p := fun p hp' => by
    rw [inRange_iff hsbNw704]
    rcases hp' with h1 | h2 | h3
    · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h1; omega
    · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
          add_toNat (by omega)] at h2; omega
    · rw [inRange_iff (by rw [hsb2N]; omega), hsb2N] at h3; omega
  have hsame3 : SameOutside m0.dmem st3.data.dmem (InRange sb 704) := fun p hp' => by
    rw [hsame3_2 p (fun h' => hp' (hupdInSb p h')), hsame2 p hp']
  have hfrmUnch : ∀ off, (off < 208 + pos ∨ (352 ≤ off ∧ off < 392)) → 8 ≤ off →
      st3.data.dmem.get? (frm + BitVec.ofNat 64 off) = st.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off hoff1 hoff2 => by
    rw [hsame3_2 _ (by
      rintro (h1 | h2 | h3)
      · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)] at h1; omega
      · rw [addr_add, inRange_iff (by rw [add_toNat (by omega)]; omega),
            add_toNat (by omega), add_toNat (by omega)] at h2; omega
      · rw [inRange_iff (by rw [hsb2N]; omega), add_toNat (by omega), hsb2N] at h3; omega),
      hsame2_1 _ (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have hstate3 : BytesAt st3.data.dmem (frm + 8#64) (List.replicate 200 0) := fun i hi => by
    rw [List.length_replicate] at hi
    rw [addr_add, hfrmUnch (8 + i) (.inl (by omega)) (by omega), ← addr_add]
    exact hI.stateZero i (by rw [List.length_replicate]; exact hi)
  have hpNw' : curP.1.toNat + curP.2.length ≤ 2 ^ 64 := hpNw
  have hcurUnch : EthXmss.Model.X64.bytesOf st2.data.dmem curP.1 curP.2.length = curP.2 := by
    apply List.ext_getElem (by simp [EthXmss.Model.X64.bytesOf])
    intro i hi1 hi2
    simp only [EthXmss.Model.X64.bytesOf, List.getElem_map, List.getElem_range]
    rw [hsame2 _ (fun hr => by
      rw [inRange_iff hsbNw704, add_toNat (by omega)] at hr
      omega), hpBytes i hi2, Option.getD_some]
  rw [hcurUnch, addr_add] at hbufNew
  have hbuf3 : BytesAt st3.data.dmem (frm + 208#64) ((parts.take (idx + 1)).map (·.2)).flatten := by
    rw [List.map_take, flatten_take_succ _ (by simp [hidxLt])]
    have hpos' : ((parts.map (·.2)).take idx).flatten.length = pos := by rw [← List.map_take]
    have hbufI : BytesAt st.data.dmem (frm + 208#64) ((parts.map (·.2)).take idx).flatten := by
      rw [← List.map_take]; exact hI.bufBytes
    intro i hi
    have hi' : i < pos + curP.2.length := by simpa [List.length_append, hpos', curP] using hi
    by_cases hlt : i < pos
    · rw [addr_add, hfrmUnch (208 + i) (.inl (by omega)) (by omega), ← addr_add,
          List.getElem_append_left (by rw [hpos']; exact hlt)]
      exact hbufI i (by rw [hpos']; exact hlt)
    · rw [List.getElem_append_right (by rw [hpos']; omega)]
      have hsub : i - pos < curP.2.length := by omega
      have := hbufNew (i - pos) hsub
      rw [addr_add, show 8 + (200 + pos) + (i - pos) = 208 + i by omega, ← addr_add] at this
      simpa [curP, hpos'] using this
  have hpos3 : WordAt st3.data.dmem (frm + 344#64)
      (BitVec.ofNat 64 ((parts.take (idx + 1)).map (·.2)).flatten.length) := by
    rw [List.map_take, flatten_take_succ _ (by simp [hidxLt]), List.length_append]
    simpa [addr_add, pos, prevFlat, curP] using hposNew
  have hliftSlot : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 392 →
      WordAt st.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st3.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hfrmUnch (_ + i) (.inr ⟨by omega, by omega⟩) (by omega), ← addr_add]
    exact hw i (by simp [hi])
  have hslots3 :
      WordAt st3.data.dmem (frm + 352#64) (m0.regs.get64 .rbx) ∧
      WordAt st3.data.dmem (frm + 360#64) (m0.regs.get64 .r12) ∧
      WordAt st3.data.dmem (frm + 368#64) (m0.regs.get64 .r13) ∧
      WordAt st3.data.dmem (frm + 376#64) (m0.regs.get64 .r14) ∧
      WordAt st3.data.dmem (frm + 384#64) (m0.regs.get64 .r15) :=
    ⟨hliftSlot (by decide) (by decide) hI.savedSlots.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.1,
     hliftSlot (by decide) (by decide) hI.savedSlots.2.2.2.2⟩
  -- Step B: b3 (r12 = r13, cmp r14 r13, jne .LShake256_1)
  refine exec_at (infix_of Shake256.b3_in_code (by simp [Shake256.b3]) hp) shk_b3 (Env.wf_nil _)
    nofun hpc3' (match_nil _) fun st4 hm4' hpc4 => ?_
  have hd4 : st4.data.dmem = st3.data.dmem := hm4'.dmem_eq (Env.wf_nil _) (by decide)
  have hrsp4 := (keep (match_nil _) hm4' .rsp rfl rfl).trans hrsp3'
  have hrbx4 := (keep (match_nil _) hm4' .rbx rfl rfl).trans hrbx3
  have hr14_4 := (keep (match_nil _) hm4' .r14 rfl rfl).trans hr14_3
  have hr15_4 := (keep (match_nil _) hm4' .r15 rfl rfl).trans hr15_3
  have hrbp4 := (keep (match_nil _) hm4' .rbp rfl rfl).trans hrbp3
  have hr12_4 : st4.data.regs.get64 .r12 = partsPtr + BitVec.ofNat 64 (16 * (idx + 1)) :=
    (hm4'.regs .r12 _ rfl).trans hr13_3
  have hcmp : (SBool.not (.cmp .eq .W64 (.reg .r13) (.reg .r14))).eval (Env.ofMachine st3.data []) =
      !decide (idx + 1 = parts.length) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, hr13_3, hr14_3]
    congr 1
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro heq
      have hsub : BitVec.ofNat 64 (16 * (idx + 1)) = BitVec.ofNat 64 (16 * parts.length) := by
        have := congrArg (· - partsPtr) heq
        simpa [BitVec.add_comm partsPtr] using this
      have hcntLt' : parts.length < 136 := parts_length_lt hsumLt (fun i hi => (hpartAt i hi).1)
      have := congrArg BitVec.toNat hsub
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · intro heq; rw [heq]
  simp only [PcOk] at hpc4
  split at hpc4
  · rename_i hc
    rw [hcmp] at hc
    have hlt' : idx + 1 < parts.length := by simp at hc; omega
    exact .done _ (.inr ⟨hpc4.trans (hp.label Shake256.label_1_at), hlt', hrsp4, hrbx4, hr12_4, hr14_4,
      hr15_4, by rw [hd4]; exact hstate3, by rw [hd4]; exact hbuf3, by rw [hd4]; exact hpos3,
      by rw [hd4]; exact hslots3, fun p hp' => by rw [hd4]; exact hsame3 p hp',
      by rw [hd4]; exact hke3, hrbp4⟩)
  · rename_i hc
    rw [hcmp] at hc
    have heq : idx + 1 = parts.length := by simp at hc; omega
    have hpc4' : st4.pc = Host.addrOf (k + Shake256.b4Offset) := by
      rw [hpc4, Nat.add_assoc, Shake256.b3_next]
    rw [heq, List.take_length] at hbuf3 hpos3
    exact .done _ (.inl ⟨hpc4', hrsp4, hrbx4, by rw [hd4]; exact hstate3, by rw [hd4]; exact hbuf3,
      by rw [hd4]; exact hpos3, by rw [hd4]; exact hslots3, fun p hp' => by rw [hd4]; exact hsame3 p hp',
      by rw [hd4]; exact hke3, hrbp4⟩)

/-- Prologue (`b0`, `b1`) and parts absorption loop (`b2`, `b3`), reaching `AfterLoop` at `b4`. -/
private theorem prologue_and_loop (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) VrfMemsetPre VrfMemsetPost)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} (hpre : Shake256Pre parts m0) :
    Eventually (step1 Host.exe) (AfterLoop m0 k parts)
      ⟨m0, Labels.label Shake256.entryLabel⟩ := by
  obtain ⟨hcnt, hstk, -, hgot, -, -, -, hparts⟩ := id hpre
  obtain ⟨hpartsPos, hsumLt, -, -, -, hpartAt⟩ := id hparts
  have hcntLt : parts.length < 136 := parts_length_lt hsumLt (fun i hi => (hpartAt i hi).1)
  have hsp704 : 704 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  have hspLt : (rspOf m0).toNat < 2 ^ 64 := (rspOf m0).isLt
  let partsPtr := m0.regs.get64 .rdi
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 400
  let frm := stackBelow m0 392
  have hspSb : (rspOf m0).toNat = sb.toNat + 704 := by
    have := sub_toNat hsp704; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 304 := by
    have := sub_toNat (a := rspOf m0) (n := 400) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 312 := by
    have := sub_toNat (a := rspOf m0) (n := 392) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 712 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 408 := by unfold NoWrap; omega
  have hsbNw704 : NoWrap sb 704 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 408 := fun i hi => by
    have := hstk.2.2 (304 + i) (by show 304 + i < 704 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (304 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (304 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  have hgotApartB0 : ∀ l ∈ (["memcpy", "memset"] : List Label), Apart b0 408 (gotAddr l) 8 := fun l hl => by
    have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgot.1 l hl).2.2.1
    unfold Apart; omega
  rw [hp.label Shake256.entry_at]
  -- Stage 1: b0 (prologue + memset(frm + 8, 0, 344))
  let retAddr0 := Host.addrOf (k + Shake256.entryOffset + Shake256.b0.length)
  let env0 := Env.ofMachine m0 [(b0, 408), (gotAddr "memset", 8)] (fun _ => 0) retAddr0.toBitVec
  have hwf0 : env0.WF := Env.wf_of ⟨⟨hb0Map0, hb0Nw⟩,
    ⟨GotAt.mapped hgot (by simp), (hgot.1 "memset" (by simp)).2.1⟩, trivial⟩
    (List.pairwise_pair.mpr (hgotApartB0 "memset" (by simp)))
  have hm0 : Match env0 startB0 m0 := by
    have hm := match_ofMachine (m := m0) (regions := [(b0, 408), (gotAddr "memset", 8)])
      (vars := fun _ => 0) (ret := retAddr0.toBitVec) (sregions := [408, 8])
      (known := [(.rsp, .ptr 0 400)]) (labels := []) (bounds := [])
      (aliases := [(.gotSlot "memset", 1, 0)])
      ⟨rfl, rfl, trivial⟩
      ⟨show rspOf m0 = b0 + BitVec.ofInt 64 400 by
          rw [show BitVec.ofInt 64 400 = BitVec.ofNat 64 400 from rfl]; exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
    intro i hi
    simpa [Env.base, Sym.eval] using GotAt.byte hgot (l := "memset") (by simp) hi
  refine exec_then (infix_of Shake256.b0_in_code (by simp [Shake256.b0]) hp) shk_b0 hwf0
    (fun _ _ => rfl) hm0 fun st0 hm0' hpc0 => ?_
  have hb0_0 : env0.regions[0]? = some (b0, 408) := rfl
  have hsame0 : SameOutside m0.dmem st0.data.dmem (InRange b0 400) :=
    same_region hm0' hwf0 hb0_0 (by decide) (by decide)
  have hke0 : Kept m0.dmem st0.data.dmem := hm0'.kept hwf0
  have hrsp0 : rspOf st0.data = b0 := (hm0'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi0 : st0.data.regs.get64 .rdi = frm + 8#64 := by
    have h' := hm0'.regs .rdi _ rfl
    change st0.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← hb0Add8, addr_add]
  have hrsi0 : st0.data.regs.get64 .rsi = 0#64 := hm0'.regs .rsi _ rfl
  have hrdx0 : st0.data.regs.get64 .rdx = 344#64 := hm0'.regs .rdx _ rfl
  have hrbx0 : st0.data.regs.get64 .rbx = outPtr := hm0'.regs .rbx _ rfl
  have hr12_0 : st0.data.regs.get64 .r12 = partsPtr := hm0'.regs .r12 _ rfl
  have hr15_0 : st0.data.regs.get64 .r15 = frm + 8#64 := by
    have h' := hm0'.regs .r15 _ rfl
    change st0.data.regs.get64 .r15 = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← hb0Add8, addr_add]
  have hr14_0 : st0.data.regs.get64 .r14 = partsPtr + BitVec.ofNat 64 (16 * parts.length) := by
    have h' := hm0'.regs .r14 _ rfl
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, env0, hcnt,
      EthXmss.Model.X64.KeccakF.shiftCount_lit (by decide : 4 < 64)] at h'
    rw [h']
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : parts.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : parts.length * 2 ^ 4 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * parts.length < 2 ^ 64)]
    omega
  have hrbp0 : st0.data.regs.get64 .rbp = m0.regs.get64 .rbp := hm0'.regs .rbp _ rfl
  have hslots0 :
      WordAt st0.data.dmem (frm + 352#64) (m0.regs.get64 .rbx) ∧
      WordAt st0.data.dmem (frm + 360#64) (m0.regs.get64 .r12) ∧
      WordAt st0.data.dmem (frm + 368#64) (m0.regs.get64 .r13) ∧
      WordAt st0.data.dmem (frm + 376#64) (m0.regs.get64 .r14) ∧
      WordAt st0.data.dmem (frm + 384#64) (m0.regs.get64 .r15) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← hb0Add8, addr_add]
      exact wordAt_of_eq (wordAt_write hm0' hb0_0 (by decide) rfl) rfl
  -- Call memset(frm + 8, 0, 344)
  have hsb0_8N : (stackBelow st0.data 8).toNat = sb.toNat + 296 := by
    unfold stackBelow; rw [hrsp0, sub_toNat (by omega)]; omega
  have hsb0_8Eq : stackBelow st0.data 8 = sb + 296#64 := by
    apply BitVec.eq_of_toNat_eq; rw [hsb0_8N, add_toNat (by omega)]
  have hms0Pre : VrfMemsetPre st0.data := by
    refine ⟨⟨by rw [hrsp0, hb0N]; omega, by rw [hrsp0, hb0N]; omega, fun i hi => by
        show (st0.data.dmem.get? (stackBelow st0.data 8 + BitVec.ofNat 64 i)).isSome = true
        rw [hsb0_8Eq, addr_add]; exact hke0 _ (hstk.2.2 (296 + i) (by show 296 + i < 704 + 8; omega))⟩,
      ?_, ?_, ?_⟩
    · show Mapped st0.data.dmem (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0, ← hb0Add8]; intro i hi; rw [addr_add, addr_add]; exact hke0 _ (hb0Map0 _ (by simp at hi; omega))
    · show NoWrap (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat
      rw [hrdi0, hrdx0]; unfold NoWrap; rw [add_toNat (by rw [hfrmN]; omega), hfrmN]; simp; omega
    · show Apart (st0.data.regs.get64 .rdi) (st0.data.regs.get64 .rdx).toNat (stackBelow st0.data 8) 16
      rw [hrdi0, hrdx0]; unfold Apart; rw [add_toNat (by omega), hsb0_8N]; simp; omega
  refine call_then hpc0 hmemset hms0Pre fun st1 hpc1 hrsp1 hms0Post => ?_
  obtain ⟨-, hzero1, hsame1_0, hsav1⟩ := hms0Post
  dsimp only [EthXmss.Model.X64.reg] at hzero1 hsame1_0
  rw [hrdi0, hrsi0, hrdx0] at hzero1
  rw [hrdi0, hrdx0] at hsame1_0
  have hpc1' : st1.pc = Host.addrOf (k + Shake256.b1Offset) := by
    rw [hpc1, Nat.add_assoc]; exact congrArg Host.addrOf (by simp [Shake256.entryOffset, Shake256.b0, Shake256.b1Offset])
  -- Execute b1 (nopalign 16)
  refine exec_at (infix_of Shake256.b1_in_code (by simp [Shake256.b1]) hp) shk_b1 (Env.wf_nil _)
    nofun hpc1' (match_nil _) fun st1b hm1b hpc1b => ?_
  have hd1b : st1b.data.dmem = st1.data.dmem := hm1b.dmem_eq (Env.wf_nil _) (by decide)
  have hpc2Init : st1b.pc = Host.addrOf (k + Shake256.b2Offset) := by
    simp only [PcOk] at hpc1b; rw [hpc1b, Nat.add_assoc, Shake256.b1_next]
  have hrsp1b : st1b.data.regs.get64 .rsp = frm := by
    rw [keep (match_nil _) hm1b .rsp rfl rfl, show st1.data.regs.get64 .rsp = rspOf st1.data from rfl,
        hrsp1, hrsp0, hb0Add8]
  have hrbx1b := (keep (match_nil _) hm1b .rbx rfl rfl).trans ((hsav1.1 .rbx (by decide)).trans hrbx0)
  have hr12_1b : st1b.data.regs.get64 .r12 = partsPtr + BitVec.ofNat 64 (16 * 0) := by
    rw [keep (match_nil _) hm1b .r12 rfl rfl, hsav1.1 .r12 (by decide), hr12_0]; simp
  have hr14_1b := (keep (match_nil _) hm1b .r14 rfl rfl).trans ((hsav1.1 .r14 (by decide)).trans hr14_0)
  have hr15_1b := (keep (match_nil _) hm1b .r15 rfl rfl).trans ((hsav1.1 .r15 (by decide)).trans hr15_0)
  have hrbp1b := (keep (match_nil _) hm1b .rbp rfl rfl).trans ((hsav1.1 .rbp (by decide)).trans hrbp0)
  have hsame1b : SameOutside m0.dmem st1b.data.dmem (InRange sb 704) := fun p hp' => by
    rw [hd1b, hsame1_0 p (by
      rintro (h1 | h2)
      · rw [show (344#64).toNat = 344 from rfl] at h1
        rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h1
        exact hp' ((inRange_iff hsbNw704).mpr (by omega))
      · rw [inRange_iff (by rw [hsb0_8N]; omega), hsb0_8N] at h2
        exact hp' ((inRange_iff hsbNw704).mpr (by omega))),
      hsame0 p (fun h0 => hp' (by
        rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h0
        rw [inRange_iff hsbNw704]; omega))]
  have hke1b : Kept m0.dmem st1b.data.dmem := fun p hp' => by rw [hd1b]; exact hsav1.2 p (hke0 p hp')
  have hzero1b : BytesAt st1b.data.dmem (frm + 8#64) (List.replicate 344 0) := by
    rw [show (344#64).toNat = 344 from rfl, show UInt8.ofNat (0#64).toNat = 0 from rfl] at hzero1
    rw [hd1b]; exact hzero1
  have hslots1b :
      WordAt st1b.data.dmem (frm + 352#64) (m0.regs.get64 .rbx) ∧
      WordAt st1b.data.dmem (frm + 360#64) (m0.regs.get64 .r12) ∧
      WordAt st1b.data.dmem (frm + 368#64) (m0.regs.get64 .r13) ∧
      WordAt st1b.data.dmem (frm + 376#64) (m0.regs.get64 .r14) ∧
      WordAt st1b.data.dmem (frm + 384#64) (m0.regs.get64 .r15) := by
    have lift : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 392 →
        WordAt st0.data.dmem (frm + BitVec.ofNat 64 o) v →
        WordAt st1b.data.dmem (frm + BitVec.ofNat 64 o) v := fun h1 h2 hw i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [hd1b, hsame1_0 _ (by
        rintro (ha | hb)
        · rw [show (344#64).toNat = 344 from rfl,
              inRange_iff (by rw [add_toNat (by omega)]; omega),
              addr_add, add_toNat (by omega), add_toNat (by omega)] at ha; omega
        · rw [inRange_iff (by rw [hsb0_8N]; omega), hsb0_8N, addr_add, add_toNat (by omega)] at hb; omega)]
      exact hw i (by simp [hi])
    exact ⟨lift (by decide) (by decide) hslots0.1, lift (by decide) (by decide) hslots0.2.1,
      lift (by decide) (by decide) hslots0.2.2.1, lift (by decide) (by decide) hslots0.2.2.2.1,
      lift (by decide) (by decide) hslots0.2.2.2.2⟩
  have hpos0W : WordAt st1b.data.dmem (frm + 344#64) (BitVec.ofNat 64 0) := fun i hi => by
    simp only [List.length_map, List.length_range] at hi
    have := hzero1b (336 + i) (by rw [List.length_replicate]; omega)
    rw [List.getElem_replicate, addr_add, show 8 + (336 + i) = 344 + i by omega, ← addr_add] at this
    rw [this]; congr 1
    simp only [List.getElem_map, List.getElem_range]
    interval_cases i <;> rfl
  -- Stage 2: Parts absorption loop
  have hloopInv0 : LoopInv m0 k parts 0 st1b :=
    ⟨hpc2Init, hpartsPos, hrsp1b, hrbx1b, hr12_1b, hr14_1b, hr15_1b,
     fun i hi => by
       rw [List.length_replicate] at hi
       have := hzero1b i (by rw [List.length_replicate]; omega)
       rw [List.getElem_replicate] at this
       rw [List.getElem_replicate]; exact this,
     fun _ hi => absurd hi (by simp), by simpa using hpos0W, hslots1b, hsame1b, hke1b, hrbp1b⟩
  exact Sym.loop (tr := step1 Host.exe) (Q := AfterLoop m0 k parts)
    (fun μ st => ∃ idx, μ = parts.length - idx ∧ LoopInv m0 k parts idx st)
    (fun _ _ ⟨idx, _, hI⟩ => Eventually.mono (loop_step hp hupd hpre hI) fun st' h =>
      h.imp_right fun h' => ⟨parts.length - (idx + 1), by have := hI.lt; omega, idx + 1, rfl, h'⟩)
    ⟨0, rfl, hloopInv0⟩

private structure AfterFinalize (m0 : MachineData) (k : Nat)
    (parts : List (BitVec 64 × List UInt8)) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + Shake256.b5Offset)
  rsp : st.data.regs.get64 .rsp = stackBelow m0 392
  out : BytesAt st.data.dmem (m0.regs.get64 .rdx) (LeanVrf.shake40 (parts.map (·.2)).flatten)
  same : SameOutside m0.dmem st.data.dmem (fun a =>
    InRange (m0.regs.get64 .rdx) 40 a ∨ InRange (stackBelow m0 shake256Stack) shake256Stack a)
  kept : Kept m0.dmem st.data.dmem
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp
  savedSlots :
    WordAt st.data.dmem (stackBelow m0 392 + 352#64) (m0.regs.get64 .rbx) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 360#64) (m0.regs.get64 .r12) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 368#64) (m0.regs.get64 .r13) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 376#64) (m0.regs.get64 .r14) ∧
    WordAt st.data.dmem (stackBelow m0 392 + 384#64) (m0.regs.get64 .r15)
  retUnch : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
    m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

private theorem finalize_step (hp : Placed Shake256.code k)
    (hfin : ∀ {msg : List UInt8},
      Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg))
    {parts : List (BitVec 64 × List UInt8)} {m0 : MachineData} {stL : MachineState}
    (hpre : Shake256Pre parts m0) (hAL : AfterLoop m0 k parts stL) :
    Eventually (step1 Host.exe) (AfterFinalize m0 k parts) stL := by
  obtain ⟨-, hstk, ⟨hrcB, hrcNw, hrcAp⟩, hgot, houtMap, houtNw, houtAp, hparts⟩ := id hpre
  obtain ⟨-, hsumLt, -, -, -, -⟩ := id hparts
  have hsp704 : 704 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  let outPtr := m0.regs.get64 .rdx
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 400
  let frm := stackBelow m0 392
  let msg := (parts.map (·.2)).flatten
  have hmsgLen : msg.length = (parts.map (·.2.length)).sum := by
    simp only [msg, length_flatten_eq_sum, List.map_map]; rfl
  have hmsgLt : msg.length < 136 := by omega
  have hspSb : (rspOf m0).toNat = sb.toNat + 704 := by
    have := sub_toNat hsp704; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 304 := by
    have := sub_toNat (a := rspOf m0) (n := 400) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 312 := by
    have := sub_toNat (a := rspOf m0) (n := 392) (by omega); change frm.toNat = _ at this; omega
  have hsbLt : sb.toNat + 712 ≤ 2 ^ 64 := by omega
  have hb0Nw : NoWrap b0 408 := by unfold NoWrap; omega
  have hsbNw704 : NoWrap sb 704 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 408 := fun i hi => by
    have := hstk.2.2 (304 + i) (by show 304 + i < 704 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (304 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (304 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  let retAddr4 := Host.addrOf (k + Shake256.b4Offset + Shake256.b4.length)
  let env4 := Env.ofMachine stL.data [(b0, 408)] (fun _ => 0) retAddr4.toBitVec
  have hwf4 : env4.WF := Env.wf_of ⟨⟨fun i hi => hAL.kept _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm4 : Match env4 startB4 stL.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hAL.rsp.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of Shake256.b4_in_code (by simp [Shake256.b4]) hp) shk_b4 hwf4 (fun _ _ => rfl)
    hAL.pc hm4 fun st4 hm4' hpc4 => ?_
  have hb4_0 : env4.regions[0]? = some (b0, 408) := rfl
  have hsame4_L : SameOutside stL.data.dmem st4.data.dmem (InRange b0 8) :=
    same_region hm4' hwf4 hb4_0 (by decide) (by decide)
  have hsame4 : SameOutside m0.dmem st4.data.dmem (InRange sb 704) := fun p hp' => by
    rw [hsame4_L p (fun h => hp' (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega)] at h; rw [inRange_iff hsbNw704]; omega)),
        hAL.same p hp']
  have hke4 : Kept m0.dmem st4.data.dmem := fun p hp' => hm4'.kept hwf4 p (hAL.kept p hp')
  have hrsp4 : rspOf st4.data = b0 := (hm4'.regs .rsp _ rfl).trans (BitVec.add_zero _)
  have hrdi4 : st4.data.regs.get64 .rdi = frm + 8#64 := by
    have h' := hm4'.regs .rdi _ rfl
    change st4.data.regs.get64 .rdi = b0 + BitVec.ofInt 64 16 at h'
    rw [h', show BitVec.ofInt 64 16 = 16#64 from rfl, ← hb0Add8, addr_add]
  have hrsi4 : st4.data.regs.get64 .rsi = outPtr := (hm4'.regs .rsi _ rfl).trans hAL.rbx
  have hrbp4 := (keep hm4 hm4' .rbp rfl rfl).trans hAL.rbp
  have hsbFin : stackBelow st4.data finalizeShakeStack = sb := by
    apply BitVec.eq_of_toNat_eq
    unfold stackBelow; dsimp only [finalizeShakeStack]
    rw [hrsp4, sub_toNat (by omega)]; omega
  have hfinPre : FinalizeShakePre msg st4.data := by
    unfold FinalizeShakePre; dsimp only [finalizeShakeStack]
    have hsbFin' : stackBelow st4.data 304 = sb := hsbFin
    have hrcAp' : vrfRcAddr.toNat + 192 ≤ sb.toNat ∨ sb.toNat + 712 ≤ vrfRcAddr.toNat := hrcAp
    have houtAp' : outPtr.toNat + 40 ≤ sb.toNat ∨ sb.toNat + 712 ≤ outPtr.toNat := houtAp
    refine ⟨hmsgLt,
      ⟨by rw [hrsp4]; omega, by rw [hrsp4]; omega, fun i hi => by
        show (st4.data.dmem.get? (stackBelow st4.data 304 + BitVec.ofNat 64 i)).isSome = true
        rw [hsbFin']; exact hke4 _ (hstk.2.2 i (by show i < 704 + 8; omega))⟩,
      ⟨fun i hi => by
        have hrcL : rcBytes.length = 192 := by decide +kernel
        have hi192 : i < 192 := hrcL ▸ hi
        rw [hsame4 _ (by unfold NoWrap at hrcNw; rw [inRange_iff hsbNw704, add_toNat (by omega)]; omega)]
        exact hrcB i hi,
       hrcNw, by rw [hsbFin']; unfold Apart; omega⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hgotMs := GotAt.symbols hgot (show ["memset"].Sublist ["memcpy", "memset"] by decide)
      refine GotAt.transport hgotMs (fun l hl i hi => ?_) (fun l hl => ?_) (fun l hl a ha => ?_)
      · apply hsame4
        have hnwG : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := (hgotMs.1 l hl).2.1
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMs.1 l hl).2.2.1
        rw [inRange_iff hsbNw704, add_toNat (by omega)]; omega
      · have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMs.1 l hl).2.2.1
        rw [show rspOf st4.data - BitVec.ofNat 64 304 = sb from hsbFin]; unfold Apart; omega
      · simp only [List.mem_singleton] at ha; subst ha
        have hapG : (gotAddr l).toNat + 8 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (gotAddr l).toNat := (hgotMs.1 l hl).2.2.1
        rw [hrdi4]; unfold Apart; rw [add_toNat (by omega)]; omega
    · rw [hrdi4]; intro i hi
      rw [show frm + 8#64 + BitVec.ofNat 64 i = b0 + BitVec.ofNat 64 (16 + i) by
        rw [← hb0Add8, addr_add, addr_add]; congr 2; omega]
      exact hke4 _ (hb0Map0 (16 + i) (by omega))
    · rw [hrdi4]; unfold NoWrap; rw [add_toNat (by omega)]; omega
    · rw [hrdi4, hsbFin']; unfold Apart; rw [add_toNat (by omega)]; omega
    · rw [hrdi4]; unfold Apart; rw [add_toNat (by omega)]; omega
    · rw [hrdi4]; intro i hi
      have hi200 : i < 200 := by simpa only [List.length_replicate] using hi
      rw [addr_add, hsame4_L _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
          ← addr_add]
      exact hAL.stateZero i hi
    · rw [hrdi4, addr_add]; intro i hi
      rw [addr_add, hsame4_L _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
          ← addr_add]
      exact hAL.bufBytes i hi
    · rw [hrdi4, addr_add]; intro i hi; simp only [List.length_map, List.length_range] at hi
      rw [addr_add, hsame4_L _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega),
          ← addr_add]
      exact hAL.posWord i (by simp [hi])
    · rw [hrsi4]; intro i hi; exact hke4 _ (houtMap i hi)
    · rw [hrsi4]; exact houtNw
    · rw [hrsi4, hsbFin']; unfold Apart; omega
    · rw [hrdi4, hrsi4]; unfold Apart; rw [add_toNat (by omega)]; omega
  refine call_then hpc4 hfin hfinPre fun st5 hpc5 hrsp5 hfinPost => .done _ ?_
  obtain ⟨hout5, hsame5_4, hsav5⟩ := hfinPost
  rw [hrdi4, hrsi4, hsbFin] at hsame5_4
  rw [hrsi4] at hout5
  dsimp only [finalizeShakeStack] at hsame5_4
  have hslotsUnch : ∀ off, 352 ≤ off → off < 400 →
      st5.data.dmem.get? (frm + BitVec.ofNat 64 off) = stL.data.dmem.get? (frm + BitVec.ofNat 64 off) := fun off ho1 ho2 => by
    have houtAp' : (m0.regs.get64 .rdx).toNat + 40 ≤ sb.toNat ∨ sb.toNat + 712 ≤ (m0.regs.get64 .rdx).toNat := houtAp
    rw [hsame5_4 _ (by
      rintro (h1 | h2 | h3)
      · dsimp only [outPtr] at h1; rw [inRange_iff houtNw, add_toNat (by omega)] at h1; omega
      · rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega), add_toNat (by omega)] at h2; omega
      · rw [inRange_iff (by omega), add_toNat (by omega)] at h3; omega),
      hsame4_L _ (by rw [inRange_iff (by unfold NoWrap at hb0Nw; omega), add_toNat (by omega)]; omega)]
  have liftSlot : ∀ {o : Nat} {v : BitVec 64}, 352 ≤ o → o + 8 ≤ 392 →
      WordAt stL.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st5.data.dmem (frm + BitVec.ofNat 64 o) v := fun {o _} h1 h2 hw j hj => by
    simp only [List.length_map, List.length_range] at hj
    rw [addr_add, hslotsUnch (o + j) (by omega) (by omega), ← addr_add]
    exact hw j (by simp [hj])
  refine ⟨by rw [hpc5, Nat.add_assoc, Shake256.b4_next],
    by rw [show st5.data.regs.get64 .rsp = rspOf st5.data from rfl, hrsp5, hrsp4, hb0Add8],
    hout5,
    fun p hp' => by
      rw [hsame5_4 p (by
        rintro (h1 | h2 | h3)
        · exact hp' (.inl h1)
        · exact hp' (.inr (by rw [inRange_iff (by rw [add_toNat (by omega)]; omega), add_toNat (by omega)] at h2; rw [inRange_iff hsbNw704]; omega))
        · exact hp' (.inr (by rw [inRange_iff (by omega)] at h3; rw [inRange_iff hsbNw704]; omega))),
        hsame4 p (fun h => hp' (.inr h))],
    fun p hp' => hsav5.2 p (hke4 p hp'),
    (hsav5.1 .rbp (by decide)).trans hrbp4,
    ⟨liftSlot (by decide) (by decide) hAL.savedSlots.1,
     liftSlot (by decide) (by decide) hAL.savedSlots.2.1,
     liftSlot (by decide) (by decide) hAL.savedSlots.2.2.1,
     liftSlot (by decide) (by decide) hAL.savedSlots.2.2.2.1,
     liftSlot (by decide) (by decide) hAL.savedSlots.2.2.2.2⟩,
    fun j hj => by
      rw [show rspOf m0 + BitVec.ofNat 64 j = frm + BitVec.ofNat 64 (392 + j) by
            rw [← addr_add]; congr 1; exact (BitVec.sub_add_cancel _ _).symm,
          hslotsUnch (392 + j) (by omega) (by omega),
          hAL.same _ (by rw [inRange_iff hsbNw704, add_toNat (by omega)]; omega)]⟩

/-- **x86-64 `shake256` meets its specification on short-input slices (`totalLen < 136`).** -/
theorem shake256_spec (hp : Placed Shake256.code k)
    (hmemset : Spec (Labels.label Memset.entryLabel) VrfMemsetPre VrfMemsetPost)
    (hupd : ∀ {m : MachineData} {pos : Nat}, UpdateShortPre pos m →
      Eventually (step1 Host.exe)
        (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ UpdateShortPost pos m st.data)
        ⟨m, Labels.label Update.entryLabel⟩)
    (hfin : ∀ {msg : List UInt8},
      Spec (Labels.label FinalizeShake.entryLabel) (FinalizeShakePre msg) (FinalizeShakePost msg))
    {parts : List (BitVec 64 × List UInt8)} :
    Spec (Labels.label Shake256.entryLabel) (Shake256Pre parts) (Shake256Post parts) := by
  intro m0 hpre
  refine Eventually.bind (prologue_and_loop hp hmemset hupd hpre) fun stL hAL => ?_
  refine Eventually.bind (finalize_step hp hfin hpre hAL) fun st5 hAF => ?_
  have hstk := hpre.2.1
  have hsp704 : 704 ≤ (rspOf m0).toNat := hstk.1
  have hsp8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hstk.2.1
  let sb := stackBelow m0 shake256Stack
  let b0 := stackBelow m0 400
  let frm := stackBelow m0 392
  have hspSb : (rspOf m0).toNat = sb.toNat + 704 := by
    have := sub_toNat hsp704; change sb.toNat = _ at this; omega
  have hb0N : b0.toNat = sb.toNat + 304 := by
    have := sub_toNat (a := rspOf m0) (n := 400) (by omega); change b0.toNat = _ at this; omega
  have hfrmN : frm.toNat = sb.toNat + 312 := by
    have := sub_toNat (a := rspOf m0) (n := 392) (by omega); change frm.toNat = _ at this; omega
  have hb0Nw : NoWrap b0 408 := by unfold NoWrap; omega
  have hb0Add8 : b0 + 8#64 = frm := by
    apply BitVec.eq_of_toNat_eq; rw [add_toNat (by omega)]; omega
  have hb0Map0 : Mapped m0.dmem b0 408 := fun i hi => by
    have := hstk.2.2 (304 + i) (by show 304 + i < 704 + 8; omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 shake256Stack + BitVec.ofNat 64 (304 + i) = b0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      change (sb + BitVec.ofNat 64 (304 + i)).toNat = (b0 + BitVec.ofNat 64 i).toNat
      rw [add_toNat (by omega), add_toNat (by omega)]; omega] at this
  let env5 := Env.ofMachine st5.data [(b0, 408)]
  have hwf5 : env5.WF := Env.wf_of ⟨⟨fun i hi => hAF.kept _ (hb0Map0 i hi), hb0Nw⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm5 : Match env5 startB5 st5.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hAF.rsp.trans hb0Add8.symm, trivial⟩ trivial trivial trivial
  have liftS : ∀ (o : Nat) {v : BitVec 64},
      WordAt st5.data.dmem (frm + BitVec.ofNat 64 o) v →
      WordAt st5.data.dmem (b0 + BitVec.ofNat 64 (8 + o)) v := fun o _ hw => by
    rwa [show b0 + BitVec.ofNat 64 (8 + o) = frm + BitVec.ofNat 64 o by
      rw [← hb0Add8, addr_add]]
  have hloadRbx : env5.load 0 360 8 = m0.regs.get64 .rbx :=
    load_of_wordAt (r := 0) (liftS 352 hAF.savedSlots.1)
  have hloadR12 : env5.load 0 368 8 = m0.regs.get64 .r12 :=
    load_of_wordAt (r := 0) (liftS 360 hAF.savedSlots.2.1)
  have hloadR13 : env5.load 0 376 8 = m0.regs.get64 .r13 :=
    load_of_wordAt (r := 0) (liftS 368 hAF.savedSlots.2.2.1)
  have hloadR14 : env5.load 0 384 8 = m0.regs.get64 .r14 :=
    load_of_wordAt (r := 0) (liftS 376 hAF.savedSlots.2.2.2.1)
  have hloadR15 : env5.load 0 392 8 = m0.regs.get64 .r15 :=
    load_of_wordAt (r := 0) (liftS 384 hAF.savedSlots.2.2.2.2)
  have hloadRet : env5.load 0 400 8 = (retOf m0).toBitVec := by
    have hget : ∀ t < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) =
        some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t)).getD 0) := fun t ht => by
      have hmt := hb0Map0 (400 + t) (by omega)
      rw [show b0 + BitVec.ofNat 64 (400 + t) = rspOf m0 + BitVec.ofNat 64 t by
        rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _] at hmt
      revert hmt; cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) <;> simp
    have hretDef : (retOf m0).toBitVec = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
      simp [retOf]
    rw [hretDef, loadInt_of_get? m0.dmem (rspOf m0) 8 _ hget, Option.getD_some]
    unfold Env.load; congr 2; apply List.map_congr_left; intro j hj; rw [List.mem_range] at hj
    show (st5.data.dmem.get? (b0 + BitVec.ofNat 64 (400 + j))).getD 0 = _
    rw [show b0 + BitVec.ofNat 64 (400 + j) = rspOf m0 + BitVec.ofNat 64 j by
          rw [← addr_add]; congr 1; exact BitVec.sub_add_cancel _ _,
        hAF.retUnch j hj]
  refine exec_at (infix_of Shake256.b5_in_code (by simp [Shake256.b5]) hp) shk_b5 hwf5 nofun
    hAF.pc hm5 fun st6 hm6 hpc6 => ?_
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 rfl
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hpc6; rw [hpc6, hloadRet, Int64.ofBitVec_toBitVec]
  · have h' := hm6.regs .rsp _ rfl
    change rspOf st6.data = b0 + BitVec.ofInt 64 408 at h'
    rw [h', show BitVec.ofInt 64 408 = 400#64 + 8#64 from rfl, ← BitVec.add_assoc]
    dsimp only [b0, stackBelow]; rw [BitVec.sub_add_cancel]
  · rw [hd6]; exact hAF.out
  · intro p hp'; rw [hd6]; exact hAF.same p hp'
  · refine ⟨fun r hr => ?_, fun p hp' => by rw [hd6]; exact hAF.kept p hp'⟩
    cases r <;> simp only [calleeSaved] at hr <;> try exact Bool.noConfusion hr
    · exact (hm6.regs .rbx _ rfl).trans hloadRbx
    · exact (keep hm5 hm6 .rbp rfl rfl).trans hAF.rbp
    · exact (hm6.regs .r12 _ rfl).trans hloadR12
    · exact (hm6.regs .r13 _ rfl).trans hloadR13
    · exact (hm6.regs .r14 _ rfl).trans hloadR14
    · exact (hm6.regs .r15 _ rfl).trans hloadR15

end

end EthVRF.Proofs.X64.Shake256
