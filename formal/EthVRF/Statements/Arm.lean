module

public import EthVRF.Spec.LeanVrf
public import EthVRF.Statements.CAbi
public import EthXmss.Model.Arm
public import EthVRF.Asm.Arm.Memcmp
public import EthVRF.Asm.Arm.Memcpy
public import EthVRF.Asm.Arm.Memset
public import EthVRF.Asm.Arm.KeccakF
public import EthVRF.Asm.Arm.Update
public import EthVRF.Asm.Arm.FinalizeShake
public import EthVRF.Asm.Arm.Shake256
public import EthVRF.Asm.Arm.VrfVerify
public import EthVRF.Asm.Arm.Rodata

/-!
# End-theorem statements for the AArch64 rustc-compiled leanVRF verifier

Statement-only module defining the correctness and confinement statements for the single C-ABI
entry point `vrf_verify` over `EthXmss.Model.Arm.Host`.
Proved in `EthVRF/Proofs/VrfAsm/Arm.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace VrfAsm.Statement.Arm

open EthXmss.Model EthXmss.Model.Arm VrfAsm.Statement
open EthVRF.Asm.Arm.Vrf

/-- Label of the 8-byte `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainLabel : String := EthVRF.Asm.Arm.Vrf.data0Label

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthVRF.Asm.Arm.Vrf.data1Label

/-- Bytes rustc's assembly holds at the `"VRF_LEAF"` label. -/
abbrev leafDomainBytes : List UInt8 := tableAt leafDomainLabel rodata

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev leafDomainSize : Nat := leafDomainBytes.length
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Stack bytes below entry SP used by `vrf_verify` and its callees. -/
abbrev vrfStackSize : Nat := 816

/-- Address of the `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainAddr [Labels] : BitVec 64 := (label leafDomainLabel).toBitVec

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label roundConstsLabel).toBitVec

/-- All eight functions (`vrf_verify` and its seven callees) are placed in `Host.prog`. -/
structure CorePlaced [EthXmss.Model.Arm.Host] : Prop where
  verify        : ∃ k, Placed VrfVerify.code k
  memcmp        : ∃ k, Placed Memcmp.code k
  memcpy        : ∃ k, Placed Memcpy.code k
  memset        : ∃ k, Placed Memset.code k
  keccakF       : ∃ k, Placed KeccakF.code k
  update        : ∃ k, Placed Update.code k
  finalizeShake : ∃ k, Placed FinalizeShake.code k
  shake256      : ∃ k, Placed Shake256.code k

/-- Common precondition for valid-length/non-null AArch64 `vrf_verify`. -/
def VerifyPre [Labels] (stackSize : Nat)
    (pkAddr proofAddr : MachineData → BitVec 64)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) : Prop :=
  StackOk initState stackSize ∧
  ReadOnlyBuf initState.dmem leafDomainAddr leafDomainBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (pkAddr initState) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (proofAddr initState) proofBytes.toList initState stackSize

/-- Allowed memory regions for a confined AArch64 verification run. -/
def verifyRegions [Labels] (stackSize : Nat)
    (pkAddr proofAddr : MachineData → BitVec 64)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize),
    (pkAddr initState, pkSize), (proofAddr initState, proofSize),
    (leafDomainAddr, leafDomainSize), (roundConstsAddr, roundConstsSize) ]

/-! ## Per-host conclusions (shared by assembly and linked-ELF statements) -/

/-- Invalid pointer/length rejection by AArch64 `vrf_verify`, confined to empty data memory. -/
def VerifyInvalidOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = some errCode →
    let confinedState := { initState with dmem := restrictMemory initState.dmem [] }
    (∀ addr, confinedState.dmem.get? addr = none) ∧
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf confinedState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        finalState.data.dmem = confinedState.dmem ∧
        Saved confinedState finalState.data)
      ⟨confinedState, label VrfVerify.entryLabel⟩

/-- Full-memory invalid pointer/length rejection by AArch64 `vrf_verify` on `Host`. -/
def VerifyInvalidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (initState : MachineData) (errCode : Nat),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = some errCode →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (fun finalState =>
        finalState.pc = retOf initState ∧
        finalState.data.regs.X0 = UInt64.ofNat errCode ∧
        SameOutside initState.dmem finalState.data.dmem (fun _ => False) ∧
        Saved initState finalState.data)
      ⟨initState, label VrfVerify.entryLabel⟩

/-- Memory-confined valid-argument execution of AArch64 `vrf_verify` on `Host`. -/
def VerifyValidConfinedOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = none →
    VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec)
      pkBytes proofBytes initState →
    RunConfined VrfVerify.entryLabel initState
      (verifyRegions vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec) initState)
      (fun s => CallPost s vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X2 ⟨proofBytes⟩ then 0 else 1))

/-- Full-memory valid-argument execution of AArch64 `vrf_verify` on `Host`. -/
def VerifyValidCorrectOn [EthXmss.Model.Arm.Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData),
    checkedErrorCode initState.regs.X0.toBitVec initState.regs.X1.toBitVec
      initState.regs.X3.toBitVec initState.regs.X4.toBitVec = none →
    VerifyPre vrfStackSize (·.regs.X0.toBitVec) (·.regs.X3.toBitVec)
      pkBytes proofBytes initState →
    Eventually (step1 EthXmss.Model.Arm.Host.exe)
      (CallPost initState vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ initState.regs.X2 ⟨proofBytes⟩ then 0 else 1))
      ⟨initState, label VrfVerify.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyInvalid : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerify.code k) → VerifyInvalidOn

def VerifyInvalidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], (∃ k, Placed VrfVerify.code k) → VerifyInvalidCorrectOn

def VerifyValidConfined : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyValidConfinedOn

def VerifyValidCorrect : Prop :=
  ∀ [EthXmss.Model.Arm.Host], CorePlaced → VerifyValidCorrectOn

end VrfAsm.Statement.Arm

end
