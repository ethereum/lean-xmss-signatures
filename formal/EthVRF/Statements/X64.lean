module

public import EthVRF.Spec.LeanVrf
public import EthVRF.Statements.CAbi
public import EthXmss.Model.X64
public import EthVRF.Asm.X64.Memcmp
public import EthVRF.Asm.X64.Memcpy
public import EthVRF.Asm.X64.Memset
public import EthVRF.Asm.X64.KeccakF
public import EthVRF.Asm.X64.Update
public import EthVRF.Asm.X64.FinalizeShake
public import EthVRF.Asm.X64.Shake256
public import EthVRF.Asm.X64.VrfVerify
public import EthVRF.Asm.X64.Rodata

/-!
# End-theorem statements for the x86-64 rustc-compiled leanVRF verifier

Statement-only module defining the correctness and confinement statements for the single C-ABI
entry point `vrf_verify` over Kraken's x86-64 `Host`.
Proved in `EthVRF/Proofs/VrfAsm/X64.lean` under Lean's three standard axioms.
-/

@[expose] public section

namespace VrfAsm.Statement.X64

open EthXmss.Model EthXmss.Model.X64 EthXmss.Protocol.KeccakHash VrfAsm.Statement
open EthVRF.Asm.X64.Vrf

/-- Label of the 8-byte `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainLabel : String := EthVRF.Asm.X64.Vrf.data0Label

/-- Label of the 192-byte Keccak-f[1600] round constants table in `.rodata`. -/
abbrev roundConstsLabel : String := EthVRF.Asm.X64.Vrf.data1Label

/-- Bytes rustc's assembly holds at the `"VRF_LEAF"` label. -/
abbrev leafDomainBytes : List UInt8 := tableAt leafDomainLabel rodata

/-- Bytes rustc's assembly holds at the Keccak round-constants label. -/
abbrev roundConstsBytes : List UInt8 := tableAt roundConstsLabel rodata

abbrev leafDomainSize : Nat := leafDomainBytes.length
abbrev roundConstsSize : Nat := roundConstsBytes.length

/-- Stack bytes below entry RSP used by `vrf_verify` on invalid pointer/length paths
(6 saved callee-saved registers pushed before the `proof == null` / `proof_len != 1320` checks). -/
abbrev vrfInvalidStackSize : Nat := 48

/-- Stack bytes below entry RSP used by `vrf_verify` and its callees. -/
abbrev vrfStackSize : Nat := 912

/-- Address of the `"VRF_LEAF"` domain separator in `.rodata`. -/
abbrev leafDomainAddr [Labels] : BitVec 64 := (label leafDomainLabel).toBitVec

/-- Address of the Keccak round constants table in `.rodata`. -/
abbrev roundConstsAddr [Labels] : BitVec 64 := (label roundConstsLabel).toBitVec

/-- All eight functions (`vrf_verify` and its seven callees) are placed in `Host.prog`. -/
structure CorePlaced [Host] : Prop where
  verify        : ∃ k, Placed VrfVerify.code k
  memcmp        : ∃ k, Placed Memcmp.code k
  memcpy        : ∃ k, Placed Memcpy.code k
  memset        : ∃ k, Placed Memset.code k
  keccakF       : ∃ k, Placed KeccakF.code k
  update        : ∃ k, Placed Update.code k
  finalizeShake : ∃ k, Placed FinalizeShake.code k
  shake256      : ∃ k, Placed Shake256.code k

/-- Common precondition for valid-length/non-null `vrf_verify`. -/
def VerifyPre [Labels] (stackSize : Nat) (pkReg proofReg : Reg64) (gotSyms : List Label)
    (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64) : Prop :=
  StackOk initState stackSize ∧
  BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
  ReadOnlyBuf initState.dmem leafDomainAddr leafDomainBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem roundConstsAddr roundConstsBytes initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState pkReg) pkBytes.toList initState stackSize ∧
  ReadOnlyBuf initState.dmem (reg initState proofReg) proofBytes.toList initState stackSize ∧
  GotAt initState stackSize [] gotSyms

/-- Allowed memory regions for a confined verification run. -/
def verifyRegions [Labels] (stackSize : Nat) (pkReg proofReg : Reg64) (gotSyms : List Label)
    (initState : MachineData) : List (BitVec 64 × Nat) :=
  [ (stackBottom initState stackSize, stackSize + retAddrSize),
    (reg initState pkReg, pkSize), (reg initState proofReg, proofSize),
    (leafDomainAddr, leafDomainSize), (roundConstsAddr, roundConstsSize) ] ++
  gotSyms.map fun sym => (gotAddr sym, gotSlotSize)

/-! ## Per-host conclusions (shared by assembly and linked-ELF statements) -/

/-- Invalid pointer/length rejection by x86-64 `vrf_verify`, confined to the 48-byte callee-save
stack slot and 8-byte return address (never dereferencing `pk` or `proof`). -/
def VerifyInvalidOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    StackOk initState vrfInvalidStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = some errCode →
    RunConfined VrfVerify.entryLabel initState
      [(stackBottom initState vrfInvalidStackSize, vrfInvalidStackSize + retAddrSize)]
      (fun s => CallPost s retAddr vrfInvalidStackSize (BitVec.ofNat 64 errCode))

/-- Full-memory invalid pointer/length rejection by x86-64 `vrf_verify` on `Host`. -/
def VerifyInvalidCorrectOn [Host] : Prop :=
  ∀ (initState : MachineData) (retAddr : Int64) (errCode : Nat),
    StackOk initState vrfInvalidStackSize →
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) →
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = some errCode →
    Eventually (step1 Host.exe)
      (CallPost initState retAddr vrfInvalidStackSize (BitVec.ofNat 64 errCode))
      ⟨initState, label VrfVerify.entryLabel⟩

/-- Memory-confined valid-argument execution of x86-64 `vrf_verify` on `Host`. -/
def VerifyValidConfinedOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = none →
    VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    RunConfined VrfVerify.entryLabel initState
      (verifyRegions vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"] initState)
      (fun s => CallPost s retAddr vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rdx)) ⟨proofBytes⟩ then 0 else 1))

/-- Full-memory valid-argument execution of x86-64 `vrf_verify` on `Host`. -/
def VerifyValidCorrectOn [Host] : Prop :=
  ∀ (pkBytes : Vector UInt8 pkSize) (proofBytes : Vector UInt8 proofSize)
    (initState : MachineData) (retAddr : Int64),
    checkedErrorCode (reg initState .rdi) (reg initState .rsi)
      (reg initState .rcx) (reg initState .r8) = none →
    VerifyPre vrfStackSize .rdi .rcx ["memcpy", "memset", "memcmp"]
      pkBytes proofBytes initState retAddr →
    Eventually (step1 Host.exe)
      (CallPost initState retAddr vrfStackSize
        (if LeanVrf.verify ⟨pkBytes⟩ (UInt64.ofBitVec (reg initState .rdx)) ⟨proofBytes⟩ then 0 else 1))
      ⟨initState, label VrfVerify.entryLabel⟩

/-! ## Host-polymorphic assembly theorems -/

def VerifyInvalid : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerify.code k) → VerifyInvalidOn

def VerifyInvalidCorrect : Prop :=
  ∀ [Host], (∃ k, Placed VrfVerify.code k) → VerifyInvalidCorrectOn

def VerifyValidConfined : Prop :=
  ∀ [Host], CorePlaced → VerifyValidConfinedOn

def VerifyValidCorrect : Prop :=
  ∀ [Host], CorePlaced → VerifyValidCorrectOn

end VrfAsm.Statement.X64

end
