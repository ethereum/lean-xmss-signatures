module

public import EthVRF.Statements.X64
public import EthVRF.Statements.BinaryX64
public import EthXmss.Proofs.Elf.Binary.X64
public import EthVRF.Proofs.X64.VrfVerify
public import EthXmss.Proofs.Elf.X64.Frame

/-!
# Root theorem witness for the x86-64 leanVRF verifier

Proves `vrf_verify` and `linked_elf_verify_confined` under Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace VrfAsm.X64

open VrfAsm.Statement VrfAsm.Statement.X64 VrfAsm.Statement.BinaryX64
open EthXmss.Model EthXmss.Model.X64 EthXmss.Model.X64.BinaryBridge
open EthVRF.Proofs.X64.VrfVerify

/-- **Confinement and full-memory correctness of x86-64 `vrf_verify` (invalid and valid inputs).** -/
theorem vrf_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧
    VerifyValidConfined ∧ VerifyValidCorrect := by
  refine ⟨verify_invalid, ?_, verify_valid_confined, ?_⟩
  · intro _ hV initState retAddr errCode hStack hRetAddr hErr
    have ⟨_, hev⟩ := verify_invalid hV initState retAddr errCode hStack hRetAddr hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩
  · intro _ hCore pkBytes proofBytes initState retAddr hValid hpre
    have ⟨_, hev⟩ := verify_valid_confined hCore pkBytes proofBytes initState retAddr hValid hpre
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
    exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
      ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩

/-- **Linked-ELF binary end theorem (x86-64)**: any raw ELF64 byte array that `verifyX64Elf`
accepts against `vrfX64ElfSpec` satisfies, on `mkX64Host`, the confined verification theorems for
`vrf_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  have hCore : CorePlaced :=
    { verify        := hPlaced 0 (by decide)
      memcmp        := hPlaced 1 (by decide)
      memcpy        := hPlaced 2 (by decide)
      memset        := hPlaced 3 (by decide)
      keccakF       := hPlaced 4 (by decide)
      update        := hPlaced 5 (by decide)
      finalizeShake := hPlaced 6 (by decide)
      shake256      := hPlaced 7 (by decide) }
  have hLd := congrArg Int64.toBitVec (hRodata 0 (show 0 < 2 by decide))
  have hRc := congrArg Int64.toBitVec (hRodata 1 (show 1 < 2 by decide))
  exact ⟨hLd, hRc, vrf_verify.1 hCore.verify, vrf_verify.2.2.1 hCore⟩

end VrfAsm.X64

/-- info: 'VrfAsm.X64.vrf_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.X64.vrf_verify

/-- info: 'VrfAsm.X64.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.X64.linked_elf_verify_confined

end
