module

public import EthVRF.Statements.Arm
public import EthVRF.Statements.BinaryArm
public import EthXmss.Proofs.Elf.Binary.Arm
public import EthVRF.Proofs.Arm.VrfVerify
public import EthXmss.Proofs.Elf.Arm.Frame

/-!
# Root theorem witness for the AArch64 leanVRF verifier

Proves `vrf_verify` and `linked_elf_verify_confined` under Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace VrfAsm.Arm

open VrfAsm.Statement VrfAsm.Statement.Arm VrfAsm.Statement.BinaryArm
open EthXmss.Model EthXmss.Model.Arm EthXmss.Model.Arm.BinaryBridge
open EthVRF.Proofs.Arm.VrfVerify

/-- **Confinement and full-memory correctness of AArch64 `vrf_verify` (invalid and valid inputs).** -/
theorem vrf_verify :
    VerifyInvalid ∧ VerifyInvalidCorrect ∧
    VerifyValidConfined ∧ VerifyValidCorrect := by
  refine ⟨verify_invalid, ?_, verify_valid_confined, ?_⟩
  · intro _ hV initState errCode hErr
    have ⟨_, hev⟩ := verify_invalid hV initState errCode hErr
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hdmem, ⟨hsavedRegs, hsp, _⟩⟩
    have hd1 : d₁' = EthXmss.Model.restrictMemory initState.dmem [] := hdmem
    subst hd1
    exact ⟨hpc, hx0, frame_dmemUnchanged hframe, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩
  · intro _ hCore pkBytes proofBytes initState hValid hpre
    have ⟨_, hev⟩ := verify_valid_confined hCore pkBytes proofBytes initState hValid hpre
    refine Eventually.mono (Eventually.frame_restrict hev) ?_
    intro st₂ ⟨d₁', hframe, hpc, hx0, hsame, ⟨hsavedRegs, hsp, _⟩⟩
    exact ⟨hpc, hx0, frame_sameOutside hframe hsame, ⟨hsavedRegs, hsp, frame_memKept hframe⟩⟩

/-- **Linked-ELF binary end theorem (AArch64)**: any raw ELF64 byte array that `verifyArmElf`
accepts against `vrfArmElfSpec` satisfies, on `mkArmHost`, the confined verification theorems for
`vrf_verify`. -/
theorem linked_elf_verify_confined : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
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

end VrfAsm.Arm

/-- info: 'VrfAsm.Arm.vrf_verify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.Arm.vrf_verify

/-- info: 'VrfAsm.Arm.linked_elf_verify_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VrfAsm.Arm.linked_elf_verify_confined

end
