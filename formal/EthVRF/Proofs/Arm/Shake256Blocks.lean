module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.Shake256
meta import EthVRF.Asm.Arm.Shake256

/-!
# Symbolic execution of AArch64 `shake256` blocks
-/

namespace EthVRF.Proofs.Arm.Shake256

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def sB0 : SState := init [(400, true)] (.ptr 0 400)
def sB1 : SState := init [(400, true), (32, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def sB2 : SState := init [(400, true), (32, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def sB3 : SState := init [] .sp
def sB4 : SState := init [(400, true), (48, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]
def sB5 : SState := init [(400, true)] (.ptr 0 0)
def sB6 : SState := init [(400, true)] (.ptr 0 0)

sym_block shk_b0 := exec Shake256.b0 sB0
sym_block shk_b1 := exec Shake256.b1 sB1
sym_block shk_b2 := exec Shake256.b2 sB2
sym_block shk_b3 := exec Shake256.b3 sB3
sym_block shk_b4 := exec Shake256.b4 sB4
sym_block shk_b5 := exec Shake256.b5 sB5
sym_block shk_b6 := exec Shake256.b6 sB6

end

end EthVRF.Proofs.Arm.Shake256
