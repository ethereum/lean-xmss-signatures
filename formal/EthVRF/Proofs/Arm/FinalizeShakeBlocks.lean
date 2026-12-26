module

public import EthXmss.Proofs.Elf.Arm.Sym
meta import EthXmss.Proofs.Elf.Arm.Sym
public import EthVRF.Asm.Arm.FinalizeShake
meta import EthVRF.Asm.Arm.FinalizeShake

/-!
# Symbolic execution of leanVRF's AArch64 `Hasher::finalize_shake` blocks
-/

namespace EthVRF.Proofs.Arm.FinalizeShake

open EthXmss.Model.Arm.Sym EthVRF.Asm.Arm.Vrf

set_option Elab.async false

@[expose] public section

def b1a : List Directive := FinalizeShake.b1.take 4
def b1b : List Directive := FinalizeShake.b1.drop 4

def sB0 : SState := init [(32, true), (344, false)] (.ptr 0 32) [(.X0, .ptr 1 0)]
def sB1a : SState := init [(1, false)] .sp [(.X21, .ptr 0 (-200))]
def sB1b : SState := init [(344, false)] .sp [(.X20, .ptr 0 0)]
def sB2 : SState := init [(8, false), (8, false)] .sp [] [] []
  [(.bin .add .W64 (.reg .X20) (.reg .X8), (0, 0)),
   (.bin .add .W64 (.bin .add .W64 (.reg .X20) (.reg .X8)) (.lit 200), (1, 0))]
def sB3 : SState := init [] .sp
def sB4 : SState := init [(32, true), (344, false), (40, false)] (.ptr 0 0) [(.X20, .ptr 1 0), (.X19, .ptr 2 0)]

sym_block fin_b0 := exec FinalizeShake.b0 sB0
sym_block fin_b1a := exec b1a sB1a
sym_block fin_b1b := exec b1b sB1b
sym_block fin_b2 := exec FinalizeShake.b2 sB2
sym_block fin_b3 := exec FinalizeShake.b3 sB3
sym_block fin_b4 := exec FinalizeShake.b4 sB4

end

end EthVRF.Proofs.Arm.FinalizeShake
