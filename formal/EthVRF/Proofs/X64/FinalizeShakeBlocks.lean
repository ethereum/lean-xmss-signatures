module

public import EthVRF.Asm.X64.FinalizeShake
public import EthXmss.Proofs.Elf.X64.Sym
public meta import EthVRF.Asm.X64.FinalizeShake

/-!
# Symbolic execution of leanVRF's x86-64 `Hasher::finalize_shake` blocks

`b1` is split into:
- `b1a`: `xorb $31, 200(%rbx,%r15)` (dynamic offset `200 + pos`)
- `b1b`: `xorb $-128, 335(%rbx)` (fixed offset `335`)
- `b1c`: 17 `xorq` + `movq %rbx, %rdi; callq keccak_f`
-/

namespace EthVRF.Proofs.X64.FinalizeShake

open EthXmss.Model.X64.Sym EthVRF.Asm.X64.Vrf

set_option Elab.async false

@[expose] public section

def b1a : List Directive := FinalizeShake.b1.take 1
def b1b : List Directive := (FinalizeShake.b1.drop 1).take 1
def b1c : List Directive := FinalizeShake.b1.drop 2

/-- Frame is 40 bytes: 8 callee ret slot + 24 saved regs (r15, r14, rbx) + 8 entry ret addr. -/
def startB0 : SState :=
  (init [40, 344, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)] [] [] [(.gotSlot "memset", 2, 0)]).withKnownBytes
    2 0 8 (.label "memset")
def startB1a : SState :=
  init [1] [] [] [] [(.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.reg .r15)) (.lit 200), 0, 0)]
def startB1b : SState := init [344] [(.rbx, .ptr 0 0)]
def startB1c : SState := init [40, 344] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def startB2 : SState := init [32, 344, 40] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]

end

sym_block fin_b0 := exec FinalizeShake.b0 startB0
sym_block fin_b1a := exec b1a startB1a
sym_block fin_b1b := exec b1b startB1b
sym_block fin_b1c := exec b1c startB1c
sym_block fin_b2 := exec FinalizeShake.b2 startB2

end EthVRF.Proofs.X64.FinalizeShake
