	.att_syntax
	.file	"vrf_verify_asm.332e743eb10de5c0-cgu.0"
	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	4
	.type	memcmp,@function
memcmp:
.Lfunc_begin0:
	.cfi_sections .debug_frame
	.cfi_startproc
	testq	%rdx, %rdx
	je	.LBB0_1
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB0_4:
	movzbl	(%rdi,%rcx), %eax
	movzbl	(%rsi,%rcx), %r8d
	cmpb	%r8b, %al
	jne	.LBB0_7
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB0_4
	xorl	%eax, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.LBB0_1:
	xorl	%eax, %eax
	retq
.LBB0_7:
	.cfi_def_cfa_offset 16
	subl	%r8d, %eax
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end0:
	.size	memcmp, .Lfunc_end0-memcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	4
	.type	memcpy,@function
memcpy:
.Lfunc_begin1:
	.cfi_startproc
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.LBB1_4
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB1_2:
	movzbl	(%rsi,%rcx), %edi
	movb	%dil, (%rax,%rcx)
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB1_2
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
.LBB1_4:
	retq
.Lfunc_end1:
	.size	memcpy, .Lfunc_end1-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	4
	.type	memset,@function
memset:
.Lfunc_begin2:
	.cfi_startproc
	movq	%rdi, %rax
	testq	%rdx, %rdx
	je	.LBB2_4
	pushq	%rax
	.cfi_def_cfa_offset 16
	xorl	%ecx, %ecx
	.p2align	4
.LBB2_2:
	movb	%sil, (%rax,%rcx)
	#APP
	#NO_APP
	incq	%rcx
	cmpq	%rcx, %rdx
	jne	.LBB2_2
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
.LBB2_4:
	retq
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.vrf_verify,"ax",@progbits
	.globl	vrf_verify
	.p2align	4
	.type	vrf_verify,@function
vrf_verify:
.Lfunc_begin3:
	.cfi_startproc
	movl	$3, %eax
	testq	%rsi, %rsi
	je	.LBB3_3
	testq	%rdi, %rdi
	je	.LBB3_2
	cmpq	$40, %rsi
	jne	.LBB3_3
	movl	$5, %eax
	testq	%r8, %r8
	je	.LBB3_3
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$152, %rsp
	.cfi_def_cfa_offset 208
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rcx, %rbx
	testq	%rcx, %rcx
	je	.LBB3_7
	cmpq	$1320, %r8
	jne	.LBB3_12
	movq	%rdx, %r14
	movq	%rdi, 136(%rsp)
	movq	%rdx, 144(%rsp)
	leaq	.Lanon.590f69a993f0a44395864b73a406d149.1(%rip), %rax
	movq	%rax, 48(%rsp)
	movq	$8, 56(%rsp)
	movq	%rbx, 64(%rsp)
	movq	$40, 72(%rsp)
	leaq	144(%rsp), %rax
	movq	%rax, 80(%rsp)
	movq	$8, 88(%rsp)
	movq	$0, 40(%rsp)
	movq	$0, 32(%rsp)
	movq	$0, 24(%rsp)
	movq	$0, 16(%rsp)
	movq	$0, 8(%rsp)
	leaq	48(%rsp), %r12
	leaq	8(%rsp), %r13
	movl	$3, %esi
	movq	%r12, %rdi
	movq	%r13, %rdx
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	movq	40(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	32(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	24(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	movl	$40, %ebp
	leaq	96(%rsp), %r15
	.p2align	4
.LBB3_10:
	leaq	(%rbx,%rbp), %rax
	testb	$1, %r14b
	movq	%rax, %rcx
	cmoveq	%r15, %rcx
	cmovneq	%r15, %rax
	shrq	%r14
	movq	%rcx, 8(%rsp)
	movq	$40, 16(%rsp)
	movq	%rax, 24(%rsp)
	movq	$40, 32(%rsp)
	movq	$0, 80(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 64(%rsp)
	movq	$0, 56(%rsp)
	movq	$0, 48(%rsp)
	movl	$2, %esi
	movq	%r13, %rdi
	movq	%r12, %rdx
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	movq	80(%rsp), %rax
	movq	%rax, 128(%rsp)
	movq	72(%rsp), %rax
	movq	%rax, 120(%rsp)
	movq	64(%rsp), %rax
	movq	%rax, 112(%rsp)
	movq	48(%rsp), %rax
	movq	56(%rsp), %rcx
	movq	%rcx, 104(%rsp)
	movq	%rax, 96(%rsp)
	addq	$40, %rbp
	cmpq	$1320, %rbp
	jne	.LBB3_10
	leaq	96(%rsp), %rdi
	movl	$40, %edx
	movq	136(%rsp), %rsi
	callq	*memcmp@GOTPCREL(%rip)
	movl	%eax, %ecx
	xorl	%eax, %eax
	testl	%ecx, %ecx
	setne	%al
	jmp	.LBB3_12
.LBB3_2:
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %rbp
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	movl	$2, %eax
.LBB3_3:
	retq
.LBB3_7:
	.cfi_def_cfa_offset 208
	.cfi_offset %rbx, -56
	.cfi_offset %rbp, -16
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	movl	$4, %eax
.LBB3_12:
	addq	$152, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	.cfi_restore %rbx
	.cfi_restore %r12
	.cfi_restore %r13
	.cfi_restore %r14
	.cfi_restore %r15
	.cfi_restore %rbp
	retq
.Lfunc_end3:
	.size	vrf_verify, .Lfunc_end3-vrf_verify
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256:
.Lfunc_begin4:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%r13
	.cfi_def_cfa_offset 32
	pushq	%r12
	.cfi_def_cfa_offset 40
	pushq	%rbx
	.cfi_def_cfa_offset 48
	subq	$352, %rsp
	.cfi_def_cfa_offset 400
	.cfi_offset %rbx, -48
	.cfi_offset %r12, -40
	.cfi_offset %r13, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdx, %rbx
	movq	%rsi, %r14
	movq	%rdi, %r12
	shlq	$4, %r14
	addq	%rdi, %r14
	leaq	8(%rsp), %r15
	movl	$344, %edx
	movq	%r15, %rdi
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	.p2align	4
.LBB4_1:
	leaq	16(%r12), %r13
	movq	(%r12), %rsi
	movq	8(%r12), %rdx
	movq	%r15, %rdi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	movq	%r13, %r12
	cmpq	%r14, %r13
	jne	.LBB4_1
	leaq	8(%rsp), %rdi
	movq	%rbx, %rsi
	callq	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake
	addq	$352, %rsp
	.cfi_def_cfa_offset 48
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end4:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256, .Lfunc_end4-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	4
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update:
.Lfunc_begin5:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	pushq	%rax
	.cfi_def_cfa_offset 64
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	%rdi, %r15
	movq	336(%rdi), %rdi
	cmpq	$136, %rdi
	setae	%al
	testq	%rdx, %rdx
	sete	%cl
	orb	%al, %cl
	jne	.LBB5_8
	movq	%rdx, %rbx
	movq	%rsi, %r14
	xorl	%esi, %esi
	movq	memcpy@GOTPCREL(%rip), %rbp
	jmp	.LBB5_2
	.p2align	4
.LBB5_7:
	movq	%r13, %rsi
	cmpq	%rbx, %r13
	jae	.LBB5_8
.LBB5_2:
	movl	$136, %eax
	subq	%rdi, %rax
	movq	%rbx, %r12
	subq	%rsi, %r12
	cmpq	%r12, %rax
	cmovbq	%rax, %r12
	movq	%r12, %r13
	addq	%rsi, %r13
	setb	%al
	cmpq	%rbx, %r13
	seta	%cl
	orb	%al, %cl
	je	.LBB5_4
	addq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB5_7
	jmp	.LBB5_6
	.p2align	4
.LBB5_4:
	leaq	200(%r15), %rax
	addq	%rax, %rdi
	addq	%r14, %rsi
	movq	%r12, %rdx
	callq	*%rbp
	addq	336(%r15), %r12
	movq	%r12, %rdi
	movq	%rdi, 336(%r15)
	cmpq	$136, %rdi
	jb	.LBB5_7
.LBB5_6:
	movq	200(%r15), %rax
	movq	208(%r15), %rcx
	xorq	%rax, (%r15)
	xorq	%rcx, 8(%r15)
	movq	216(%r15), %rax
	xorq	%rax, 16(%r15)
	movq	224(%r15), %rax
	xorq	%rax, 24(%r15)
	movq	232(%r15), %rax
	xorq	%rax, 32(%r15)
	movq	240(%r15), %rax
	xorq	%rax, 40(%r15)
	movq	248(%r15), %rax
	xorq	%rax, 48(%r15)
	movq	256(%r15), %rax
	xorq	%rax, 56(%r15)
	movq	264(%r15), %rax
	xorq	%rax, 64(%r15)
	movq	272(%r15), %rax
	xorq	%rax, 72(%r15)
	movq	280(%r15), %rax
	xorq	%rax, 80(%r15)
	movq	288(%r15), %rax
	xorq	%rax, 88(%r15)
	movq	296(%r15), %rax
	xorq	%rax, 96(%r15)
	movq	304(%r15), %rax
	xorq	%rax, 104(%r15)
	movq	312(%r15), %rax
	xorq	%rax, 112(%r15)
	movq	320(%r15), %rax
	xorq	%rax, 120(%r15)
	movq	328(%r15), %rax
	xorq	%rax, 128(%r15)
	movq	%r15, %rdi
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	movq	$0, 336(%r15)
	xorl	%edi, %edi
	jmp	.LBB5_7
.LBB5_8:
	addq	$8, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end5:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update, .Lfunc_end5-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake,"ax",@progbits
	.p2align	4
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake:
.Lfunc_begin6:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	pushq	%r14
	.cfi_def_cfa_offset 24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset %rbx, -32
	.cfi_offset %r14, -24
	.cfi_offset %r15, -16
	movq	%rdi, %rbx
	movq	336(%rdi), %rax
	cmpq	$135, %rax
	movl	$135, %r15d
	cmovbq	%rax, %r15
	movq	%rsi, %r14
	addq	%r15, %rdi
	addq	$200, %rdi
	movl	$136, %edx
	subq	%r15, %rdx
	xorl	%esi, %esi
	callq	*memset@GOTPCREL(%rip)
	xorb	$31, 200(%rbx,%r15)
	xorb	$-128, 335(%rbx)
	movq	200(%rbx), %rax
	movq	208(%rbx), %rcx
	xorq	%rax, (%rbx)
	xorq	%rcx, 8(%rbx)
	movq	216(%rbx), %rax
	xorq	%rax, 16(%rbx)
	movq	224(%rbx), %rax
	xorq	%rax, 24(%rbx)
	movq	232(%rbx), %rax
	xorq	%rax, 32(%rbx)
	movq	240(%rbx), %rax
	xorq	%rax, 40(%rbx)
	movq	248(%rbx), %rax
	xorq	%rax, 48(%rbx)
	movq	256(%rbx), %rax
	xorq	%rax, 56(%rbx)
	movq	264(%rbx), %rax
	xorq	%rax, 64(%rbx)
	movq	272(%rbx), %rax
	xorq	%rax, 72(%rbx)
	movq	280(%rbx), %rax
	xorq	%rax, 80(%rbx)
	movq	288(%rbx), %rax
	xorq	%rax, 88(%rbx)
	movq	296(%rbx), %rax
	xorq	%rax, 96(%rbx)
	movq	304(%rbx), %rax
	xorq	%rax, 104(%rbx)
	movq	312(%rbx), %rax
	xorq	%rax, 112(%rbx)
	movq	320(%rbx), %rax
	xorq	%rax, 120(%rbx)
	movq	328(%rbx), %rax
	xorq	%rax, 128(%rbx)
	movq	%rbx, %rdi
	callq	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	movq	(%rbx), %rax
	movq	%rax, (%r14)
	movq	8(%rbx), %rax
	movq	%rax, 8(%r14)
	movq	16(%rbx), %rax
	movq	%rax, 16(%r14)
	movq	24(%rbx), %rax
	movq	%rax, 24(%r14)
	movq	32(%rbx), %rax
	movq	%rax, 32(%r14)
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end6:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake, .Lfunc_end6-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,"ax",@progbits
	.p2align	4
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f:
.Lfunc_begin7:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	pushq	%r15
	.cfi_def_cfa_offset 24
	pushq	%r14
	.cfi_def_cfa_offset 32
	pushq	%r13
	.cfi_def_cfa_offset 40
	pushq	%r12
	.cfi_def_cfa_offset 48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	subq	$224, %rsp
	.cfi_def_cfa_offset 280
	.cfi_offset %rbx, -56
	.cfi_offset %r12, -48
	.cfi_offset %r13, -40
	.cfi_offset %r14, -32
	.cfi_offset %r15, -24
	.cfi_offset %rbp, -16
	movq	(%rdi), %rax
	movq	%rax, 16(%rsp)
	movq	8(%rdi), %rax
	movq	%rax, 104(%rsp)
	movq	80(%rdi), %r15
	movq	120(%rdi), %r14
	movq	160(%rdi), %r13
	movq	88(%rdi), %rcx
	movq	%rcx, 56(%rsp)
	movq	128(%rdi), %rdx
	movq	168(%rdi), %rax
	movq	%rax, 80(%rsp)
	movq	96(%rdi), %r12
	movq	136(%rdi), %rcx
	movq	%rcx, 64(%rsp)
	movq	176(%rdi), %rax
	movq	%rax, 72(%rsp)
	movq	104(%rdi), %rbp
	movq	144(%rdi), %rbx
	movq	184(%rdi), %rax
	movq	%rax, 88(%rsp)
	movq	112(%rdi), %rax
	movq	%rax, (%rsp)
	movq	152(%rdi), %rsi
	movq	192(%rdi), %rcx
	movq	%rcx, 24(%rsp)
	movq	56(%rdi), %r9
	movq	64(%rdi), %r11
	movq	72(%rdi), %rcx
	movq	%rcx, 112(%rsp)
	movq	40(%rdi), %r8
	movq	%r8, 48(%rsp)
	movq	48(%rdi), %r10
	movq	16(%rdi), %r8
	movq	%r8, 96(%rsp)
	movq	24(%rdi), %r8
	movq	%r8, 40(%rsp)
	movq	%rdi, 168(%rsp)
	movq	32(%rdi), %rdi
	movq	%rdi, 8(%rsp)
	xorl	%ecx, %ecx
	.p2align	4
.LBB7_1:
	movq	%r9, 32(%rsp)
	movq	%rbp, 144(%rsp)
	movq	%r15, 152(%rsp)
	movq	%rcx, 216(%rsp)
	movq	48(%rsp), %rcx
	xorq	16(%rsp), %rcx
	movq	%r15, %rax
	xorq	%r14, %rax
	xorq	%rcx, %rax
	movq	%r10, %rcx
	xorq	104(%rsp), %rcx
	movq	56(%rsp), %r8
	xorq	%rdx, %r8
	xorq	%rcx, %r8
	movq	%r12, %r9
	xorq	64(%rsp), %r9
	movq	72(%rsp), %rcx
	xorq	96(%rsp), %rcx
	xorq	%r9, %rcx
	movq	%rsi, %rdi
	movq	%rsi, 160(%rsp)
	movq	%rbp, %rsi
	xorq	%rbx, %rsi
	movq	88(%rsp), %r15
	xorq	40(%rsp), %r15
	xorq	%rsi, %r15
	movq	(%rsp), %rsi
	xorq	%rdi, %rsi
	movq	24(%rsp), %rdi
	xorq	8(%rsp), %rdi
	xorq	%rsi, %rdi
	xorq	%r13, %rax
	xorq	80(%rsp), %r8
	xorq	%r11, %r15
	movq	%r15, %r9
	rolq	%r9
	xorq	%r8, %r9
	movq	%rbx, %rbp
	movq	%rdx, %rbx
	movq	%r8, %rdx
	rolq	%rdx
	movq	%rdi, %rsi
	movq	112(%rsp), %rdi
	xorq	%rdi, %rsi
	xorq	%rsi, %rdx
	movq	16(%rsp), %r8
	xorq	%rdx, %r8
	movq	%r8, 136(%rsp)
	xorq	%rdx, 48(%rsp)
	xorq	%rdx, 152(%rsp)
	xorq	%rdx, %r14
	xorq	%r13, %rdx
	movq	%rdx, 208(%rsp)
	movq	32(%rsp), %rdx
	xorq	%rdx, %rcx
	rolq	%rsi
	xorq	%rcx, %rsi
	movq	%rcx, %r8
	rolq	%r8
	xorq	%rax, %r8
	movq	104(%rsp), %r13
	xorq	%r8, %r13
	xorq	%r8, %r10
	xorq	%r8, 56(%rsp)
	xorq	%r8, %rbx
	movq	%rbx, 200(%rsp)
	xorq	80(%rsp), %r8
	movq	96(%rsp), %rcx
	xorq	%r9, %rcx
	xorq	%r9, %rdx
	movq	%rdx, 32(%rsp)
	xorq	%r9, %r12
	xorq	%r9, 64(%rsp)
	xorq	72(%rsp), %r9
	movq	%r9, 192(%rsp)
	xorq	%rsi, 40(%rsp)
	xorq	%rsi, %r11
	xorq	%rsi, 144(%rsp)
	xorq	%rsi, %rbp
	rolq	%rax
	xorq	88(%rsp), %rsi
	movq	%rsi, 128(%rsp)
	xorq	%r15, %rax
	movq	8(%rsp), %rsi
	xorq	%rax, %rsi
	xorq	%rax, %rdi
	movq	(%rsp), %r9
	xorq	%rax, %r9
	xorq	%rax, 160(%rsp)
	rolq	$21, %rbp
	xorq	24(%rsp), %rax
	movq	%r11, %rbx
	rolq	$55, %rbx
	rolq	$2, %r8
	rolq	$14, %rax
	movq	%rax, %rdx
	movq	%rax, 8(%rsp)
	rolq	$41, %r14
	movq	%r9, %r11
	movq	%r13, (%rsp)
	rolq	$43, %r12
	movq	%rcx, %r15
	rolq	$62, %r15
	rolq	$39, %r11
	movq	%rsi, 120(%rsp)
	rolq	$44, %r10
	movq	%r10, %rax
	notq	%rax
	andq	%r12, %rax
	movq	%rax, 16(%rsp)
	movq	%rbp, %rsi
	notq	%rsi
	andq	%rdx, %rsi
	xorq	%r12, %rsi
	movq	%rsi, 96(%rsp)
	notq	%r12
	andq	%rbp, %r12
	xorq	%r10, %r12
	movq	%r12, 104(%rsp)
	movq	136(%rsp), %r13
	movq	%r13, %r9
	notq	%r9
	andq	%r10, %r9
	movq	%rbx, %rcx
	notq	%rcx
	andq	%r11, %rcx
	xorq	%r15, %rcx
	movq	%rcx, 176(%rsp)
	movq	%r14, %rax
	movq	%r14, %rdx
	notq	%rdx
	movq	%r8, 184(%rsp)
	andq	%r8, %rdx
	xorq	%r11, %rdx
	movq	%rdx, 72(%rsp)
	notq	%r11
	andq	%r14, %r11
	xorq	%rbx, %r11
	movq	%r11, 80(%rsp)
	movq	%r8, %rdx
	notq	%rdx
	andq	%r15, %rdx
	notq	%r15
	andq	%rbx, %r15
	movq	%r15, 24(%rsp)
	movq	152(%rsp), %r11
	rolq	$3, %r11
	movq	40(%rsp), %rsi
	rolq	$28, %rsi
	movq	48(%rsp), %r14
	movq	200(%rsp), %r12
	rolq	$45, %r12
	movq	192(%rsp), %rcx
	rolq	$61, %rcx
	rolq	$20, %rdi
	movq	%rdi, %r8
	notq	%r8
	andq	%r11, %r8
	xorq	%rsi, %r8
	movq	%r8, 48(%rsp)
	movq	%r11, %r10
	movq	%r11, %r15
	notq	%r10
	andq	%r12, %r10
	xorq	%rdi, %r10
	movq	%rcx, %r11
	notq	%r11
	andq	%rsi, %r11
	notq	%rsi
	andq	%rsi, %rdi
	movq	8(%rsp), %rbx
	movq	%rbx, %rsi
	notq	%rsi
	andq	%r13, %rsi
	xorq	%rbp, %rsi
	movq	%rsi, 40(%rsp)
	xorq	%rbx, %r9
	movq	%r9, 8(%rsp)
	movq	32(%rsp), %r8
	movq	%r12, %r9
	notq	%r9
	andq	%rcx, %r9
	xorq	%r15, %r9
	xorq	%r12, %r11
	xorq	%rcx, %rdi
	movq	%rdi, 112(%rsp)
	xorq	%rax, %rdx
	movq	%rdx, 88(%rsp)
	movq	56(%rsp), %rax
	rolq	$10, %rax
	movq	64(%rsp), %rsi
	rolq	$15, %rsi
	rolq	$36, %r14
	movq	%r14, 32(%rsp)
	movq	120(%rsp), %rcx
	rolq	$27, %rcx
	movq	%rcx, 120(%rsp)
	movq	128(%rsp), %rdi
	rolq	$56, %rdi
	movq	%rdi, 128(%rsp)
	notq	%r14
	andq	%rax, %r14
	movq	%rax, %rdx
	notq	%rdx
	andq	%rsi, %rdx
	movq	%rdi, %rbx
	notq	%rbx
	andq	%rcx, %rbx
	xorq	%rsi, %rbx
	notq	%rsi
	andq	%rdi, %rsi
	xorq	%rax, %rsi
	movq	%rsi, 64(%rsp)
	movq	(%rsp), %r13
	rolq	%r13
	rolq	$6, %r8
	movq	160(%rsp), %rcx
	rolq	$8, %rcx
	movq	144(%rsp), %rsi
	rolq	$25, %rsi
	movq	208(%rsp), %rax
	rolq	$18, %rax
	movq	%r8, %r15
	notq	%r15
	andq	%rsi, %r15
	movq	%rcx, %r12
	notq	%r12
	andq	%rax, %r12
	xorq	%rsi, %r12
	notq	%rsi
	andq	%rcx, %rsi
	movq	%rax, %rbp
	notq	%rbp
	movq	%r13, %rdi
	movq	176(%rsp), %r13
	andq	%rdi, %rbp
	xorq	%rcx, %rbp
	xorq	%rdi, %r15
	xorq	%r8, %rsi
	movq	%rsi, 56(%rsp)
	notq	%rdi
	andq	%r8, %rdi
	xorq	%rax, %rdi
	movq	%rdi, (%rsp)
	movq	120(%rsp), %rsi
	xorq	%rsi, %r14
	movq	32(%rsp), %rax
	xorq	%rax, %rdx
	notq	%rsi
	andq	%rax, %rsi
	movq	216(%rsp), %rcx
	xorq	128(%rsp), %rsi
	leaq	.Lanon.590f69a993f0a44395864b73a406d149.3(%rip), %r8
	movq	16(%rsp), %rax
	xorq	(%rcx,%r8), %rax
	movq	24(%rsp), %rdi
	xorq	184(%rsp), %rdi
	movq	%rdi, 24(%rsp)
	xorq	136(%rsp), %rax
	movq	%rax, 16(%rsp)
	addq	$8, %rcx
	cmpq	$192, %rcx
	jne	.LBB7_1
	movq	168(%rsp), %rcx
	movq	48(%rsp), %r8
	movq	%r8, 40(%rcx)
	movq	104(%rsp), %r8
	movq	%r8, 8(%rcx)
	movq	%r10, 48(%rcx)
	movq	96(%rsp), %r8
	movq	%r8, 16(%rcx)
	movq	40(%rsp), %r8
	movq	%r8, 24(%rcx)
	movq	8(%rsp), %r8
	movq	%r8, 32(%rcx)
	movq	16(%rsp), %r8
	movq	%r8, (%rcx)
	movq	%r13, 160(%rcx)
	movq	%r12, 96(%rcx)
	movq	64(%rsp), %r8
	movq	%r8, 136(%rcx)
	movq	72(%rsp), %rax
	movq	%rax, 176(%rcx)
	movq	%rbp, 104(%rcx)
	movq	%rbx, 144(%rcx)
	movq	88(%rsp), %rax
	movq	%rax, 184(%rcx)
	movq	(%rsp), %rax
	movq	%rax, 112(%rcx)
	movq	%rsi, 152(%rcx)
	movq	24(%rsp), %rsi
	movq	%rsi, 192(%rcx)
	movq	%r15, 80(%rcx)
	movq	56(%rsp), %rax
	movq	%rax, 88(%rcx)
	movq	%rdx, 128(%rcx)
	movq	80(%rsp), %rax
	movq	%rax, 168(%rcx)
	movq	%r14, 120(%rcx)
	movq	%r9, 56(%rcx)
	movq	%r11, 64(%rcx)
	movq	112(%rsp), %rax
	movq	%rax, 72(%rcx)
	addq	$224, %rsp
	.cfi_def_cfa_offset 56
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%r12
	.cfi_def_cfa_offset 40
	popq	%r13
	.cfi_def_cfa_offset 32
	popq	%r14
	.cfi_def_cfa_offset 24
	popq	%r15
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	retq
.Lfunc_end7:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f, .Lfunc_end7-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	.cfi_endproc

	.type	.Lanon.590f69a993f0a44395864b73a406d149.1,@object
	.section	.rodata.cst8,"aM",@progbits,8
.Lanon.590f69a993f0a44395864b73a406d149.1:
	.ascii	"VRF_LEAF"
	.size	.Lanon.590f69a993f0a44395864b73a406d149.1, 8

	.type	.Lanon.590f69a993f0a44395864b73a406d149.3,@object
	.section	.rodata..Lanon.590f69a993f0a44395864b73a406d149.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.590f69a993f0a44395864b73a406d149.3:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.590f69a993f0a44395864b73a406d149.3, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
