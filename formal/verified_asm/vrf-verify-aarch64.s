	.file	"vrf_verify_asm.332e743eb10de5c0-cgu.0"
	.section	.text.memcmp,"ax",@progbits
	.globl	memcmp
	.p2align	2
	.type	memcmp,@function
memcmp:
.Lfunc_begin0:
	.cfi_startproc
	cbz	x2, .LBB0_3
.LBB0_1:
	ldrb	w8, [x0], #1
	ldrb	w9, [x1], #1
	subs	w8, w8, w9
	b.ne	.LBB0_4
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB0_1
.LBB0_3:
	mov	w8, wzr
.LBB0_4:
	mov	w0, w8
	ret
.Lfunc_end0:
	.size	memcmp, .Lfunc_end0-memcmp
	.cfi_endproc

	.section	.text.memcpy,"ax",@progbits
	.globl	memcpy
	.p2align	2
	.type	memcpy,@function
memcpy:
.Lfunc_begin1:
	.cfi_startproc
	cbz	x2, .LBB1_3
	mov	x8, x0
.LBB1_2:
	ldrb	w9, [x1], #1
	strb	w9, [x8], #1
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB1_2
.LBB1_3:
	ret
.Lfunc_end1:
	.size	memcpy, .Lfunc_end1-memcpy
	.cfi_endproc

	.section	.text.memset,"ax",@progbits
	.globl	memset
	.p2align	2
	.type	memset,@function
memset:
.Lfunc_begin2:
	.cfi_startproc
	cbz	x2, .LBB2_3
	mov	x8, x0
.LBB2_2:
	strb	w1, [x8], #1
	//APP
	//NO_APP
	subs	x2, x2, #1
	b.ne	.LBB2_2
.LBB2_3:
	ret
.Lfunc_end2:
	.size	memset, .Lfunc_end2-memset
	.cfi_endproc

	.section	.text.vrf_verify,"ax",@progbits
	.globl	vrf_verify
	.p2align	2
	.type	vrf_verify,@function
vrf_verify:
.Lfunc_begin3:
	.cfi_startproc
	cbz	x1, .LBB3_9
	cbz	x0, .LBB3_10
	cmp	x1, #40
	b.ne	.LBB3_9
	cbz	x4, .LBB3_11
	cbz	x3, .LBB3_12
	cmp	x4, #1320
	b.ne	.LBB3_11
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x30, x2, [sp, #128]
	stp	x24, x23, [sp, #144]
	stp	x22, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w30, -64
	adrp	x8, .Lanon.6d6c712f80b1f68e733e25162ec49320.1
	add	x8, x8, :lo12:.Lanon.6d6c712f80b1f68e733e25162ec49320.1
	mov	w9, #8
	mov	x19, x2
	mov	x20, x0
	stp	x8, x9, [sp, #40]
	mov	w21, #40
	add	x8, sp, #136
	add	x0, sp, #40
	add	x2, sp, #88
	mov	w1, #3
	stp	x3, x21, [sp, #56]
	stp	x8, x9, [sp, #72]
	add	x22, x3, #40
	stp	xzr, xzr, [sp, #112]
	stp	xzr, xzr, [sp, #96]
	str	xzr, [sp, #88]
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	mov	x0, sp
	add	x1, sp, #88
	mov	w2, #40
	mov	x23, sp
	bl	memcpy
	mov	w24, #1280
.LBB3_7:
	tst	x19, #0x1
	add	x0, sp, #88
	add	x2, sp, #40
	csel	x8, x23, x22, eq
	mov	w1, #2
	stp	xzr, xzr, [sp, #64]
	stp	x8, x21, [sp, #88]
	csel	x8, x22, x23, eq
	lsr	x19, x19, #1
	stp	x8, x21, [sp, #104]
	stp	xzr, xzr, [sp, #48]
	str	xzr, [sp, #40]
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	mov	x0, sp
	add	x1, sp, #40
	mov	w2, #40
	bl	memcpy
	subs	x24, x24, #40
	add	x22, x22, #40
	b.ne	.LBB3_7
	mov	x0, sp
	mov	x1, x20
	mov	w2, #40
	bl	memcmp
	ldp	x20, x19, [sp, #176]
	cmp	w0, #0
	ldp	x22, x21, [sp, #160]
	cset	w0, ne
	ldp	x24, x23, [sp, #144]
	ldr	x30, [sp, #128]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w30
	ret
.LBB3_9:
	mov	w0, #3
	ret
.LBB3_10:
	mov	w0, #2
	ret
.LBB3_11:
	mov	w0, #5
	ret
.LBB3_12:
	mov	w0, #4
	ret
.Lfunc_end3:
	.size	vrf_verify, .Lfunc_end3-vrf_verify
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256:
.Lfunc_begin4:
	.cfi_startproc
	sub	sp, sp, #400
	.cfi_def_cfa_offset 400
	str	x29, [sp, #352]
	stp	x30, x21, [sp, #368]
	stp	x20, x19, [sp, #384]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	.cfi_offset w29, -48
	mov	x19, x2
	mov	x21, x1
	mov	x20, x0
	add	x0, sp, #8
	mov	w1, wzr
	mov	w2, #344
	bl	memset
	ldp	x1, x2, [x20]
	add	x0, sp, #8
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	ldp	x1, x2, [x20, #16]
	add	x0, sp, #8
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	cmp	x21, #2
	b.eq	.LBB4_2
	ldp	x1, x2, [x20, #32]
	add	x0, sp, #8
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
.LBB4_2:
	add	x0, sp, #8
	mov	x1, x19
	bl	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake
	ldp	x20, x19, [sp, #384]
	ldr	x29, [sp, #352]
	ldp	x30, x21, [sp, #368]
	add	sp, sp, #400
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end4:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256, .Lfunc_end4-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8shake256
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,"ax",@progbits
	.p2align	2
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update:
.Lfunc_begin5:
	.cfi_startproc
	ldr	x8, [x0, #336]
	mov	w9, #135
	cmp	x2, #0
	ccmp	x8, x9, #2, ne
	b.hi	.LBB5_10
	stp	x30, x25, [sp, #-64]!
	.cfi_def_cfa_offset 64
	stp	x24, x23, [sp, #16]
	stp	x22, x21, [sp, #32]
	stp	x20, x19, [sp, #48]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w30, -64
	mov	x19, x2
	mov	x20, x0
	mov	x21, x1
	mov	x9, xzr
	add	x23, x0, #200
	mov	w24, #136
	b	.LBB5_3
.LBB5_2:
	cmp	x25, x19
	mov	x9, x25
	b.hs	.LBB5_9
.LBB5_3:
	sub	x10, x24, x8
	sub	x11, x19, x9
	cmp	x10, x11
	csel	x22, x10, x11, lo
	adds	x25, x22, x9
	cset	w10, hs
	cmp	x25, x19
	csinc	w10, w10, wzr, ls
	tbz	w10, #0, .LBB5_5
	add	x8, x22, x8
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB5_2
	b	.LBB5_6
.LBB5_5:
	add	x0, x23, x8
	add	x1, x21, x9
	mov	x2, x22
	bl	memcpy
	ldr	x8, [x20, #336]
	add	x8, x8, x22
	cmp	x8, #136
	str	x8, [x20, #336]
	b.lo	.LBB5_2
.LBB5_6:
	mov	x8, xzr
.LBB5_7:
	add	x9, x20, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB5_7
	mov	x0, x20
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	mov	x8, xzr
	str	xzr, [x20, #336]
	b	.LBB5_2
.LBB5_9:
	ldp	x20, x19, [sp, #48]
	ldp	x22, x21, [sp, #32]
	ldp	x24, x23, [sp, #16]
	ldp	x30, x25, [sp], #64
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w30
.LBB5_10:
	ret
.Lfunc_end5:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update, .Lfunc_end5-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher6update
	.cfi_endproc

	.section	.text._RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake,"ax",@progbits
	.p2align	2
	.type	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake,@function
_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake:
.Lfunc_begin6:
	.cfi_startproc
	stp	x30, x21, [sp, #-32]!
	.cfi_def_cfa_offset 32
	stp	x20, x19, [sp, #16]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w30, -32
	ldr	x9, [x0, #336]
	mov	w8, #135
	mov	x19, x1
	mov	x20, x0
	mov	w1, wzr
	cmp	x9, #135
	csel	x8, x9, x8, lo
	mov	w9, #136
	add	x21, x0, x8
	sub	x2, x9, x8
	add	x0, x21, #200
	bl	memset
	ldrb	w9, [x21, #200]
	mov	x8, xzr
	eor	w9, w9, #0x1f
	strb	w9, [x21, #200]
	ldrb	w9, [x20, #335]
	eor	w9, w9, #0x80
	strb	w9, [x20, #335]
.LBB6_1:
	add	x9, x20, x8
	add	x8, x8, #8
	ldr	x10, [x9, #200]
	ldr	x11, [x9]
	cmp	x8, #136
	eor	x10, x10, x11
	str	x10, [x9]
	b.ne	.LBB6_1
	mov	x0, x20
	bl	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	ldp	x8, x9, [x20]
	lsr	x10, x8, #8
	lsr	x11, x8, #16
	lsr	x12, x8, #24
	strb	w8, [x19]
	strb	w10, [x19, #1]
	lsr	x10, x8, #32
	strb	w11, [x19, #2]
	lsr	x11, x8, #40
	strb	w12, [x19, #3]
	lsr	x12, x8, #48
	lsr	x8, x8, #56
	strb	w10, [x19, #4]
	lsr	x10, x9, #16
	strb	w8, [x19, #7]
	lsr	x8, x9, #8
	strb	w11, [x19, #5]
	lsr	x11, x9, #24
	strb	w8, [x19, #9]
	lsr	x8, x9, #32
	strb	w9, [x19, #8]
	strb	w8, [x19, #12]
	lsr	x8, x9, #56
	strb	w10, [x19, #10]
	lsr	x10, x9, #40
	strb	w11, [x19, #11]
	lsr	x11, x9, #48
	strb	w8, [x19, #15]
	ldp	x9, x8, [x20, #16]
	strb	w12, [x19, #6]
	strb	w10, [x19, #13]
	strb	w11, [x19, #14]
	lsr	x10, x9, #8
	lsr	x11, x9, #16
	lsr	x12, x9, #24
	strb	w9, [x19, #16]
	strb	w10, [x19, #17]
	lsr	x10, x9, #32
	strb	w11, [x19, #18]
	lsr	x11, x9, #40
	strb	w12, [x19, #19]
	lsr	x12, x9, #48
	lsr	x9, x9, #56
	strb	w10, [x19, #20]
	lsr	x10, x8, #16
	strb	w9, [x19, #23]
	lsr	x9, x8, #8
	strb	w11, [x19, #21]
	lsr	x11, x8, #24
	strb	w9, [x19, #25]
	lsr	x9, x8, #32
	strb	w8, [x19, #24]
	strb	w10, [x19, #26]
	lsr	x10, x8, #40
	strb	w11, [x19, #27]
	lsr	x11, x8, #48
	lsr	x8, x8, #56
	strb	w9, [x19, #28]
	ldr	x9, [x20, #32]
	strb	w8, [x19, #31]
	lsr	x8, x9, #8
	strb	w10, [x19, #29]
	lsr	x10, x9, #16
	strb	w11, [x19, #30]
	lsr	x11, x9, #24
	strb	w8, [x19, #33]
	lsr	x8, x9, #32
	strb	w10, [x19, #34]
	lsr	x10, x9, #40
	strb	w11, [x19, #35]
	lsr	x11, x9, #48
	strb	w8, [x19, #36]
	lsr	x8, x9, #56
	strb	w12, [x19, #22]
	strb	w9, [x19, #32]
	strb	w10, [x19, #37]
	strb	w11, [x19, #38]
	strb	w8, [x19, #39]
	ldp	x20, x19, [sp, #16]
	ldp	x30, x21, [sp], #32
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w30
	ret
.Lfunc_end6:
	.size	_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake, .Lfunc_end6-_RNvMNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalarNtB2_6Hasher14finalize_shake
	.cfi_endproc

	.section	.text._RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,"ax",@progbits
	.p2align	2
	.type	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f,@function
_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f:
.Lfunc_begin7:
	.cfi_startproc
	sub	sp, sp, #192
	.cfi_def_cfa_offset 192
	stp	x29, x30, [sp, #96]
	stp	x28, x27, [sp, #112]
	stp	x26, x25, [sp, #128]
	stp	x24, x23, [sp, #144]
	stp	x22, x21, [sp, #160]
	stp	x20, x19, [sp, #176]
	.cfi_offset w19, -8
	.cfi_offset w20, -16
	.cfi_offset w21, -24
	.cfi_offset w22, -32
	.cfi_offset w23, -40
	.cfi_offset w24, -48
	.cfi_offset w25, -56
	.cfi_offset w26, -64
	.cfi_offset w27, -72
	.cfi_offset w28, -80
	.cfi_offset w30, -88
	.cfi_offset w29, -96
	ldp	x9, x6, [x0, #112]
	mov	x8, xzr
	ldp	x10, x28, [x0, #96]
	ldr	x11, [x0, #192]
	ldp	x26, x2, [x0, #80]
	ldr	x4, [x0, #32]
	str	x9, [sp, #88]
	ldp	x14, x9, [x0, #56]
	str	x0, [sp]
	ldp	x21, x7, [x0, #160]
	ldp	x20, x5, [x0, #128]
	stp	x10, x9, [sp, #72]
	ldr	x10, [x0, #72]
	ldp	x23, x12, [x0, #176]
	ldp	x18, x19, [x0, #144]
	ldp	x27, x30, [x0]
	ldp	x29, x17, [x0, #40]
	ldp	x9, x3, [x0, #16]
	stp	x10, x9, [sp, #56]
.LBB7_1:
	mov	x25, x28
	mov	x16, x29
	eor	x28, x29, x27
	eor	x29, x26, x6
	mov	x15, x6
	mov	x6, x30
	eor	x30, x17, x30
	eor	x9, x2, x20
	ldr	x10, [sp, #88]
	mov	x24, x18
	ldp	x18, x1, [sp, #72]
	mov	x22, x20
	mov	x20, x17
	eor	x28, x28, x29
	ldp	x13, x17, [sp, #56]
	eor	x9, x30, x9
	eor	x29, x10, x19
	eor	x30, x11, x4
	eor	x10, x18, x5
	eor	x29, x29, x30
	eor	x9, x9, x7
	stp	x12, x11, [sp, #8]
	eor	x0, x23, x17
	eor	x30, x12, x3
	eor	x28, x28, x21
	eor	x10, x10, x0
	eor	x0, x29, x13
	eor	x29, x25, x24
	eor	x11, x0, x9, ror #63
	eor	x12, x10, x14
	eor	x10, x29, x30
	mov	x29, x13
	eor	x30, x10, x1
	eor	x13, x28, x12, ror #63
	eor	x10, x11, x16
	eor	x9, x9, x30, ror #63
	eor	x16, x11, x26
	str	x10, [sp, #24]
	eor	x10, x11, x15
	eor	x6, x13, x6
	str	x10, [sp, #48]
	mov	x10, x8
	eor	x8, x13, x20
	eor	x20, x13, x2
	eor	x26, x13, x22
	eor	x13, x13, x7
	str	x13, [sp, #40]
	eor	x13, x9, x17
	eor	x12, x12, x0, ror #63
	str	x13, [sp, #32]
	eor	x13, x9, x14
	ldr	x14, [sp, #8]
	eor	x17, x9, x18
	eor	x22, x9, x5
	eor	x9, x9, x23
	eor	x0, x12, x3
	eor	x18, x30, x28, ror #63
	eor	x23, x12, x1
	eor	x28, x12, x25
	eor	x1, x12, x24
	eor	x12, x12, x14
	ldr	x14, [sp, #88]
	eor	x27, x11, x27
	eor	x11, x11, x21
	eor	x5, x18, x19
	eor	x2, x18, x4
	eor	x3, x18, x29
	eor	x21, x18, x14
	ldr	x14, [sp, #16]
	ror	x7, x20, #54
	ror	x20, x26, #19
	ror	x24, x2, #37
	ror	x0, x0, #36
	eor	x19, x18, x14
	ror	x18, x13, #58
	ror	x13, x1, #43
	ror	x26, x19, #50
	ror	x19, x12, #8
	ror	x12, x17, #21
	ror	x17, x8, #20
	mov	x8, x10
	ror	x9, x9, #3
	bic	x2, x26, x13
	bic	x14, x13, x12
	ror	x16, x16, #61
	bic	x25, x12, x17
	eor	x10, x2, x12
	bic	x12, x27, x26
	ror	x1, x3, #44
	eor	x3, x12, x13
	bic	x12, x17, x27
	bic	x13, x0, x9
	eor	x4, x12, x26
	bic	x12, x9, x20
	eor	x30, x14, x17
	eor	x13, x13, x20
	eor	x14, x12, x16
	bic	x12, x16, x1
	ror	x11, x11, #46
	str	x13, [sp, #80]
	bic	x13, x20, x16
	ror	x16, x5, #56
	eor	x29, x12, x0
	bic	x12, x1, x0
	ror	x5, x28, #39
	ror	x15, x6, #63
	eor	x9, x12, x9
	eor	x17, x13, x1
	ror	x21, x21, #25
	stp	x9, x10, [sp, #56]
	bic	x9, x11, x16
	bic	x13, x15, x11
	eor	x9, x9, x5
	bic	x12, x16, x5
	ror	x10, x22, #49
	str	x9, [sp, #72]
	bic	x9, x5, x18
	eor	x28, x13, x16
	eor	x26, x9, x15
	eor	x2, x12, x18
	bic	x9, x18, x15
	bic	x12, x24, x19
	ldp	x13, x15, [sp, #24]
	eor	x9, x9, x11
	eor	x18, x12, x10
	ror	x13, x13, #28
	ldp	x11, x12, [sp, #40]
	str	x9, [sp, #88]
	bic	x9, x19, x10
	bic	x10, x10, x7
	ror	x0, x15, #2
	eor	x5, x9, x7
	bic	x9, x7, x13
	eor	x20, x10, x13
	ror	x11, x11, #62
	ror	x12, x12, #23
	eor	x6, x9, x24
	bic	x9, x13, x24
	adrp	x10, .Lanon.6d6c712f80b1f68e733e25162ec49320.3
	add	x10, x10, :lo12:.Lanon.6d6c712f80b1f68e733e25162ec49320.3
	ldr	x10, [x10, x8]
	ror	x13, x23, #9
	eor	x19, x9, x19
	bic	x9, x11, x12
	add	x8, x8, #8
	eor	x23, x9, x21
	bic	x9, x12, x21
	eor	x10, x10, x27
	bic	x22, x21, x13
	eor	x7, x9, x13
	bic	x9, x13, x0
	bic	x13, x0, x11
	eor	x21, x22, x0
	cmp	x8, #192
	eor	x12, x13, x12
	eor	x11, x9, x11
	eor	x27, x25, x10
	b.ne	.LBB7_1
	ldp	x10, x9, [sp, #64]
	ldr	x8, [sp]
	str	x11, [x8, #192]
	stp	x10, x3, [x8, #16]
	ldp	x11, x10, [sp, #80]
	stp	x4, x29, [x8, #32]
	stp	x27, x30, [x8]
	ldp	x29, x30, [sp, #96]
	stp	x9, x28, [x8, #96]
	ldr	x9, [sp, #56]
	stp	x23, x12, [x8, #176]
	ldp	x24, x23, [sp, #144]
	stp	x18, x19, [x8, #144]
	ldp	x28, x27, [sp, #112]
	stp	x26, x2, [x8, #80]
	ldp	x26, x25, [sp, #128]
	stp	x20, x5, [x8, #128]
	ldp	x20, x19, [sp, #176]
	stp	x21, x7, [x8, #160]
	ldp	x22, x21, [sp, #160]
	stp	x10, x6, [x8, #112]
	stp	x17, x14, [x8, #48]
	stp	x11, x9, [x8, #64]
	add	sp, sp, #192
	.cfi_def_cfa_offset 0
	.cfi_restore w19
	.cfi_restore w20
	.cfi_restore w21
	.cfi_restore w22
	.cfi_restore w23
	.cfi_restore w24
	.cfi_restore w25
	.cfi_restore w26
	.cfi_restore w27
	.cfi_restore w28
	.cfi_restore w30
	.cfi_restore w29
	ret
.Lfunc_end7:
	.size	_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f, .Lfunc_end7-_RNvNtNtCse80uYKbUGwC_12eth_xmss_vrf6keccak6scalar8keccak_f
	.cfi_endproc

	.type	.Lanon.6d6c712f80b1f68e733e25162ec49320.1,@object
	.section	.rodata.cst8,"aM",@progbits,8
.Lanon.6d6c712f80b1f68e733e25162ec49320.1:
	.ascii	"VRF_LEAF"
	.size	.Lanon.6d6c712f80b1f68e733e25162ec49320.1, 8

	.type	.Lanon.6d6c712f80b1f68e733e25162ec49320.3,@object
	.section	.rodata..Lanon.6d6c712f80b1f68e733e25162ec49320.3,"a",@progbits
	.p2align	3, 0x0
.Lanon.6d6c712f80b1f68e733e25162ec49320.3:
	.ascii	"\001\000\000\000\000\000\000\000\202\200\000\000\000\000\000\000\212\200\000\000\000\000\000\200\000\200\000\200\000\000\000\200\213\200\000\000\000\000\000\000\001\000\000\200\000\000\000\000\201\200\000\200\000\000\000\200\t\200\000\000\000\000\000\200\212\000\000\000\000\000\000\000\210\000\000\000\000\000\000\000\t\200\000\200\000\000\000\000\n\000\000\200\000\000\000\000\213\200\000\200\000\000\000\000\213\000\000\000\000\000\000\200\211\200\000\000\000\000\000\200\003\200\000\000\000\000\000\200\002\200\000\000\000\000\000\200\200\000\000\000\000\000\000\200\n\200\000\000\000\000\000\000\n\000\000\200\000\000\000\200\201\200\000\200\000\000\000\200\200\200\000\000\000\000\000\200\001\000\000\200\000\000\000\000\b\200\000\200\000\000\000\200"
	.size	.Lanon.6d6c712f80b1f68e733e25162ec49320.3, 192

	.ident	"rustc version 1.99.1 (58cf8f9c3 2026-10-13)"
	.section	".note.GNU-stack","",@progbits
