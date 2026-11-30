/* UART-based riscv-tests environment for rocq-vm (NO HTIF).
   Outputs "PASS\n" or "FAIL:<hex>\n" to QEMU virt NS16550A UART0 (0x10000000)
   and halts via WFI. */

#ifndef _ROCQ_VM_RISCV_TEST_H
#define _ROCQ_VM_RISCV_TEST_H

#define UART0_BASE 0x10000000

#define TESTNUM gp

#define MSTATUS_FS   0x00006000
#define MSTATUS_MPP  0x00001800
#define MSTATUS_MPIE 0x00000080

#define CAUSE_MISALIGNED_FETCH    0x0
#define CAUSE_FETCH_ACCESS        0x1
#define CAUSE_ILLEGAL_INSTRUCTION 0x2
#define CAUSE_BREAKPOINT          0x3
#define CAUSE_MISALIGNED_LOAD     0x4
#define CAUSE_LOAD_ACCESS         0x5
#define CAUSE_MISALIGNED_STORE    0x6
#define CAUSE_STORE_ACCESS        0x7
#define CAUSE_USER_ECALL          0x8
#define CAUSE_SUPERVISOR_ECALL    0x9
#define CAUSE_MACHINE_ECALL       0xb
#define CAUSE_FETCH_PAGE_FAULT    0xc
#define CAUSE_LOAD_PAGE_FAULT     0xd
#define CAUSE_STORE_PAGE_FAULT    0xf

#define CSR_FFLAGS   0x001
#define CSR_FRM      0x002
#define CSR_FCSR     0x003
#define CSR_SSTATUS  0x100
#define CSR_SIE      0x104
#define CSR_STVEC    0x105
#define CSR_SCOUNTEREN 0x106
#define CSR_SSCRATCH 0x140
#define CSR_SEPC     0x141
#define CSR_SCAUSE   0x142
#define CSR_STVAL    0x143
#define CSR_SIP      0x144
#define CSR_SATP     0x180
#define CSR_MSTATUS  0x300
#define CSR_MISA     0x301
#define CSR_MEDELEG  0x302
#define CSR_MIDELEG  0x303
#define CSR_MIE      0x304
#define CSR_MTVEC    0x305
#define CSR_MCOUNTEREN 0x306
#define CSR_MSCRATCH 0x340
#define CSR_MEPC     0x341
#define CSR_MCAUSE   0x342
#define CSR_MTVAL    0x343
#define CSR_MIP      0x344
#define CSR_PMPCFG0  0x3a0
#define CSR_PMPADDR0 0x3b0
#define CSR_MCYCLE   0xb00
#define CSR_MINSTRET 0xb02
#define CSR_CYCLE    0xc00
#define CSR_TIME     0xc01
#define CSR_INSTRET  0xc02

#define __riscv_xlen 64

#define RVTEST_RV64U                                                    \
  .macro init;                                                          \
  .endm

#define RVTEST_RV64UF                                                   \
  .macro init;                                                          \
    li a0, MSTATUS_FS;                                                  \
    csrs mstatus, a0;                                                   \
    csrwi fcsr, 0;                                                      \
  .endm

#define RVTEST_RV64M                                                    \
  .macro init;                                                          \
  .endm

#define RVTEST_RV64S                                                    \
  .macro init;                                                          \
    /* Allow S-mode full physical access via PMP0 NAPOT all-memory */   \
    li t0, -1;                                                          \
    csrw pmpaddr0, t0;                                                  \
    li t0, 0x1f; /* NAPOT | R | W | X */                                \
    csrw pmpcfg0, t0;                                                   \
    /* Delegate standard exceptions to S-mode */                        \
    li t0, 0xb3ff;                                                      \
    csrw medeleg, t0;                                                   \
    /* Drop to S-mode via mret */                                       \
    li t0, MSTATUS_MPP;                                                 \
    csrc mstatus, t0;                                                   \
    li t0, (1 << 11); /* MPP = S */                                     \
    csrs mstatus, t0;                                                   \
    la t0, 1f;                                                          \
    csrw mepc, t0;                                                      \
    mret;                                                               \
  1:                                                                    \
  .endm

#define RVTEST_CODE_BEGIN                                               \
        .section .text.init;                                            \
        .align  6;                                                      \
        .globl _start;                                                  \
_start:                                                                 \
        /* Disable interrupts */                                        \
        csrw mie, zero;                                                 \
        /* Install default M-mode trap handler */                       \
        la t0, _uart_trap_vector;                                       \
        csrw mtvec, t0;                                                 \
        /* Configure PMP0 full-memory NAPOT RWX */                      \
        li t0, -1;                                                      \
        csrw pmpaddr0, t0;                                              \
        li t0, 0x1f;                                                    \
        csrw pmpcfg0, t0;                                               \
        init;                                                           \
        j _test_entry;                                                  \
                                                                        \
        .align 2;                                                       \
_uart_trap_vector:                                                      \
        /* Check if ECALL from test harness (PASS/FAIL) */              \
        csrr t0, mcause;                                                \
        li t1, CAUSE_MACHINE_ECALL;                                     \
        beq t0, t1, _uart_ecall;                                        \
        li t1, CAUSE_SUPERVISOR_ECALL;                                  \
        beq t0, t1, _uart_ecall;                                        \
        li t1, CAUSE_USER_ECALL;                                        \
        beq t0, t1, _uart_ecall;                                        \
        /* Unexpected trap -> fail with mcause */                       \
        mv TESTNUM, t0;                                                 \
        j _uart_fail;                                                   \
_uart_ecall:                                                            \
        li t1, 1;                                                       \
        beq TESTNUM, t1, _uart_pass;                                    \
        j _uart_fail;                                                   \
                                                                        \
_uart_pass:                                                             \
        li t0, UART0_BASE;                                              \
        li t1, 'P'; sb t1, 0(t0);                                       \
        li t1, 'A'; sb t1, 0(t0);                                       \
        li t1, 'S'; sb t1, 0(t0);                                       \
        li t1, 'S'; sb t1, 0(t0);                                       \
        li t1, '\n'; sb t1, 0(t0);                                      \
1:      wfi;                                                            \
        j 1b;                                                           \
                                                                        \
_uart_fail:                                                             \
        li t0, UART0_BASE;                                              \
        li t1, 'F'; sb t1, 0(t0);                                       \
        li t1, 'A'; sb t1, 0(t0);                                       \
        li t1, 'I'; sb t1, 0(t0);                                       \
        li t1, 'L'; sb t1, 0(t0);                                       \
        li t1, ':'; sb t1, 0(t0);                                       \
        /* Print low 8 bits of TESTNUM as 2 hex digits */               \
        srli t2, TESTNUM, 4;                                            \
        andi t2, t2, 0xf;                                               \
        li t3, 10;                                                      \
        blt t2, t3, 2f;                                                 \
        addi t2, t2, ('A' - 10 - '0');                                  \
2:      addi t2, t2, '0';                                               \
        sb t2, 0(t0);                                                   \
        andi t2, TESTNUM, 0xf;                                          \
        blt t2, t3, 3f;                                                 \
        addi t2, t2, ('A' - 10 - '0');                                  \
3:      addi t2, t2, '0';                                               \
        sb t2, 0(t0);                                                   \
        li t1, '\n'; sb t1, 0(t0);                                      \
4:      wfi;                                                            \
        j 4b;                                                           \
                                                                        \
_test_entry:

#define RVTEST_PASS                                                     \
        fence;                                                          \
        li TESTNUM, 1;                                                  \
        ecall

#define RVTEST_FAIL                                                     \
        fence;                                                          \
1:      beqz TESTNUM, 1b;                                               \
        sll TESTNUM, TESTNUM, 1;                                        \
        or TESTNUM, TESTNUM, 1;                                         \
        ecall

#define RVTEST_CODE_END                                                 \
        unimp

#define RVTEST_DATA_BEGIN                                               \
        .pushsection .tohost,"aw",@progbits;                            \
        .align 6; .global tohost; tohost: .dword 0;                     \
        .align 6; .global fromhost; fromhost: .dword 0;                 \
        .popsection;                                                    \
        .align 4; .global begin_signature; begin_signature:

#define RVTEST_DATA_END                                                 \
        .align 4; .global end_signature; end_signature:

#define EXTRA_DATA

#endif
