/* UART-based rvmodel_macros.h for riscv-arch-test on rocq-vm (NO HTIF).
   Outputs "PASS\n" or "FAIL\n" to QEMU virt NS16550A UART0 (0x10000000)
   and halts via WFI. */

#ifndef _RVMODEL_MACROS_H
#define _RVMODEL_MACROS_H

#define CLINT_BASE_ADDRESS 0x02000000
#define UART0_BASE_ADDRESS 0x10000000

#define RVMODEL_DATA_SECTION \
        .pushsection .tohost,"aw",@progbits;                \
        .balign 8; .global tohost; tohost: .dword 0;         \
        .balign 8; .global fromhost; fromhost: .dword 0;     \
        .popsection

#define STANDARD_SM_SUPPORTED

#define RVMODEL_IO_INIT(_R1, _R2, _R3)

#define RVMODEL_IO_WRITE_STR(_R1, _R2, _R3, _STR_PTR) \
  la _R1, _STR_PTR;                                   \
  li _R2, UART0_BASE_ADDRESS;                         \
1:                                                    \
  lbu _R3, 0(_R1);                                    \
  beqz _R3, 2f;                                       \
  sb _R3, 0(_R2);                                     \
  addi _R1, _R1, 1;                                   \
  j 1b;                                               \
2:

#define RVMODEL_HALT_PASS                             \
  li t0, UART0_BASE_ADDRESS;                          \
  li t1, 'P'; sb t1, 0(t0);                           \
  li t1, 'A'; sb t1, 0(t0);                           \
  li t1, 'S'; sb t1, 0(t0);                           \
  li t1, 'S'; sb t1, 0(t0);                           \
  li t1, '\n'; sb t1, 0(t0);                          \
1:                                                    \
  wfi;                                                \
  j 1b;

#define RVMODEL_HALT_FAIL                             \
  li t0, UART0_BASE_ADDRESS;                          \
  li t1, 'F'; sb t1, 0(t0);                           \
  li t1, 'A'; sb t1, 0(t0);                           \
  li t1, 'I'; sb t1, 0(t0);                           \
  li t1, 'L'; sb t1, 0(t0);                           \
  li t1, '\n'; sb t1, 0(t0);                          \
1:                                                    \
  wfi;                                                \
  j 1b;

#define RVMODEL_ACCESS_FAULT_ADDRESS 0x00000000

#define RVMODEL_MTIME_ADDRESS        (CLINT_BASE_ADDRESS + 0xBFF8)
#define RVMODEL_MTIMECMP_ADDRESS     (CLINT_BASE_ADDRESS + 0x4000)

#define RVMODEL_SET_MSW_INT                           \
  li t0, CLINT_BASE_ADDRESS;                          \
  li t1, 1;                                           \
  sw t1, 0(t0);

#define RVMODEL_CLEAR_MSW_INT                         \
  li t0, CLINT_BASE_ADDRESS;                          \
  sw zero, 0(t0);

#define RVMODEL_CLEAR_MTIMER_INT                      \
  li t0, RVMODEL_MTIMECMP_ADDRESS;                    \
  li t1, -1;                                          \
  sd t1, 0(t0);

#define RVMODEL_CLEAR_MEXT_INT
#define RVMODEL_SET_SSW_INT
#define RVMODEL_CLEAR_SSW_INT
#define RVMODEL_SET_SEXT_INT
#define RVMODEL_CLEAR_SEXT_INT

#endif
