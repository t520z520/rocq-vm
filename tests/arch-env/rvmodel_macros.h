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
  li _R2, UART0_BASE_ADDRESS;                         \
1:                                                    \
  lbu _R1, 0(_STR_PTR);                               \
  beqz _R1, 2f;                                       \
  sb _R1, 0(_R2);                                     \
  addi _STR_PTR, _STR_PTR, 1;                         \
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

#define RVMODEL_MTIMECMP_ADDRESS     0x02004000
#define RVMODEL_MTIME_ADDRESS        0x0200BFF8
#define RVMODEL_MSIP_ADDRESS         (CLINT_BASE_ADDRESS + 0x0)

#define RVMODEL_INTERRUPT_LATENCY    1
#define RVMODEL_TIMER_INT_SOON_DELAY 5000

#define RVMODEL_SET_MEXT_INT(_R1, _R2)
#define RVMODEL_CLR_MEXT_INT(_R1, _R2)
#define RVMODEL_SET_SEXT_INT(_R1, _R2)
#define RVMODEL_CLR_SEXT_INT(_R1, _R2)
#define RVMODEL_SET_SSW_INT(_R1, _R2)
#define RVMODEL_CLR_SSW_INT(_R1, _R2)

#endif
