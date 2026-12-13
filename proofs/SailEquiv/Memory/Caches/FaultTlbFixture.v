From Stdlib Require Import List ZArith.
From stdpp Require Import base gmap sets bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := qemu_virt_config 1%nat 0x400000.
Local Definition pc : word64 := Z_to_bv 64 0x1ffffe.
Local Definition leaf : word64 := Z_to_bv 64 (0x80200 * 1024 + 0x49).
Local Definition table : word64 := Z_to_bv 64 (0x80001 * 1024 + 0x21).
Local Definition ram :=
  fmem_write_bytes
    (fmem_write_bytes
      (fmem_write_bytes (fmem_create 0x80000000 0x400000)
        0x80000000 (word_to_le_bytes W8 table))
      0x80001000 (word_to_le_bytes W8 leaf))
    0x803ffffe [Z_to_bv 8 0x13; Z_to_bv 8 0].
Local Definition sys0 :=
  init_exec_sys_state board pc (fmem_create 0x1000 0x1000) ram (fmem_create 0 0) 0.
Local Definition write_setting (cs : CsrState) (addr value : Z) :=
  default cs (csr_write cs PrivM (Z_to_bv 12 addr) (Z_to_bv 64 value)).
Local Definition cs :=
  write_setting (write_setting (write_setting init_csr_state 0x3B0 0x20100000)
    0x3A0 0x0F) 0x180 0x8000300000080000.
Local Definition h :=
  let hc := init_hart_state pc (Z_to_bv 64 0) 0%nat in
  mkHartState PrivS pc (hart_xregs hc) (hart_fregs hc) cs None false [] ∅ ∅.
Local Definition sys :=
  mkExecSysState (<[0%nat := h]> (esys_harts sys0))
    (esys_rom sys0) ram (esys_clint sys0) (esys_plic sys0)
    (esys_uart sys0) (esys_blk sys0) (esys_disk sys0).
Local Definition observe_fault :=
  match esys_harts (exec_hart_step board 0%nat sys) !! 0%nat with
  | None => None
  | Some ht =>
      Some (bv_unsigned (csr_mcause (hart_csr ht)),
        bv_unsigned (csr_mtval (hart_csr ht)),
        existsb (fun e => tlb_entry_matches_va e (Z_to_bv 16 3) pc)
          (elements (hart_tlb ht)))
  end.

Example runner_second_half_fetch_fault_keeps_first_page_translation :
  observe_fault = Some (12, 0x200000, true).
Proof. vm_compute. reflexivity. Qed.
