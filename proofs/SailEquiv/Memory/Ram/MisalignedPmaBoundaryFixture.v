(** * A store crossing the configured upper edge of RAM *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailIrqUpdate
  PCBridge XRegBridge RamReadAdapter RamWriteAdapter InitHartEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition base : Z := 0x80000000.
Local Definition size : Z := 0x80000000.
Local Definition entry : paddr := Z_to_bv 64 base.
Local Definition crossing : paddr := Z_to_bv 64 0xfffffffc.
Local Definition data : word64 := Z_to_bv 64 0x8877665544332211.
Local Definition x1 : reg_id := Z_to_bv 5 1.
Local Definition x2 : reg_id := Z_to_bv 5 2.
Local Definition code : list byte := map (Z_to_bv 8) [0x23; 0xb0; 0x20; 0].

Local Definition ram_region : ST.PMA_Region :=
  ST.Build_PMA_Region entry (Z_to_bv 64 size)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.

Local Definition sail_store_at_end_of_ram :=
  let ram := load_bytes_at entry code empty_ram in
  let init := sail_boot_state [ram_region] entry (Z_to_bv 64 0) 0 in
  let s := sail_xwrite (sail_xwrite init x1 crossing) x2 data in
  let adapter := with_registers_and_bus (with_plain_ram_reads base size
    (with_plain_ram_writes base size reject_effects)) in
  match run_sail 1024 adapter (sail_macro_program 0 false (fun _ => true)) (s,ram) with
  | inl (_, (s', ram'), _) => Some
      (bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcause) s'),
       bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mtval) s'),
       bv_unsigned (le_bytes_to_word64 (mem_read_bytes ram' crossing 4)))
  | inr _ => None
  end.

Local Definition runner_init (board : VirtBoardConfig) :=
  let ram := fmem_write_bytes (fmem_create base size) base code in
  let sys := init_exec_sys_state board entry (fmem_create 0x1000 0x1000)
    ram (fmem_create 0 0) 0 in
  let h := init_hart_state entry (Z_to_bv 64 0) 0 in
  let h := write_xreg (write_xreg h x1 crossing) x2 data in
  mkExecSysState (<[0%nat := h]> (esys_harts sys))
    (esys_rom sys) ram (esys_clint sys) (esys_plic sys)
    (esys_uart sys) (esys_blk sys) (esys_disk sys).

Local Definition runner_store_at_end_of_ram (board : VirtBoardConfig) (steps : nat) :=
  let step := exec_hart_step board 0%nat in
  let after := Nat.iter steps step (runner_init board) in
  match esys_harts after !! 0%nat with
  | Some h => Some (bv_unsigned (csr_mcause (hart_csr h)),
       bv_unsigned (csr_mtval (hart_csr h)),
       bv_unsigned (le_bytes_to_word64 (fmem_read_bytes (esys_ram after) 0xfffffffc 4)))
  | None => None
  end.

Example sail_rejects_unsplit_pma_range_before_the_first_chunk :
  sail_store_at_end_of_ram = Some (7, 0xfffffffc, 0).
Proof. vm_compute. reflexivity. Qed.

Example legacy_runner_checks_each_pma_region_after_splitting :
  runner_store_at_end_of_ram (sail_clint_virt_config size) 5 = Some (7, 0x100000000, 0x44332211).
Proof. vm_compute. reflexivity. Qed.

Example sail_board_runner_rejects_the_whole_pma_range :
  runner_store_at_end_of_ram (sail_rva20s64_board_config size) 1 = Some (7, 0xfffffffc, 0).
Proof. vm_compute. reflexivity. Qed.
