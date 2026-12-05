From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import FastMem Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  PCBridge XRegBridge RamReadAdapter InitHartEquiv.

Import ListNotations.
Open Scope Z_scope.

Local Definition entry : word64 := Z_to_bv 64 0x80000000.
Local Definition sig_version : paddr := Z_to_bv 64 0x0C000000.
Local Definition lw_bytes := map (Z_to_bv 8) [0x83; 0xa1; 0; 0].
Local Definition runner_result (board : VirtBoardConfig) :=
  let ram := fmem_write_bytes (fmem_create 0x80000000 0x1000) 0x80000000 lw_bytes in
  let sys := init_exec_sys_state board entry (fmem_create 0x1000 0x1000)
    ram (fmem_create 0 0) 0 in
  let h := write_xreg (init_hart_state entry (Z_to_bv 64 0) 0) (Z_to_bv 5 1) sig_version in
  let sys := mkExecSysState (<[0%nat := h]> (esys_harts sys))
    (esys_rom sys) (esys_ram sys) (esys_clint sys) (esys_plic sys)
    (esys_uart sys) (esys_blk sys) (esys_disk sys) in
  let after := exec_hart_step board 0%nat sys in
  option_map (fun h => (bv_unsigned (hart_pc h),
    bv_unsigned (read_xreg h (Z_to_bv 5 3)))) (esys_harts after !! 0%nat).

Local Definition sig_region : ST.PMA_Region :=
  ST.Build_PMA_Region sig_version (Z_to_bv 64 0x20)
    (ST.Build_PMA ST.IOMemory false false false true true false false
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMONone ST.RsrvNone false false false 0 0) true.
Local Definition ram_region : ST.PMA_Region :=
  ST.Build_PMA_Region entry (Z_to_bv 64 0x1000)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.
Local Definition sail_result :=
  let ram := load_bytes_at entry lw_bytes empty_ram in
  let s := sail_boot_state [sig_region; ram_region] entry (Z_to_bv 64 0) 0 in
  let s := sail_xwrite s (Z_to_bv 5 1) sig_version in
  let handler := with_registers_and_bus (with_plain_ram_reads 0x80000000 0x1000 reject_effects) in
  match run_sail 1024 handler (sail_macro_program 0 false (fun _ => true)) (s,ram) with
  | inl (_, (s', _), _) =>
      Some (bv_unsigned (sail_pc s'), bv_unsigned (sail_xread s' (Z_to_bv 5 3)))
  | inr _ => None
  end.

Example lw_signal_version_current_platform_disagrees :
  sail_result = Some (0x80000004, 0x10001) /\
  runner_result (sail_clint_virt_config 0x1000) = Some (0x80000004, 0).
Proof. vm_compute. split; reflexivity. Qed.

Example lw_signal_version_sail_board_agrees :
  sail_result = Some (0x80000004, 0x10001) /\
  runner_result (sail_rva20s64_board_config 0x1000) = Some (0x80000004, 0x10001).
Proof. vm_compute. split; reflexivity. Qed.

Local Definition sig_platform : paddr := Z_to_bv 64 (sail_sig_base + 4).

Lemma sig_set_clear_and_reject_reserved_bits :
  let reset := init_sail_sig_state in
  let all_set := mkSailSigState true true true true in
  sail_sig_transaction (BusStore sig_platform W4 (Z_to_bv 64 0x80000A0A)) reset =
    (BusOk (Z_to_bv 64 0), all_set) /\
  sail_sig_transaction (BusStore sig_platform W4 (Z_to_bv 64 0xA0A)) all_set =
    (BusOk (Z_to_bv 64 0), reset) /\
  sail_sig_transaction (BusStore sig_platform W4 (Z_to_bv 64 0x80000A0B)) reset =
    (BusFault, reset).
Proof. vm_compute. repeat split. Qed.

Lemma sail_board_version_route size master sys :
  bus_route_step (sail_rva20s64_board_config size) master
    (BusLoad sig_version W4 RData) sys (BusOk (Z_to_bv 64 0x10001)) sys.
Proof.
  destruct sys. eapply Route_SailSig; reflexivity.
Qed.

Lemma sail_exec_version_route size master sys :
  exec_bus_route (sail_rva20s64_board_config size) master
    (BusLoad sig_version W4 RData) sys = (BusOk (Z_to_bv 64 0x10001), sys).
Proof. destruct sys. reflexivity. Qed.
