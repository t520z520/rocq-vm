(** * Concrete source and generated handler round for CLINT mtimecmp[0] W8 *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition ScalarAccessClintCompareWrite
  BoardMmioTrace ClintEquiv_Profile ClintEquiv_TimerW8 SailIrqUpdate.

Open Scope Z_scope.

Definition scalar_board_mtimecmp0_write_pa : paddr := Z_to_bv 64 0x02004000.

Local Lemma scalar_mtimecmp_store_trace_word (data : word64) :
  mmio_store_word W8 data = data.
Proof.
  unfold mmio_store_word, width_bytes_Z, width_bytes.
  assert (Hmod : bv_unsigned data mod 2 ^ 64 = bv_unsigned data).
  { apply Z.mod_small. pose proof (bv_unsigned_in_range 64 data) as Hrange.
    unfold bv_modulus in Hrange. cbn in Hrange. lia. }
  change (Z_to_bv 64 (bv_unsigned data mod 2 ^ 64) = data).
  now rewrite Hmod, Z_to_bv_bv_unsigned.
Qed.

(** Generated register update, source CLINT route, and projected board event
    all agree for an aligned W8 write to mtimecmp[0]. *)
Theorem scalar_sail_board_mtimecmp0_w8_write_round ram_size sys s (data : word64) :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let st := sys_clint sys in
  let st' := mkClintState (clint_msip_map st)
    (<[0%nat := data]> (clint_mtimecmp_map st)) (clint_mtime st) in
  let s' := ST.register_set r_mtimecmp data s in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr scalar_board_mtimecmp0_write_pa) 8 data)
      (s, mem) (Values.Ok true) (s', mem) trace /\
    bus_route_step board (MasterHart 0)
      (BusStore scalar_board_mtimecmp0_write_pa W8 data) sys
      (BusOk (Z_to_bv 64 0))
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) /\
    R_clint_hart_zero st' s' /\
    board_mmio_trace board
      [(BusStore scalar_board_mtimecmp0_write_pa W8 data, BusOk (Z_to_bv 64 0))] =
      [(BusStore scalar_board_mtimecmp0_write_pa W8 data, BusOk (Z_to_bv 64 0))].
Proof.
  intros board mem st st' s' Hhart Hclint.
  destruct (sail_clint_mtimecmp0_w8_board_write_observation st s data Hhart Hclint)
    as (twrite & Hwrite & _ & Hrelated & _ & _).
  destruct (sail_clint_mtimecmp_w8_store_agrees reject_effects st s data Hhart Hclint)
    as (tclint & _ & Htransaction & _).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwrite) as Hwrite_physical.
  assert (Hroute : bus_route_step board (MasterHart 0)
      (BusStore scalar_board_mtimecmp0_write_pa W8 data) sys
      (BusOk (Z_to_bv 64 0))
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))).
  { replace sys with (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) at 1
      by (destruct sys; reflexivity).
    eapply (@Route_CLINT board (MasterHart 0)
      (BusStore scalar_board_mtimecmp0_write_pa W8 data)
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      (BusOk (Z_to_bv 64 0)) st').
    - unfold req_in_range, scalar_board_mtimecmp0_write_pa,
        sail_rva20s64_board_config. vm_compute. reflexivity.
    - unfold sail_rva20s64_board_config.
      cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
      exact Htransaction. }
  assert (Hdevice : board_device_request board
      (BusStore scalar_board_mtimecmp0_write_pa W8 data) = true).
  { unfold board_device_request, req_in_sail_sig_range, req_in_range,
      scalar_board_mtimecmp0_write_pa, sail_rva20s64_board_config.
    vm_compute; try reflexivity; try lia. }
  exists twrite. split; [exact Hwrite_physical|].
  split; [exact Hroute|].
  split; [exact Hrelated|].
  unfold board_mmio_trace.
  cbn [flat_map board_mmio_transaction board_device_request
    req_in_sail_sig_range req_in_range sail_rva20s64_board_config].
  rewrite Hdevice. rewrite app_nil_r.
  repeat f_equal. apply scalar_mtimecmp_store_trace_word.
Qed.
