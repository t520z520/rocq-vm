(** * Paired native CLINT writes after address resolution *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus SailIrqUpdate FenceEquiv ClintEquiv_Profile ClintEquiv_TimerW4Store
  ScalarAccessExecuteStore ScalarAccessBoardMsipRoute ScalarAccessBoardMsipWordRoute
  ScalarAccessBoardClintWordStoreRoute ScalarAccessBoardMtimeRoute ScalarAccessBoardMtimecmpRoute
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaBareDeviceStore
  ScalarAccessBoardExactPmaBareDeviceStoreWidth ScalarAccessBoardDeviceWordPayload
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNativeStoreRoute.

From Stdlib Require Import List.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessBoardExactPmaTimerOutcome
  ScalarAccessBoardExactPmaMsipStore.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_clint_store_msip_word_payload_bit (data : word32) :
  bv_bit (zext64 data) 0 = bv_bit data 0.
Proof.
  change (Z.testbit (bv_unsigned (zext64 data)) 0 = Z.testbit (bv_unsigned data) 0).
  unfold zext64. now rewrite bv_zero_extend_unsigned by lia.
Qed.

Theorem scalar_exact_board_clint_native_window_store_device_with_frame pa w native (source : word64) sys s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let txn := scalar_source_device_store_txn pa w source in
  scalar_clint_window pa (width_bytes_Z w) ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  exists written sys' trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
      (s, mem) (Values.Ok true) (written, mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys' /\
    scalar_exact_board_timer_effect sys txn sys' /\
    board_mmio_trace board [txn] = [txn] /\
    R_clint_hart_zero (sys_clint sys') written /\
    sys' = BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) (sys_clint sys')
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) /\
    (forall r, r <> r_msip -> r <> r_mtimecmp -> r <> r_mtime ->
      ST.register_lookup r written = ST.register_lookup r s).
Proof.
  intros board mem txn Hrange Hdecode Hhart Hclint.
  destruct (scalar_clint_native_store_route_from_register pa w native Hrange Hdecode)
    as [[-> [-> | (compare & high & ->)]] | [-> [-> | (timer & ->)]]].
  - unfold txn. rewrite scalar_source_device_w4_store_txn_agrees.
    destruct (scalar_sail_board_msip0_w4_write_round 0x80000000 sys s
      (scalar_store_payload W4 source) Hhart Hclint) as (trace & Hrun & Hroute & Hstate & Hproject).
    eexists _, _, trace. split; [exact Hrun|]. split; [exact Hroute|].
    split.
    { set (data := (scalar_store_payload W4 source : word32)) in *.
      pose proof (scalar_clint_store_msip_word_payload_bit data) as Hbit.
      pose proof (ScalarExactBoardClintSoftwareWordWrite sys data) as Heffect.
      unfold scalar_source_write_msip0 in Heffect.
      now rewrite Hbit in Heffect. }
    split; [exact Hproject|].
    split; [exact Hstate|]. split; [reflexivity|].
    intros r Hmsip Hcmp Hmtime.
    now apply register_lookup_set_other, register_beq_false_of_neq.
  - unfold txn. rewrite scalar_source_device_w4_store_txn_agrees.
    destruct (scalar_sail_board_clint_timer_word_write_round 0x80000000 sys s compare high
      (scalar_store_payload W4 source) Hhart Hclint) as (trace & Hrun & Hroute & Hstate & Hproject).
    eexists _, _, trace. split; [exact Hrun|]. split; [exact Hroute|].
    split; [apply ScalarExactBoardClintTimerWordWrite|]. split; [exact Hproject|].
    split; [exact Hstate|]. split; [reflexivity|].
    intros r Hmsip Hcmp Hmtime.
    unfold sail_clint_timer_word_store_registers.
    destruct compare; now apply register_lookup_set_other, register_beq_false_of_neq.
  - unfold txn. rewrite scalar_source_device_w8_store_txn_agrees, scalar_device_store_payload_w8.
    destruct (scalar_sail_board_msip0_w8_write_round 0x80000000 sys s source Hhart Hclint)
      as (trace & Hrun & Hroute & Hstate & Hproject).
    eexists _, _, trace. split; [exact Hrun|]. split; [exact Hroute|].
    split; [apply ScalarExactBoardClintSoftwareWrite|]. split; [exact Hproject|].
    split; [exact Hstate|]. split; [reflexivity|].
    intros r Hmsip Hcmp Hmtime.
    now apply register_lookup_set_other, register_beq_false_of_neq.
  - unfold txn. rewrite scalar_source_device_w8_store_txn_agrees, scalar_device_store_payload_w8.
    destruct timer.
    + destruct (scalar_sail_board_mtime_w8_write_round 0x80000000 sys s source Hhart Hclint)
        as (trace & Hrun & Hroute & Hstate & Hproject).
      eexists _, _, trace. split; [exact Hrun|]. split; [exact Hroute|].
      split; [apply ScalarExactBoardTimerTimeWrite|]. split; [exact Hproject|].
      split; [exact Hstate|]. split; [reflexivity|].
      intros r Hmsip Hcmp Hmtime.
      now apply register_lookup_set_other, register_beq_false_of_neq.
    + destruct (scalar_sail_board_mtimecmp0_w8_write_round 0x80000000 sys s source Hhart Hclint)
        as (trace & Hrun & Hroute & Hstate & Hproject).
      eexists _, _, trace. split; [exact Hrun|]. split; [exact Hroute|].
      split; [apply ScalarExactBoardTimerCompareWrite|]. split; [exact Hproject|].
      split; [exact Hstate|]. split; [reflexivity|].
      intros r Hmsip Hcmp Hmtime.
      now apply register_lookup_set_other, register_beq_false_of_neq.
Qed.

Theorem scalar_exact_board_clint_native_window_store_device pa w native (source : word64) sys s :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let txn := scalar_source_device_store_txn pa w source in
  scalar_clint_window pa (width_bytes_Z w) ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = Some native ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  exists written sys' trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
      (s, mem) (Values.Ok true) (written, mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys' /\
    R_clint_hart_zero (sys_clint sys') written.
Proof.
  intros board mem txn Hrange Hdecode Hhart Hclint.
  destruct (scalar_exact_board_clint_native_window_store_device_with_frame pa w native source sys s
    Hrange Hdecode Hhart Hclint) as (written & sys' & trace & Hrun & Hroute & _ & _ & Hstate & _).
  exists written, sys', trace. exact (conj Hrun (conj Hroute Hstate)).
Qed.
