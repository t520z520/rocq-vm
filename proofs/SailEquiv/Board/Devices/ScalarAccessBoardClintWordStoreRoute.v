(** * Give generated CLINT half writes exact routed W4 transactions *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ScalarAccessPmaRangeComposition BoardMmioTrace
  ClintEquiv_Profile ClintEquiv_TimerW4Store.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_clint_timer_word_store_payload (data : word32) :
  mmio_store_word W4 (zext64 data) = zext64 data.
Proof.
  unfold mmio_store_word.
  change (Z_to_bv 64 (bv_unsigned (zext64 data) mod 2 ^ 32) = zext64 data).
  assert (Hrange : 0 <= bv_unsigned (zext64 data) < 2 ^ 32).
  { unfold zext64. rewrite bv_zero_extend_unsigned by lia.
    exact (bv_unsigned_in_range 32 data). }
  now rewrite Z.mod_small, Z_to_bv_bv_unsigned.
Qed.

Local Lemma scalar_clint_timer_word_within_clint s compare high :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (sail_clint_timer_word_store_pa compare high)) 4)
    s true s tr.
Proof.
  intro Hhart. destruct compare, high; eexists.
  all: unfold Sail.within_clint, sail_clint_timer_word_store_pa.
  all: eapply SailRunNext; [reflexivity|].
  all: cbn beta zeta; rewrite Hhart; vm_compute; constructor.
Qed.

Theorem scalar_sail_board_clint_timer_word_within_mmio_writable
    board s mem compare high :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.within_mmio_writable
      (ST.Physaddr (sail_clint_timer_word_store_pa compare high)) 4)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart.
  destruct (scalar_clint_timer_word_within_clint s compare high Hhart) as (twithin & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  exists (twithin ++ []). unfold Sail.within_mmio_writable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hphysical|].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_board_clint_timer_word_write_round ram_size sys s compare high (data : word32) :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let st := sys_clint sys in
  let st' := sail_clint_timer_word_store_state compare high st data in
  let s' := sail_clint_timer_word_store_registers compare high st s data in
  let pa := sail_clint_timer_word_store_pa compare high in
  let txn := (BusStore pa W4 (zext64 data), BusOk (Z_to_bv 64 0)) in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr pa) 4 data) (s, mem) (Values.Ok true) (s', mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn)
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) /\
    R_clint_hart_zero st' s' /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros board mem st st' s' pa txn Hhart Hclint.
  destruct (sail_clint_timer_w4_store_agrees reject_effects st s compare high data Hhart Hclint)
    as (tstore & Hstore & Htransaction & Hrelated).
  destruct (scalar_clint_timer_word_within_clint s compare high Hhart) as (twithin & Hwithin).
  assert (Hwrite : sail_run (with_registers reject_effects)
    (Sail.mmio_write (ST.Physaddr pa) 4 data) s (Values.Ok true) s' (twithin ++ tstore)).
  { unfold Sail.mmio_write. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin|]. cbn beta iota zeta. exact Hstore. }
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hwrite) as Hphysical.
  assert (Hroute : bus_route_step board (MasterHart 0) (fst txn) sys (snd txn)
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
        (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))).
  { replace sys with (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
      (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) at 1
      by (destruct sys; reflexivity).
    eapply (@Route_CLINT board (MasterHart 0) (fst txn)
      (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))
      (snd txn) st').
    - unfold txn, pa, req_in_range, sail_clint_timer_word_store_pa, sail_rva20s64_board_config.
      destruct compare, high; vm_compute; reflexivity.
    - unfold sail_rva20s64_board_config.
      cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
      exact Htransaction. }
  assert (Hdevice : board_device_request board (fst txn) = true).
  { unfold txn, pa, board_device_request, req_in_sail_sig_range, req_in_range,
      sail_clint_timer_word_store_pa, sail_rva20s64_board_config.
    destruct compare, high; vm_compute; try reflexivity; try lia. }
  exists (twithin ++ tstore).
  split; [exact Hphysical|]. split; [exact Hroute|]. split; [exact Hrelated|].
  unfold txn in Hdevice |- *.
  cbn [board_mmio_trace flat_map board_mmio_transaction fst snd] in *.
  rewrite Hdevice, app_nil_r.
  repeat f_equal. apply scalar_clint_timer_word_store_payload.
Qed.
