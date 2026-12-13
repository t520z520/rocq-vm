(** * Exact W4 CLINT reads of MSIP[0] and the four timer register halves *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailIrqUpdate
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  BoardMmioTrace ClintEquiv_Profile ClintEquiv_TimerW4Store.

Import ListNotations.
Open Scope Z_scope.

Inductive scalar_clint_word_register :=
| ScalarClintWordMsip0
| ScalarClintWordTimerHalf (compare high : bool).

Definition scalar_clint_word_address target : paddr :=
  match target with
  | ScalarClintWordMsip0 => Z_to_bv 64 0x02000000
  | ScalarClintWordTimerHalf compare high => sail_clint_timer_word_store_pa compare high
  end.

Definition scalar_clint_word_value target st : word32 :=
  match target with
  | ScalarClintWordMsip0 => bool_to_bv 32 (clint_get_msip st 0)
  | ScalarClintWordTimerHalf compare high =>
      bv_extract (if high then 32%N else 0%N) 32
        (if compare then clint_get_mtimecmp st 0 else clint_mtime st)
  end.

Definition scalar_clint_word_load_txn target st : BusTxn :=
  (BusLoad (scalar_clint_word_address target) W4 RData,
   BusOk (zext64 (scalar_clint_word_value target st))).

Local Lemma scalar_clint_word_zero_extend (data : word32) :
  @Sail.zero_extend' 32 32 data = data.
Proof.
  apply bv_eq. unfold Sail.zero_extend', Operators_mwords.zero_extend.
  cbn. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Ltac solve_slice :=
  unfold subrange_vec_dec;
  rewrite autocast_refl;
  unfold to_word_idx;
  rewrite MachineWord.cast_idx_refl;
  reflexivity.

Local Lemma scalar_clint_word_low (x : word64) :
  @subrange_vec_dec 64 x 31 0 = bv_extract 0 32 x.
Proof. solve_slice. Qed.

Local Lemma scalar_clint_word_high (x : word64) :
  @subrange_vec_dec 64 x 63 32 = bv_extract 32 32 x.
Proof. solve_slice. Qed.

Theorem sail_clint_w4_load_agrees fallback st s target :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (scalar_clint_word_address target)) 4)
      s (Values.Ok (scalar_clint_word_value target st)) s tr /\
    sail_clint_transaction 0x02000000 0xC0000 (fst (scalar_clint_word_load_txn target st)) st =
      (snd (scalar_clint_word_load_txn target st), st).
Proof.
  intros Hhart [Hmsip Hcmp Htime].
  assert (Hsource : sail_clint_transaction 0x02000000 0xC0000
    (fst (scalar_clint_word_load_txn target st)) st =
      (snd (scalar_clint_word_load_txn target st), st)).
  { destruct target as [|compare high].
    - cbn [scalar_clint_word_load_txn scalar_clint_word_value fst snd].
      assert (Hzext : zext64 (bool_to_bv 32 (clint_get_msip st 0)) =
        bool_to_bv 64 (clint_get_msip st 0)).
      { destruct (clint_get_msip st 0); apply bv_eq; reflexivity. }
      rewrite Hzext. reflexivity.
    - destruct compare, high; reflexivity. }
  destruct target as [|compare high]; [|destruct compare, high].
  all: eexists; split; [|exact Hsource].
  all: unfold Sail.clint_load, scalar_clint_word_address, sail_clint_timer_word_store_pa.
  all: do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
  all: eapply SailRunNext; [reflexivity|]; cbn beta zeta.
  all: unfold r_msip in Hmsip; unfold r_mtimecmp in Hcmp; unfold ClockBridge.sail_mtime_reg in Htime.
  all: rewrite ?Hmsip, ?Hcmp, ?Htime, ?scalar_clint_word_zero_extend,
    ?scalar_clint_word_low, ?scalar_clint_word_high.
  all: constructor.
Qed.

Local Lemma scalar_clint_word_within_clint s target :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (with_registers reject_effects)
    (Sail.within_clint (ST.Physaddr (scalar_clint_word_address target)) 4) s true s tr.
Proof.
  intro Hhart. destruct target as [|compare high]; [|destruct compare, high].
  all: eexists; unfold Sail.within_clint, scalar_clint_word_address, sail_clint_timer_word_store_pa.
  all: eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart; vm_compute; constructor.
Qed.

Theorem scalar_sail_board_clint_word_within_mmio_readable board s mem target :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tr, sail_run (sail_scalar_physical_effects board)
    (Sail.within_mmio_readable (ST.Physaddr (scalar_clint_word_address target)) 4)
    (s, mem) true (s, mem) tr.
Proof.
  intro Hhart.
  destruct (scalar_clint_word_within_clint s target Hhart) as (trace & Hwithin).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hwithin) as Hphysical.
  exists (trace ++ []). unfold Sail.within_mmio_readable. cbn [Sail.get_config_rvfi].
  unfold ST.Defs.or_boolM at 1. eapply sail_run_bind; [exact Hphysical|].
  cbn beta iota zeta. constructor.
Qed.

Theorem scalar_sail_board_clint_word_read ram_size sys s target :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let st := sys_clint sys in
  let txn := scalar_clint_word_load_txn target st in
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr (scalar_clint_word_address target)) 4)
      (s, mem) (Values.Ok (scalar_clint_word_value target st)) (s, mem) trace /\
    bus_route_step board (MasterHart 0) (fst txn) sys (snd txn) sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros board mem st txn Hhart Hclint.
  destruct (sail_clint_w4_load_agrees reject_effects st s target Hhart Hclint)
    as (tload & Hload & Htransaction).
  destruct (scalar_clint_word_within_clint s target Hhart) as (twithin & Hwithin).
  assert (Hread : sail_run (with_registers reject_effects)
    (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr (scalar_clint_word_address target)) 4)
    s (Values.Ok (scalar_clint_word_value target st)) s (twithin ++ tload)).
  { unfold Sail.mmio_read. cbn beta iota zeta.
    eapply sail_run_bind; [exact Hwithin|]. cbn beta iota zeta. exact Hload. }
  exists (twithin ++ tload). split.
  - exact (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical board mem _ _ _ _ _ _ Hread).
  - split.
    + assert (Hreconstruct : BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys) = sys)
        by (destruct sys; reflexivity).
      assert (Hroute : bus_route_step board (MasterHart 0) (fst txn) sys (snd txn)
        (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
          (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys))).
      { eapply (@Route_CLINT board (MasterHart 0) (fst txn) sys (snd txn) (sys_clint sys)).
        - unfold txn, board, req_in_range, scalar_clint_word_load_txn,
            scalar_clint_word_address, sail_clint_timer_word_store_pa, sail_rva20s64_board_config.
          destruct target as [|compare high]; [|destruct compare, high]; vm_compute; reflexivity.
        - unfold board, sail_rva20s64_board_config.
          cbn [vb_clint_profile vb_clint_base vb_clint_size vb_num_harts clint_profile_step].
          exact Htransaction. }
      now rewrite Hreconstruct in Hroute.
    + assert (Hdevice : board_device_request board (fst txn) = true).
      { unfold txn, board, board_device_request, req_in_sail_sig_range, req_in_range,
          scalar_clint_word_load_txn, scalar_clint_word_address, sail_clint_timer_word_store_pa,
          sail_rva20s64_board_config.
        destruct target as [|compare high]; [|destruct compare, high]; vm_compute; reflexivity. }
      unfold txn, scalar_clint_word_load_txn in Hdevice |- *.
      cbn [board_mmio_trace flat_map board_mmio_transaction fst snd] in *.
      rewrite Hdevice. reflexivity.
Qed.
