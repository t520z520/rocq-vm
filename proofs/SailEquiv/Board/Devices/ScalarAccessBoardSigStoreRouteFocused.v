(** Focused SIG W4 board routes and generated MMIO handler effects. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import RamChunks SailBridge SailRun SailBoardInputs
  BoardMmioTrace BoardMmioObservation SigEquiv ScalarAccessPmaRangeComposition
  SailScalarPhysicalBus SailPhysicalBus RamChunks ClintEquiv_Profile.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_board_sig_version_write_pa_focused : paddr := Z_to_bv 64 sail_sig_base.
Definition scalar_board_sig_version_store_txn_focused (value : word32) : BusTxn :=
  (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value),
   BusOk (Z_to_bv 64 0)).

Local Lemma scalar_sig_store_word_w4_zext_focused (value : word32) :
  mmio_store_word W4 (zext64 value) = zext64 value.
Proof.
  unfold mmio_store_word, width_bytes_Z, width_bytes, zext64.
  apply bv_eq. rewrite Z_to_bv_unsigned, !bv_zero_extend_unsigned by lia.
  pose proof (bv_unsigned_in_range 32 value) as Hrange.
  unfold bv_modulus in Hrange. cbn in Hrange.
  rewrite !Z.mod_small by lia.
  rewrite (bv_wrap_small 64 (bv_unsigned value)).
  - reflexivity.
  - unfold bv_modulus. cbn in *. lia.
Qed.

Local Lemma scalar_sig_version_step_focused st (value : word32) :
  sail_sig_bus_step
    (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value)) st
    (BusOk (Z_to_bv 64 0)) st.
Proof. reflexivity. Qed.

Theorem scalar_sail_board_sig_version_store_route_append_focused ram_size sys prefix value :
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) prefix ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)) prefix sys sys ->
  bus_txns_step
    (bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0))
    (prefix ++ [scalar_board_sig_version_store_txn_focused value]) sys sys /\
  board_mmio_trace (sail_rva20s64_board_config ram_size)
    (prefix ++ [scalar_board_sig_version_store_txn_focused value]) =
    [scalar_board_sig_version_store_txn_focused value].
Proof.
  intros Hram Hprefix.
  assert (Hroute : bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)
      (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value)) sys
      (BusOk (Z_to_bv 64 0)) sys).
  { destruct sys as [harts rom ram clint plic uart blk sig]. simpl in *.
    eapply (@Route_SailSig (sail_rva20s64_board_config ram_size) (MasterHart 0)
      (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value))
      (BuildSysState harts rom ram clint plic uart blk sig)
      (BusOk (Z_to_bv 64 0)) sig).
    - unfold req_in_sail_sig_range, scalar_board_sig_version_write_pa_focused,
        sail_rva20s64_board_config, req_in_range. vm_compute. reflexivity.
    - exact (scalar_sig_version_step_focused sig value). }
  split.
  - eapply bus_txns_step_append; [exact Hprefix|].
    econstructor; [exact Hroute|constructor].
  - rewrite board_mmio_trace_app.
    rewrite (sail_board_ram_traffic_projects_empty ram_size prefix Hram).
    rewrite app_nil_l. unfold board_mmio_trace,
      scalar_board_sig_version_store_txn_focused.
    assert (Hdevice : board_device_request (sail_rva20s64_board_config ram_size)
        (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value)) = true).
    { unfold board_device_request, req_in_sail_sig_range,
        scalar_board_sig_version_write_pa_focused, sail_rva20s64_board_config,
        req_in_range. vm_compute. reflexivity. }
    change (board_mmio_transaction (sail_rva20s64_board_config ram_size)
      (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value),
        BusOk (Z_to_bv 64 0)) =
      [(BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value),
        BusOk (Z_to_bv 64 0))]).
    unfold board_mmio_transaction. rewrite Hdevice, scalar_sig_store_word_w4_zext_focused.
    reflexivity.
Qed.

Theorem scalar_sail_board_sig_version_generated_write_focused ram_size sys s
    (value : word32) :
  R_sail_board_devices sys s ->
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr scalar_board_sig_version_write_pa_focused) 4 value)
      (s, mem) (Values.Ok true) (s, mem) trace /\
    sail_sig_transaction
      (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value))
      (sys_sig sys) = (BusOk (Z_to_bv 64 0), sys_sig sys) /\
    board_mmio_transaction board (scalar_board_sig_version_store_txn_focused value) =
      [scalar_board_sig_version_store_txn_focused value] /\
    R_sail_board_devices sys s.
Proof.
  intros Hdevices board mem.
  destruct (sail_sig_version_store_board_observation (sys_sig sys) s value)
    as [Htransaction [Hprojection Hrun]].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun) as Hrun_physical.
  exists [SI.IEvent (SI.RegRead (ST.R_bitvector_64 ST.mhartid) None)
    (ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s)].
  split; [exact Hrun_physical|]. split; [exact Htransaction|]. split.
  - unfold board_mmio_transaction, scalar_board_sig_version_store_txn_focused.
    assert (Hdevice : board_device_request board
        (BusStore scalar_board_sig_version_write_pa_focused W4 (zext64 value)) = true).
    { unfold board_device_request, req_in_sail_sig_range,
        scalar_board_sig_version_write_pa_focused, sail_rva20s64_board_config,
        req_in_range. vm_compute. reflexivity. }
    rewrite Hdevice, scalar_sig_store_word_w4_zext_focused. reflexivity.
  - exact Hdevices.
Qed.

(** Concrete SIG +4 platform register writes 0x80000A0A and raises all four
    generated interrupt outputs. *)
Definition scalar_board_sig_all_true_state_focused : ST.regstate :=
  ST.register_set (ST.R_bitvector_1 ST.sig_ssip) (Z_to_bv 1 1)
    (ST.register_set (ST.R_bitvector_1 ST.sig_msip) (Z_to_bv 1 1)
      (ST.register_set (ST.R_bitvector_1 ST.sig_seip) (Z_to_bv 1 1)
        (ST.register_set (ST.R_bitvector_1 ST.sig_meip) (Z_to_bv 1 1)
          ST.init_regstate))).

Definition scalar_board_sig_all_true_device_focused : SailSigState :=
  mkSailSigState true true true true.
Definition scalar_board_sig_platform_write_pa_focused : paddr :=
  Z_to_bv 64 (sail_sig_base + 4).
Definition scalar_board_sig_platform_write_value_focused : word32 :=
  Z_to_bv 32 0x80000A0A.
Definition scalar_board_sig_platform_store_txn_focused : BusTxn :=
  (BusStore scalar_board_sig_platform_write_pa_focused W4
    (zext64 scalar_board_sig_platform_write_value_focused), BusOk (Z_to_bv 64 0)).

Local Lemma scalar_sig_platform_generated_run_focused :
  exists trace,
    run_sail 128 (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr scalar_board_sig_platform_write_pa_focused) 4
        scalar_board_sig_platform_write_value_focused) ST.init_regstate =
    inl (Values.Ok true, scalar_board_sig_all_true_state_focused, trace).
Proof. eexists. vm_compute. reflexivity. Qed.

Local Lemma scalar_sig_platform_transaction_focused st :
  sail_sig_transaction (fst scalar_board_sig_platform_store_txn_focused) st =
    (BusOk (Z_to_bv 64 0), scalar_board_sig_all_true_device_focused).
Proof. vm_compute. reflexivity. Qed.

Local Lemma scalar_sig_platform_clint_frame_focused st :
  R_clint_hart_zero st ST.init_regstate ->
  R_clint_hart_zero st scalar_board_sig_all_true_state_focused.
Proof.
  intros [Hmsip Hcmp Htime]. constructor.
  - unfold scalar_board_sig_all_true_state_focused.
    repeat rewrite register_lookup_set_other by discriminate. exact Hmsip.
  - unfold scalar_board_sig_all_true_state_focused.
    repeat rewrite register_lookup_set_other by discriminate. exact Hcmp.
  - unfold scalar_board_sig_all_true_state_focused.
    repeat rewrite register_lookup_set_other by discriminate. exact Htime.
Qed.

Local Lemma scalar_sig_platform_registers_agree_focused :
  R_sail_sig scalar_board_sig_all_true_device_focused scalar_board_sig_all_true_state_focused.
Proof.
  unfold R_sail_sig, scalar_board_sig_all_true_device_focused,
    scalar_board_sig_all_true_state_focused.
  repeat split;
    repeat first [rewrite register_lookup_set_same | rewrite register_lookup_set_other by discriminate];
    apply bv_eq; reflexivity.
Qed.

Theorem scalar_sail_board_sig_platform_w4_store_round_focused ram_size sys :
  let board := sail_rva20s64_board_config ram_size in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let sys' := BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
    (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys)
    scalar_board_sig_all_true_device_focused in
  R_clint_hart_zero (sys_clint sys) ST.init_regstate ->
  exists trace,
    sail_run (sail_scalar_physical_effects board)
      (Sail.mmio_write (ST.Physaddr scalar_board_sig_platform_write_pa_focused) 4
        scalar_board_sig_platform_write_value_focused)
      (ST.init_regstate, mem) (Values.Ok true)
      (scalar_board_sig_all_true_state_focused, mem) trace /\
    bus_route_step board (MasterHart 0) (fst scalar_board_sig_platform_store_txn_focused) sys
      (BusOk (Z_to_bv 64 0)) sys' /\
    R_sail_board_devices sys' scalar_board_sig_all_true_state_focused /\
    board_mmio_trace board [scalar_board_sig_platform_store_txn_focused] =
      [scalar_board_sig_platform_store_txn_focused].
Proof.
  intros board mem sys' Hclint.
  destruct scalar_sig_platform_generated_run_focused as [trace Heval].
  pose proof (run_sail_sound _ _ _ _ _ _ _ Heval) as Hregister_run.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hregister_run) as Hphysical_run.
  assert (Hroute : bus_route_step board (MasterHart 0)
      (fst scalar_board_sig_platform_store_txn_focused) sys (BusOk (Z_to_bv 64 0)) sys').
  { eapply (@Route_SailSig board (MasterHart 0) (fst scalar_board_sig_platform_store_txn_focused)
      sys (BusOk (Z_to_bv 64 0)) scalar_board_sig_all_true_device_focused).
    - unfold req_in_sail_sig_range, scalar_board_sig_platform_store_txn_focused,
        scalar_board_sig_platform_write_pa_focused, sail_rva20s64_board_config,
        req_in_range. vm_compute. reflexivity.
    - exact (scalar_sig_platform_transaction_focused (sys_sig sys)). }
  exists trace. split; [exact Hphysical_run|]. split; [exact Hroute|]. split.
  - constructor; [now apply scalar_sig_platform_clint_frame_focused|exact scalar_sig_platform_registers_agree_focused].
  - unfold board_mmio_trace, scalar_board_sig_platform_store_txn_focused.
    cbn [flat_map]. unfold board_mmio_transaction.
    cbn [board_device_request req_in_sail_sig_range req_in_range
      sail_rva20s64_board_config].
    rewrite scalar_sig_store_word_w4_zext_focused. reflexivity.
Qed.
