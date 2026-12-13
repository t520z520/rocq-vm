From Stdlib Require Import ZArith.
From stdpp Require Import base gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ClockBridge SailIrqUpdate.

Open Scope Z_scope.

Lemma qemu_virt_clint_profile_legacy num_harts ram_size req st resp st' :
  let cfg := qemu_virt_config num_harts ram_size in
  clint_profile_step (vb_clint_profile cfg) (vb_clint_base cfg) (vb_clint_size cfg)
    (vb_num_harts cfg) req st resp st' <->
  clint_bus_step 0x02000000 0x10000 num_harts req st resp st'.
Proof. reflexivity. Qed.

(** The two routers install the same pure CLINT transaction outcome when
    the Sail profile selects the CLINT aperture. *)
Theorem sail_clint_virt_dispatch ram_size master sys esys req resp st' :
  let cfg := sail_clint_virt_config ram_size in
  req_in_range (vb_rom_base cfg) (vb_rom_size cfg) req = false ->
  req_in_range (vb_clint_base cfg) (vb_clint_size cfg) req = true ->
  esys_clint esys = sys_clint sys ->
  sail_clint_transaction (vb_clint_base cfg) (vb_clint_size cfg) req (sys_clint sys) =
    (resp, st') ->
  bus_route_step cfg master req sys resp
    (BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys) st'
      (sys_plic sys) (sys_uart sys) (sys_blk sys) (sys_sig sys)) /\
  exec_bus_route cfg master req esys =
    (resp, BuildExecSysState (esys_harts esys) (esys_rom esys) (esys_ram esys) st'
      (esys_plic esys) (esys_uart esys) (esys_blk esys) (esys_disk esys) (esys_sig esys)).
Proof.
  intros cfg Hrom Hclint Hstate Hrun. split.
  - eapply Route_CLINT; [exact Hclint | exact Hrun].
  - unfold exec_bus_route. rewrite Hrom, Hclint.
    change
      ((let '(result, c) := sail_clint_transaction (vb_clint_base cfg) (vb_clint_size cfg)
            req (esys_clint esys) in
        (result, BuildExecSysState (esys_harts esys) (esys_rom esys) (esys_ram esys) c
          (esys_plic esys) (esys_uart esys) (esys_blk esys) (esys_disk esys) (esys_sig esys))) =
      (resp, BuildExecSysState (esys_harts esys) (esys_rom esys) (esys_ram esys) st'
        (esys_plic esys) (esys_uart esys) (esys_blk esys) (esys_disk esys) (esys_sig esys))).
    now rewrite Hstate, Hrun.
Qed.

Lemma sail_clint_profile_msip_wide_load st :
  sail_clint_transaction 0x02000000 0xC0000
    (BusLoad (Z_to_bv 64 0x02000000) W8 RData) st =
  (BusOk (bool_to_bv 64 (clint_get_msip st 0)), st).
Proof. reflexivity. Qed.

Lemma sail_clint_profile_msip_wide_store st data :
  sail_clint_transaction 0x02000000 0xC0000
    (BusStore (Z_to_bv 64 0x02000000) W8 data) st =
  (BusOk (Z_to_bv 64 0),
    mkClintState (<[0%nat := bv_bit data 0]> (clint_msip_map st))
      (clint_mtimecmp_map st) (clint_mtime st)).
Proof. reflexivity. Qed.

Theorem clint_profile_hole_accesses st data :
  let load := BusLoad (Z_to_bv 64 0x02000008) W8 RData in
  let store := BusStore (Z_to_bv 64 0x02000008) W8 data in
  sail_clint_transaction 0x02000000 0xC0000 load st = (BusFault, st) /\
  sail_clint_transaction 0x02000000 0xC0000 store st = (BusFault, st) /\
  exec_clint_step 0x02000000 0x10000 1 load st = (BusOk (Z_to_bv 64 0), st) /\
  exec_clint_step 0x02000000 0x10000 1 store st = (BusOk (Z_to_bv 64 0), st).
Proof. repeat split; reflexivity. Qed.

Record R_clint_hart_zero (st : ClintState) (s : ST.regstate) : Prop := {
  R_clint_msip : ST.register_lookup r_msip s = bool_to_bv 32 (clint_get_msip st 0);
  R_clint_mtimecmp : ST.register_lookup r_mtimecmp s = clint_get_mtimecmp st 0;
  R_clint_mtime : ST.register_lookup sail_mtime_reg s = clint_mtime st
}.

Theorem clint_clock_tick_preserves_R_hart_zero st s :
  R_clint_hart_zero st s ->
  R_clint_hart_zero (clint_tick st) (tick_clock_state s).
Proof.
  intros [Hmsip Hcmp Htime]. constructor.
  - rewrite tick_clock_lookup_other by reflexivity. exact Hmsip.
  - rewrite tick_clock_lookup_other by reflexivity. exact Hcmp.
  - rewrite tick_clock_mtime, Htime. reflexivity.
Qed.

(** The generated device selects the executing hart's own MSIP register.
    For hart zero, normalized MSIP state gives the same W8 value as the
    RocqVM device's addressed-slot access. *)
Theorem sail_clint_msip_w8_load_agrees fallback st s :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_bitvector_32 ST.msip) s =
    bool_to_bv 32 (clint_get_msip st 0) ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_load (ST.Load ST.Data) (ST.Physaddr (Z_to_bv 64 0x02000000)) 8)
      s (Values.Ok (bool_to_bv 64 (clint_get_msip st 0))) s tr /\
    sail_clint_transaction 0x02000000 0xC0000
      (BusLoad (Z_to_bv 64 0x02000000) W8 RData) st =
      (BusOk (bool_to_bv 64 (clint_get_msip st 0)), st).
Proof.
  intros Hhart Hmsip.
  eexists. split; [|apply sail_clint_profile_msip_wide_load].
  unfold Sail.clint_load.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hmsip.
  lazymatch goal with
  | |- sail_run _ _ _ _ _ ?tr =>
      change (sail_run (with_registers fallback)
        (ST.returnM (@Values.Ok word64 (ST.physaddr * ST.ExceptionType)
          (@Sail.zero_extend' 32 64 (bool_to_bv 32 (clint_get_msip st 0)))))
        s (Values.Ok (bool_to_bv 64 (clint_get_msip st 0))) s tr)
  end.
  assert (Hwide : @Sail.zero_extend' 32 64 (bool_to_bv 32 (clint_get_msip st 0)) =
    bool_to_bv 64 (clint_get_msip st 0)).
  { destruct (clint_get_msip st 0); apply bv_eq; reflexivity. }
  rewrite Hwide.
  constructor.
Qed.

(** The W8 store case covers both values of the targeted bit. *)
Theorem sail_clint_msip_w8_store_hart_zero fallback s old bit :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  ST.register_lookup (ST.R_bitvector_32 ST.msip) s = bool_to_bv 32 old ->
  exists tr,
    sail_run (with_registers fallback)
      (Sail.clint_store (ST.Physaddr (Z_to_bv 64 0x02000000)) 8 (bool_to_bv 64 bit))
      s (Values.Ok true)
      (ST.register_set (ST.R_bitvector_32 ST.msip) (bool_to_bv 32 bit) s) tr.
Proof.
  intros Hhart Hmsip.
  eexists. unfold Sail.clint_store.
  do 3 (eapply SailRunNext; [reflexivity |]; cbn beta zeta; rewrite Hhart).
  eapply SailRunNext; [reflexivity |].
  cbn beta zeta. rewrite Hmsip.
  eapply SailRunNext; [reflexivity |].
  destruct old, bit; constructor.
Qed.

Theorem sail_clint_profile_msip_wide_store_agrees fallback st s bit :
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero st s ->
  exists st' s' tr,
    sail_clint_transaction 0x02000000 0xC0000
      (BusStore (Z_to_bv 64 0x02000000) W8 (bool_to_bv 64 bit)) st =
      (BusOk (Z_to_bv 64 0), st') /\
    sail_run (with_registers fallback)
      (Sail.clint_store (ST.Physaddr (Z_to_bv 64 0x02000000)) 8 (bool_to_bv 64 bit))
      s (Values.Ok true) s' tr /\
    R_clint_hart_zero st' s'.
Proof.
  intros Hhart [Hmsip Hcmp Htime].
  destruct (sail_clint_msip_w8_store_hart_zero fallback s
    (clint_get_msip st 0) bit Hhart Hmsip) as [tr Hstore].
  eexists _, _, tr. rewrite sail_clint_profile_msip_wide_store.
  split; [reflexivity |]. split; [exact Hstore |].
  constructor.
  - unfold r_msip. rewrite register_lookup_set_same.
    unfold clint_get_msip. cbn [clint_msip_map]. rewrite lookup_insert.
    destruct bit; reflexivity.
  - rewrite register_lookup_set_other by reflexivity. exact Hcmp.
  - rewrite register_lookup_set_other by reflexivity. exact Htime.
Qed.
