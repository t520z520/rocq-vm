(** * A successful first W4 fragment and rejected second fragment of a split CLINT W8 *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import AmoEquiv_Op ScalarAccessBoardClintWordWindowRoute
  ScalarAccessBoardExactPmaTimerLoad ScalarAccessBoardExactPmaClintWordStore
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.

Theorem scalar_clint_w8_word_prefix_classified pa :
  scalar_clint_window pa 8 ->
  Z.rem (bv_unsigned pa) 8 = 4 ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4 <->
  exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer).
Proof.
  intros [Hlo Hhi] Hrem. split.
  - intro Hwidth.
    rewrite scalar_clint_word_window_register_width in Hwidth by lia.
    destruct (bool_decide (scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)))
      eqn:Hoffset; [|discriminate Hwidth].
    apply bool_decide_eq_true in Hoffset.
    destruct Hoffset as [Hmsip | [Hcmp | [Hcmp_hi | [Htime | Htime_hi]]]].
    + replace (bv_unsigned pa) with 0x02000000 in Hrem by lia. discriminate.
    + replace (bv_unsigned pa) with 0x02004000 in Hrem by lia. discriminate.
    + exists ScalarClintMtimecmp0. apply bv_eq. change (bv_unsigned pa = 0x02004004). lia.
    + replace (bv_unsigned pa) with 0x0200BFF8 in Hrem by lia. discriminate.
    + exists ScalarClintMtime. apply bv_eq. change (bv_unsigned pa = 0x0200BFFC). lia.
  - intros (timer & ->). destruct timer; reflexivity.
Qed.

Theorem scalar_clint_w8_word_prefix_fault_route pa sys (source : word64) :
  scalar_clint_window pa 8 ->
  Z.rem (bv_unsigned pa) 8 = 4 ->
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) W4 = Some W4 ->
  exists timer,
    pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
    scalar_clint_w8_plus_four_fault_addr (Some timer) = bv_add_Z pa 4 /\
    sail_clint_register_width 0xC0000 (bv_unsigned (bv_add_Z pa 4) - 0x02000000) W4 = None /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      (scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys)) sys sys /\
    bus_txns_step (bus_route_step board (MasterHart 0))
      (scalar_clint_w8_plus_four_store_txns (Some timer) source) sys
      (scalar_clint_w8_plus_four_store_sys (Some timer) sys source).
Proof.
  intros Hrange Halign Hwidth.
  destruct (proj1 (scalar_clint_w8_word_prefix_classified pa Hrange Halign) Hwidth) as (timer & ->).
  exists timer. split; [reflexivity|]. split; [reflexivity|].
  split; [destruct timer; reflexivity|]. split.
  - destruct timer, sys.
    all: econstructor; [eapply Route_CLINT; reflexivity|].
    all: econstructor; [eapply Route_CLINT; reflexivity|constructor].
  - unfold scalar_clint_w8_plus_four_store_txns.
    rewrite scalar_clint_w8_plus_four_store_prefix_agrees.
    destruct sys. econstructor.
    + eapply Route_CLINT.
      * destruct timer; reflexivity.
      * cbn [scalar_source_clint_timer_word_store_txn fst snd clint_profile_step board
           sail_rva20s64_board_config vb_clint_profile vb_clint_base vb_clint_size vb_num_harts].
        rewrite ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.scalar_clint_w8_plus_four_timer_source_store.
        unfold zext64. now rewrite bv_extract_zero_extend32.
    + econstructor; [eapply Route_CLINT; destruct timer; reflexivity|constructor].
Qed.
