(** * Native-width rejection by the Sail CLINT register decoder *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessPmaRangeComposition
  ScalarAccessBoardClintWordWindowRoute ScalarAccessBoardClintDoublewordWindowRoute
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintNarrowWindowPhysical
  ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical ScalarAccessExecuteStore.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_clint_native_register_rejected (pa : paddr) (w : AccessWidth) : Prop :=
  sail_clint_register_width 0xC0000 (bv_unsigned pa - 0x02000000) w = None.

Theorem scalar_clint_window_native_register_rejection pa w :
  scalar_clint_window pa (width_bytes_Z w) ->
  scalar_clint_native_register_rejected pa w <->
  match w with
  | W1 | W2 => True
  | W4 => ~ scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000)
  | W8 => ~ scalar_clint_doubleword_register_offset (bv_unsigned pa - 0x02000000)
  end.
Proof.
  intros Hrange. unfold scalar_clint_native_register_rejected.
  destruct w.
  - split; [intros; exact I | intros; apply scalar_clint_window_narrow_register_denied; now left].
  - split; [intros; exact I | intros; apply scalar_clint_window_narrow_register_denied; now right].
  - change (scalar_clint_window pa 4) in Hrange.
    unfold scalar_clint_window in Hrange.
    rewrite scalar_clint_word_window_register_width by lia.
    destruct (bool_decide (scalar_clint_word_register_offset (bv_unsigned pa - 0x02000000))) eqn:Hreg.
    + apply bool_decide_eq_true in Hreg. split; [discriminate|contradiction].
    + apply bool_decide_eq_false in Hreg. now split.
  - change (scalar_clint_window pa 8) in Hrange.
    unfold scalar_clint_window in Hrange.
    rewrite scalar_clint_doubleword_window_register_width by lia.
    destruct (bool_decide (scalar_clint_doubleword_register_offset (bv_unsigned pa - 0x02000000))) eqn:Hreg.
    + apply bool_decide_eq_true in Hreg.
      destruct (bv_unsigned pa - 0x02000000 =? 0);
        (split; [discriminate|contradiction]).
    + apply bool_decide_eq_false in Hreg. now split.
Qed.

Local Lemma scalar_clint_w8_rejected_offset pa off :
  scalar_clint_window pa 8 ->
  ~ scalar_clint_doubleword_register_offset (bv_unsigned pa - 0x02000000) ->
  scalar_clint_doubleword_register_offset off ->
  0 <= off < 2 ^ 64 ->
  eq_vec (@sub_vec 64 pa Sail.plat_clint_base) (Z_to_bv 64 off) = false.
Proof.
  intros [Hlo Hhi] Hreject Hregister Hoffset.
  apply eq_vec_false_iff. intro Heq. apply (f_equal bv_unsigned) in Heq.
  unfold Operators_mwords.sub_vec, Operators_mwords.word_binop, MachineWord.sub in Heq.
  change Sail.plat_clint_base with (Z_to_bv 64 0x02000000) in Heq.
  rewrite bv_sub_unsigned in Heq.
  change (bv_unsigned (Z_to_bv 64 0x02000000)) with 0x02000000 in Heq.
  rewrite bv_wrap_small in Heq by (change
    (0 <= bv_unsigned pa - 0x02000000 < 18446744073709551616); lia).
  rewrite Z_to_bv_unsigned, bv_wrap_small in Heq by exact Hoffset.
  exact (Hreject (eq_ind_r scalar_clint_doubleword_register_offset Hregister Heq)).
Qed.

Local Ltac reject_clint_doubleword_offset pa Hrange Hreject literal :=
  let H := fresh "Hoffset" in
  assert (H : eq_vec (@sub_vec 64 pa Sail.plat_clint_base) (Z_to_bv 64 literal) = false)
    by (eapply scalar_clint_w8_rejected_offset; [exact Hrange | exact Hreject |
      unfold scalar_clint_doubleword_register_offset; auto 6 |
      change (0 <= literal < 18446744073709551616); lia]);
  rewrite H.

Local Ltac reject_clint_doubleword_decoder pa Hrange Hreject :=
  change (@add_vec 64 Sail.MSIP_BASE (@Sail.zero_extend' 64 64 (@shiftl 64 (Z_to_bv 64 0) 2)))
    with (Z_to_bv 64 0);
  change (@add_vec 64 Sail.MTIMECMP_BASE (@Sail.zero_extend' 64 64 (@shiftl 64 (Z_to_bv 64 0) 3)))
    with (Z_to_bv 64 0x4000);
  change Sail.MTIME_BASE with (Z_to_bv 64 0xBFF8);
  reject_clint_doubleword_offset pa Hrange Hreject 0;
  reject_clint_doubleword_offset pa Hrange Hreject 0x4000;
  reject_clint_doubleword_offset pa Hrange Hreject 0xBFF8;
  unfold Sail.__id;
  change (8 =? 4) with false;
  rewrite !Bool.andb_false_r.

Lemma scalar_clint_w8_rejected_mmio pa (payload : word64) s mem :
  scalar_clint_window pa 8 ->
  ~ scalar_clint_doubleword_register_offset (bv_unsigned pa - 0x02000000) ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  (exists trace, sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 8)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace) /\
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) 8 payload)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
Proof.
  intros Hrange Hreject Hhart.
  destruct (scalar_clint_window_within pa 8 s Hrange Hhart) as (twithin & Hwithin).
  split.
  - assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
      (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) 8)
      s (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) s trace).
    { eexists. unfold Sail.mmio_read. eapply sail_run_bind; [exact Hwithin|].
      cbn beta iota. unfold Sail.clint_load.
      do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
      reject_clint_doubleword_decoder pa Hrange Hreject. constructor. }
    destruct Hdevice as (trace & Hdevice). exists trace.
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
  - assert (Hdevice : exists trace, sail_run (with_registers reject_effects)
      (Sail.mmio_write (ST.Physaddr pa) 8 payload)
      s (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) s trace).
    { eexists. unfold Sail.mmio_write. eapply sail_run_bind; [exact Hwithin|].
      cbn beta iota. unfold Sail.clint_store.
      do 3 (eapply SailRunNext; [reflexivity|]; cbn beta zeta; rewrite Hhart).
      reject_clint_doubleword_decoder pa Hrange Hreject. constructor. }
    destruct Hdevice as (trace & Hdevice). exists trace.
    now apply ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical.
Qed.

Theorem scalar_clint_native_rejected_mmio pa w (source : word64) sys s :
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  scalar_clint_window pa (width_bytes_Z w) ->
  scalar_clint_native_register_rejected pa w ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  (exists trace, sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) (width_bytes_Z w))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) trace) /\
  (exists trace, sail_run handle (Sail.mmio_write (ST.Physaddr pa) (width_bytes_Z w) (scalar_store_payload w source))
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_SAMO_Access_Fault tt)) (s, mem) trace).
Proof.
  intros mem Hrange Hreject Hhart.
  destruct w.
  - split.
    + exact (scalar_clint_narrow_window_mmio_load pa W1 sys s (or_introl eq_refl) Hrange Hhart).
    + exact (scalar_clint_narrow_window_mmio_store pa W1 source sys s (or_introl eq_refl) Hrange Hhart).
  - split.
    + exact (scalar_clint_narrow_window_mmio_load pa W2 sys s (or_intror eq_refl) Hrange Hhart).
    + exact (scalar_clint_narrow_window_mmio_store pa W2 source sys s (or_intror eq_refl) Hrange Hhart).
  - exact (scalar_clint_w4_rejected_mmio pa (scalar_store_payload W4 source) s mem Hrange
      (proj1 (scalar_clint_window_native_register_rejection pa W4 Hrange) Hreject) Hhart).
  - exact (scalar_clint_w8_rejected_mmio pa (scalar_store_payload W8 source) s mem Hrange
      (proj1 (scalar_clint_window_native_register_rejection pa W8 Hrange) Hreject) Hhart).
Qed.
