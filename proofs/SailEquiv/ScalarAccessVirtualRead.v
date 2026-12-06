(** * One-fragment generated virtual scalar read *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn Bitfield.

Import ListNotations.
Module ST := sail_riscv_types.
Module Sail := sail_riscv.

Local Lemma mr_bind_return_defs {A B R} (a : A)
    (k : A -> ST.Defs.monadR R ST.exception B) :
  ST.Defs.bind (ST.Defs.returnR R a) k = k a.
Proof. reflexivity. Qed.

Local Lemma mr_lift_return_defs {A R} (a : A) :
  ST.Defs.liftR (R := R) (ST.returnM a) = ST.Defs.returnR R a.
Proof. reflexivity. Qed.

Local Lemma mr_seq_return_defs {A R} (k : ST.Defs.monadR R ST.exception A) :
  ST.Defs.bind0 (ST.Defs.returnR R tt) k = k.
Proof. reflexivity. Qed.

Local Lemma assert_exp_true_returns_defs msg :
  ST.Defs.assert_exp (E := ST.exception) true msg = ST.returnM tt.
Proof. reflexivity. Qed.

Local Lemma add_addr_zero (pa : paddr) : @add_vec_int 64 pa 0 = pa.
Proof.
  change (bv_add pa (Z_to_bv 64 0) = pa).
  apply bv_eq. rewrite bv_add_unsigned.
  change (bv_wrap 64 (bv_unsigned pa + 0) = bv_unsigned pa).
  rewrite Z.add_0_r. apply bv_wrap_small, bv_unsigned_in_range.
Qed.

Local Lemma bv0_unsigned (v : bv 0) : bv_unsigned v = 0.
Proof.
  pose proof (bv_unsigned_in_range 0 v) as Hv.
  change (0 <= bv_unsigned v < 1) in Hv. lia.
Qed.
Local Lemma concat_zero_hi n (z : bv 0) (v : bv n) : bv_concat n z v = v.
Proof.
  apply bv_eq. rewrite (concat_unsigned_add 0 n), bv0_unsigned, Z.mul_0_l, Z.add_0_l.
  reflexivity.
Qed.
Local Lemma concat_zero_lo n (v : bv n) (z : bv 0) : bv_concat n v z = v.
Proof.
  apply bv_eq. rewrite bv_concat_unsigned by now rewrite N.add_0_r.
  rewrite bv0_unsigned, Z.lor_0_r. apply Z.shiftl_0_r.
Qed.

Local Lemma sail_update_full_width (w : AccessWidth)
    (initial word : mword (8 * width_bytes_Z w)) :
  @update_subrange_vec_dec (8 * width_bytes_Z w) initial
    (8 * width_bytes_Z w - 1) 0 (autocast (T := mword) word) = word.
Proof.
  destruct w; cbn [width_bytes_Z Z.mul Z.sub];
    rewrite autocast_refl;
    unfold update_subrange_vec_dec; rewrite !autocast_refl;
    unfold to_word_idx; rewrite !MachineWord.cast_idx_refl;
    unfold MachineWord.update_slice, MachineWord.slice;
    first [
      change (bv_concat 8 (bv_extract 8 0 initial) (bv_concat 8 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 16 (bv_extract 16 0 initial) (bv_concat 16 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 32 (bv_extract 32 0 initial) (bv_concat 32 word (bv_extract 0 0 initial)) = word)
    | change (bv_concat 64 (bv_extract 64 0 initial) (bv_concat 64 word (bv_extract 0 0 initial)) = word) ];
    now rewrite concat_zero_hi, concat_zero_lo.
Qed.

(* Single-fragment case of [vmem_read_addr].  The caller supplies the
   generated translation/read computation and the readiness facts that keep
   the virtual wrapper on its one-fragment path.  The returned word is the
   exact packed Sail payload; the trace includes both trigger brackets. *)
Theorem sail_vmem_read_addr_single_fragment {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    (pa : ST.physaddr)
    (payload : mword (8 * width_bytes_Z w)) state state' priv post_priv paged first second
    tpriv tpaging ttranslate tpost :
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load,
      Sail.bits_of_virtaddr va, width_bytes_Z w)) (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) (width_bytes_Z w) =
    ST.returnM (first, second) ->
  (paged && (second >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle
    (Sail.translate_and_read_value va (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa, payload)) state' ttranslate ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state' post_priv state' tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type)
      (width_bytes_Z w) (Sail.bits_of_virtaddr va, payload, width_bytes_Z w)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  exists tr,
    sail_run handle (Sail.vmem_read_addr va (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      state (Values.Ok payload) state' tr /\
    tr = (tpriv ++ tpaging ++ ttranslate ++ tpost)%list.
Proof.
  intros Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread Hpost Hafter.
  (* Both paging branches use the low fragment for the entire access. *)
  exists ((tpriv ++ tpaging ++ ttranslate ++ tpost)%list). split.
  - unfold Sail.vmem_read_addr.
    replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data)))
      with true by (vm_compute; reflexivity).
    rewrite assert_exp_true_returns_defs.
    try rewrite mr_seq_return_defs.
    eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
    cbn beta iota zeta.
    rewrite Hbefore, mr_lift_return_defs, mr_bind_return_defs.
    assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
      ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
    assert (Hwidth : (width_bytes_Z w >? 0) = true) by (destruct w; reflexivity).
    destruct (Sail.is_aligned_vaddr va (width_bytes_Z w));
      try rewrite Hmisaligned;
      change (ST.not true) with false; change (ST.not false) with true;
      cbn beta iota zeta; repeat rewrite mr_seq_return_defs;
      rewrite Hsplit, mr_lift_return_defs, mr_bind_return_defs.
    all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
    all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
    all: destruct paged; cbn beta iota zeta in *; change (ST.not false) with true.
    all: try (cbn [andb] in Hsingle; rewrite Bool.andb_true_r, Hsingle).
    all: repeat first [rewrite mr_bind_return_defs | rewrite Hpure | rewrite mr_lift_return_defs |
      progress cbn beta iota zeta delta [andb]].
    all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
      Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
    all: change (0 <=? 1) with true; change (0 =? 1) with false;
      cbn beta iota zeta; try rewrite Hwidth; cbn beta iota zeta.
    all: cbn [Sail.bits_of_virtaddr]; try rewrite add_addr_zero.
    all: destruct va; cbn [Sail.bits_of_virtaddr] in *; try rewrite add_addr_zero.
    all: eapply run_lift_then_catch3; [exact no_extra | exact Hread |].
    all: cbn beta iota zeta; rewrite mr_seq_return_defs, Z.add_0_l, sail_update_full_width.
    all: rewrite mr_bind_return.
    all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
    all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta;
      rewrite Z.sub_diag; change (0 >? 0) with false.
    all: change (1 =? 1) with true; change (1 <=? 1) with true;
      change (1 + 1 <=? 1) with false;
      cbn beta iota zeta; change (0 >? 0) with false; cbn beta iota zeta;
      repeat first [rewrite mr_bind_return_defs | rewrite Hpure].
    all: rewrite <- (app_nil_r tpost); eapply run_lift_then_catch; [exact no_extra | exact Hpost |].
    all: cbn beta iota zeta.
    all: lazymatch goal with |- context[Sail.match_memory_trigger_after ?p ?t ?g] =>
      replace (Sail.match_memory_trigger_after p t g) with (ST.returnM tt) by (symmetry; exact Hafter)
    end.
    all: rewrite mr_lift_return_defs, mr_seq_return_defs; constructor.
  - reflexivity.
Qed.

Definition scalar_read_join_fragments width first
    (low : mword (8 * first)) (high : mword (8 * (width - first))) : mword (8 * width) :=
  let packed_low := @update_subrange_vec_dec (8 * width) (Sail.zeros' (8 * width))
    (8 * (0 + first) - 1) (8 * 0) (autocast low) in
  @update_subrange_vec_dec (8 * width) packed_low
    (8 * (first + (width - first)) - 1) (8 * first) (autocast high).

Theorem sail_vmem_read_addr_two_fragments {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    first (pa_low pa_high : ST.physaddr)
    (low : mword (8 * first)) (high : mword (8 * (width_bytes_Z w - first)))
    state mid final priv post_priv tpriv tpaging tlow thigh tpost :
  let width := width_bytes_Z w in
  let payload := scalar_read_join_fragments width first low high in
  0 < first < width ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width =
    ST.returnM (first, width - first) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value va first (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa_low, low)) mid tlow ->
  sail_run handle
    (Sail.translate_and_read_value
      (ST.Virtaddr (@add_vec_int 64 (Sail.bits_of_virtaddr va) first))
      (width - first) (ST.Load ST.Data) ai false false false)
    mid (Values.Ok (pa_high, high)) final thigh ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) final post_priv final tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun fragment_width => (mword 64 * mword (8 * fragment_width) * Z)%type)
      width (Sail.bits_of_virtaddr va, payload, width)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state (Values.Ok payload) final (tpriv ++ tpaging ++ tlow ++ thigh ++ tpost).
Proof.
  intros width payload Hwidth Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh Hpost Hafter.
  destruct va. cbn [Sail.bits_of_virtaddr] in *.
  unfold Sail.vmem_read_addr.
  replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data))) with true by reflexivity.
  rewrite assert_exp_true_returns_defs. try rewrite mr_seq_return_defs.
  eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
  cbn beta iota zeta. cbn [Sail.bits_of_virtaddr]. fold width.
  rewrite Hbefore, mr_lift_return_defs, mr_bind_return_defs.
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hfirst : (first >? 0) = true) by (apply Z.gtb_lt; lia).
  assert (Hsecond : (width - first >? 0) = true) by (apply Z.gtb_lt; lia).
  destruct (Sail.is_aligned_vaddr (ST.Virtaddr x) width);
    try rewrite Hmisaligned;
    change (ST.not true) with false; change (ST.not false) with true;
    cbn beta iota zeta; repeat rewrite mr_seq_return_defs;
    rewrite Hsplit, mr_lift_return_defs, mr_bind_return_defs.
  all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
  all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
  all: cbn beta iota zeta; rewrite Hsecond; change (ST.not false) with true.
  all: repeat first [rewrite mr_bind_return_defs | rewrite Hpure | rewrite mr_lift_return_defs |
    progress cbn beta iota zeta delta [andb]].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
  all: change (0 <=? 1) with true; change (0 =? 1) with false;
    cbn beta iota zeta; rewrite Hfirst; cbn beta iota zeta.
  all: cbn [Sail.bits_of_virtaddr]; try rewrite add_addr_zero.
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hlow |].
  all: cbn beta iota zeta; rewrite mr_seq_return_defs, mr_bind_return.
  all: change (0 + 1) with 1; change (Z.abs_nat (0 - 1)) with 1%nat.
  all: unfold ST.Defs.foreach_ZM_up' at 1; cbn beta iota zeta.
  all: change (1 =? 1) with true; change (1 <=? 1) with true;
    change (1 + 1 <=? 1) with false; cbn beta iota zeta.
  all: rewrite Hsecond; cbn beta iota zeta.
  all: cbn [Sail.bits_of_virtaddr].
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hhigh |].
  all: cbn beta iota zeta; rewrite mr_seq_return_defs.
  all: repeat first [rewrite mr_bind_return_defs | rewrite Hpure | progress cbn beta iota zeta].
  all: fold payload.
  all: rewrite <- (app_nil_r tpost); eapply run_lift_then_catch; [exact no_extra | exact Hpost |].
  all: cbn beta iota zeta.
  all: lazymatch goal with |- context[Sail.match_memory_trigger_after ?p ?t ?g] =>
    replace (Sail.match_memory_trigger_after p t g) with (ST.returnM tt) by (symmetry; exact Hafter)
  end.
  all: rewrite mr_lift_return_defs, mr_seq_return_defs; constructor.
Qed.

Theorem sail_vmem_read_addr_single_fragment_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : ST.virtaddr) (w : AccessWidth) (ai : ST.AccessInfo)
    state final priv paged first second outcome tpriv tpaging ttranslate :
  let width := width_bytes_Z w in
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr va, width))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr va) width = ST.returnM (first, second) ->
  (paged && (second >? 0))%bool = false ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state paged state tpaging ->
  sail_run handle (Sail.translate_and_read_value va width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final ttranslate ->
  sail_run handle (Sail.vmem_read_addr va width (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final (tpriv ++ tpaging ++ ttranslate)%list.
Proof.
  intros width Hpriv Hbefore Hmisaligned Hsplit Hsingle Hpaging Hread.
  unfold Sail.vmem_read_addr.
  replace (Bool.eqb false (Sail.is_load_reserved (ST.Load ST.Data))) with true by reflexivity.
  rewrite assert_exp_true_returns_defs. try rewrite mr_seq_return_defs.
  eapply run_lift_then_catch; [exact no_extra | exact Hpriv |].
  cbn beta iota zeta. rewrite Hbefore, mr_lift_return_defs, mr_bind_return_defs.
  assert (Hpure : forall A B E (a : A) (k : A -> ST.Defs.monad E B),
    ST.Defs.bind (ST.Defs.returnm (E := E) a) k = k a) by reflexivity.
  assert (Hwidth : (width >? 0) = true) by (destruct w; reflexivity).
  destruct (Sail.is_aligned_vaddr va width); try rewrite Hmisaligned;
    change (ST.not true) with false; change (ST.not false) with true;
    cbn beta iota zeta; repeat rewrite mr_seq_return_defs;
    rewrite Hsplit, mr_lift_return_defs, mr_bind_return_defs.
  all: cbn beta iota zeta; unfold ST.Defs.and_boolM.
  all: eapply run_lift_then_catch2; [exact no_extra | exact Hpaging |].
  all: destruct paged; cbn beta iota zeta in *; change (ST.not false) with true.
  all: try (cbn [andb] in Hsingle; rewrite Bool.andb_true_r, Hsingle).
  all: repeat first [rewrite mr_bind_return_defs | rewrite Hpure | rewrite mr_lift_return_defs |
    progress cbn beta iota zeta delta [andb]].
  all: cbn [ST.Defs.foreach_ZM_up ST.Defs.foreach_ZM_up' Z.sub Z.abs_nat
    Pos.to_nat Pos.iter_op Nat.add Sail.sys_misaligned_order_decreasing].
  all: change (0 <=? 1) with true; change (0 =? 1) with false;
    cbn beta iota zeta; try rewrite Hwidth; cbn beta iota zeta.
  all: destruct va; cbn [Sail.bits_of_virtaddr] in *; try rewrite add_addr_zero.
  all: rewrite <- (app_nil_r ttranslate).
  all: eapply run_lift_then_catch3; [exact no_extra | exact Hread |].
  all: cbn beta iota zeta; unfold ST.Defs.bind0;
    cbn [ST.Defs.catch_early_return ST.Defs.early_return ST.Defs.bind ST.Interface.iMon_bind]; constructor.
Qed.
