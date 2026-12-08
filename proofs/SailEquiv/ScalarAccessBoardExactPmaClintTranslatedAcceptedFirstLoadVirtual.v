(** * Generated late faults after the accepted first CLINT word *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Hart.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun ScalarAccessGeometry
  ScalarAccessVirtualRead ScalarAccessVirtualReadSplitFault.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_paged_two_range_split (va : vaddr) w len second :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  0 < Z.of_nat len < width_bytes_Z w /\
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (Z.of_nat len, width_bytes_Z w - Z.of_nat len) /\
  second = (@add_vec_int 64 va (Z.of_nat len), (width_bytes w - len)%nat).
Proof.
  unfold scalar_virtual_ranges.
  cbn [andb].
  set (room := 4096 - bv_unsigned va mod 4096).
  destruct (room <? Z.of_nat (width_bytes w)) eqn:Hspill; [|discriminate].
  intro Hplan.
  assert (Hpos : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hlen : Z.to_nat room = len) by congruence.
  assert (Hroom : room = Z.of_nat len).
  { rewrite <- Hlen. symmetry. now apply Z2Nat.id, Z.lt_le_incl. }
  assert (Hwidth : 1 <= width_bytes_Z w <= 8) by (destruct w; cbv [width_bytes_Z width_bytes]; lia).
  change (Z.of_nat (width_bytes w)) with (width_bytes_Z w) in Hspill.
  apply Z.ltb_lt in Hspill.
  split; [lia|].
  split.
  - pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    rewrite Z.min_r in Hsplit by lia. now rewrite Hroom in Hsplit.
  - pose proof (f_equal (fun ranges => nth 1 ranges (va, 0%nat)) Hplan) as Hsecond.
    change ((bv_add_Z va room, (width_bytes w - Z.to_nat room)%nat) = second) in Hsecond.
    rewrite Hlen, Hroom in Hsecond.
    rewrite (sail_scalar_address_offset va (Z.of_nat len)).
    symmetry. exact Hsecond.
Qed.

Lemma scalar_paged_w8_first_four_split (va : vaddr) second :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  @Sail.split_on_page_boundary 64 va 8 = ST.returnM (4, 4) /\
  second = (@add_vec_int 64 va 4, 4%nat).
Proof.
  intro Hplan.
  exact (proj2 (scalar_paged_two_range_split va W8 4%nat second Hplan)).
Qed.

Theorem sail_clint_translated_first_word_read_high_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : vaddr) second (ai : ST.AccessInfo) (pa : ST.physaddr)
    (low : mword 32) state mid final priv outcome tpriv tpaging tlow thigh :
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv (ST.TriggerAddress (ST.TriggerAddress_Load, va, 8))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa, low)) mid tlow ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr (fst second)) 4 (ST.Load ST.Data) ai false false false)
    mid (Values.Err outcome) final thigh ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
    state (Values.Err outcome) final (tpriv ++ tpaging ++ tlow ++ thigh).
Proof.
  intros Hplan Hpriv Hbefore Hmisaligned Hpaging Hlow Hhigh.
  destruct (scalar_paged_w8_first_four_split va second Hplan) as [Hsplit ->].
  exact (sail_vmem_read_addr_two_fragments_high_fault handle no_extra
    (ST.Virtaddr va) W8 ai 4 pa low state mid final priv outcome tpriv tpaging tlow thigh
    ltac:(cbv [width_bytes_Z width_bytes]; lia) Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh).
Qed.

Theorem sail_clint_translated_first_range_read_fault {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : vaddr) w len second (ai : ST.AccessInfo)
    state final priv outcome tpriv tpaging tlow :
  scalar_virtual_ranges true va w = [(va, len); second] ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, va, width_bytes_Z w))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) (Z.of_nat len) (ST.Load ST.Data)
    ai false false false) state (Values.Err outcome) final tlow ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data)
    ai false false false) state (Values.Err outcome) final (tpriv ++ tpaging ++ tlow).
Proof.
  intros Hplan Hpriv Hbefore Hmisaligned Hpaging Hlow.
  destruct (scalar_paged_two_range_split va w len second Hplan) as (Hwidth & Hsplit & _).
  exact (sail_vmem_read_addr_two_fragments_low_fault handle no_extra
    (ST.Virtaddr va) w ai (Z.of_nat len) state final priv outcome tpriv tpaging tlow
    Hwidth Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow).
Qed.

Theorem sail_clint_translated_first_word_read_high_success {S}
    (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (va : vaddr) second (ai : ST.AccessInfo) (pa_low pa_high : ST.physaddr)
    (low high : mword 32) state mid final priv post_priv tpriv tpaging tlow thigh tpost :
  let payload := scalar_read_join_fragments 8 4 low high in
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) state priv state tpriv ->
  Sail.match_memory_trigger_before priv (ST.TriggerAddress (ST.TriggerAddress_Load, va, 8))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Load ST.Data) false = None ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai)) state true state tpaging ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr va) 4 (ST.Load ST.Data) ai false false false)
    state (Values.Ok (pa_low, low)) mid tlow ->
  sail_run handle (Sail.translate_and_read_value (ST.Virtaddr (fst second)) 4 (ST.Load ST.Data) ai false false false)
    mid (Values.Ok (pa_high, high)) final thigh ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) final post_priv final tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun fragment_width => (mword 64 * mword (8 * fragment_width) * Z)%type)
      8 (va, payload, 8))) (Sail.access_is_gva ai) = ST.returnM tt ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
    state (Values.Ok payload) final (tpriv ++ tpaging ++ tlow ++ thigh ++ tpost).
Proof.
  intros payload Hplan Hpriv Hbefore Hmisaligned Hpaging Hlow Hhigh Hpost Hafter.
  destruct (scalar_paged_w8_first_four_split va second Hplan) as [Hsplit ->].
  exact (sail_vmem_read_addr_two_fragments handle no_extra
    (ST.Virtaddr va) W8 ai 4 pa_low pa_high low high state mid final priv post_priv
    tpriv tpaging tlow thigh tpost ltac:(cbv [width_bytes_Z width_bytes]; lia)
    Hpriv Hbefore Hmisaligned Hsplit Hpaging Hlow Hhigh Hpost Hafter).
Qed.
