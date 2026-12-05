From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import CSR PMP Sv39.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter Sv39EquivPteRead
  Sv39EquivWalkRun Sv39EquivWalkBody PmpEquiv PmpEquivTor PmpEquivTorRun
  PmpEquivTorComplete MemComposition.

Import Sv39EquivWalkRun Sv39EquivWalkBody.
Import ListNotations.
Open Scope Z_scope.

(** The ordinary RAM page-table read under a supervisor-readable TOR entry. *)

Local Lemma pte_and_plain_access_disjoint base size mr :
  plain_ram_read_access base size mr <> None ->
  pte_ram_read_access base size mr = None.
Proof.
  unfold plain_ram_read_access, plain_read_kind, pte_ram_read_access.
  destruct (SI.MemReq.access_kind mr); try reflexivity.
  match goal with pair : (_ * _)%type |- _ => destruct pair end.
  match goal with rk : ST.read_kind |- _ => destruct rk end; try reflexivity.
  match goal with acc : ST.MemoryAccessType _ |- _ => destruct acc end; try reflexivity.
  all: repeat match goal with payload : ST.mem_payload |- _ => destruct payload end;
    try reflexivity; contradiction.
Qed.

Local Lemma plain_read_effect_no_pte base size A (oc : SI.outcome _ A) sr v sr' :
  registers_and_ram_reads base size A oc sr = Some (v, sr') ->
  registers_and_pte_reads base size A oc sr = Some (v, sr') /\
  pte_ram_read_txns base size (SI.IEvent oc v) = [].
Proof.
  destruct sr as [s ram]. destruct oc; intro H; try solve [split; [exact H | reflexivity]].
  cbn [registers_and_ram_reads with_plain_ram_reads] in H.
  assert (Hp : pte_ram_read_access base size mr = None).
  { apply pte_and_plain_access_disjoint. intro Heq. rewrite Heq in H. discriminate. }
  split.
  - cbn [registers_and_pte_reads with_pte_ram_reads]. rewrite Hp. exact H.
  - destruct v as [[data tags]|err]; cbn [pte_ram_read_txns]; [rewrite Hp |]; reflexivity.
Qed.

Lemma plain_read_run_no_pte base size A (m : ST.M A) sr v sr' tr :
  sail_run (registers_and_ram_reads base size) m sr v sr' tr ->
  sail_run (registers_and_pte_reads base size) m sr v sr' tr /\
  ptw_read_txns base size tr = [].
Proof.
  induction 1 as [|T oc k s0 answer s1 r s2 trace Hhandle Hrun [IH Hp]].
  - split; constructor.
  - apply plain_read_effect_no_pte in Hhandle as [Hhandle Hevent].
    split.
    + econstructor; eassumption.
    + change (pte_ram_read_txns base size (SI.IEvent oc answer) ++
        ptw_read_txns base size trace = []). now rewrite Hevent, Hp.
Qed.

Local Lemma sail_pmp_pte_tor0 st base size s ram pa :
  R_pmp_tor0 st s ->
  pmp_perm_ok (sail_pmpcfg s 0) AccLoad = true ->
  bv_unsigned pa + 8 <= 4 * bv_unsigned (sail_pmpaddr s 0) ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor)
      (s, ram) None (s, ram) tr.
Proof.
  intros Htor Hperm Hfit Hnowrap.
  change (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.Data) ST.Supervisor)
    with (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.Load ST.PageTableEntry) ST.Supervisor).
  pose proof (sail_pmpCheck_tor0_full_runs st base size s ram pa W8 PrivS AccLoad Htor Hperm)
    as Hrun.
  rewrite !uint_bv_unsigned64 in Hrun.
  apply Hrun; assumption.
Qed.

Local Lemma assert_true_returns8 msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma bind_return_pte {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

Local Lemma sail_check_pma_pte_aligned base size s ram (pa : paddr) r :
  Z.rem (@bv_unsigned 64%N pa) 8 = 0 ->
  Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pa) 8 = Some r ->
  ST.PMA_supports_pte_read (ST.PMA_Region_attributes r) = true ->
  exists tr,
    sail_run (registers_and_ram_reads base size)
      (Sail.check_pma_with_pmp_priority (ST.Load ST.PageTableEntry) ST.PBMT_PMA ST.Supervisor (ST.Physaddr pa) 8 false)
      (s, ram)
      (Values.Ok {| ST.Phys_Mem_Access_Info_splittable := ST.CannotSplit;
                    ST.Phys_Mem_Access_Info_granule_size_exp := 0 |})
      (s, ram) tr.
Proof.
  intros Hrem Hmatch Hread.
  unfold Sail.check_pma_with_pmp_priority, Sail.pmaCheck.
  eexists.
  eapply sail_run_bind.
  - eapply run_lift_then_catch; [intros; reflexivity | econstructor; [reflexivity | constructor] |].
    rewrite Hmatch. destruct r as [r_base r_size r_attr r_valid].
    cbn beta iota zeta. cbn [ST.PMA_Region_attributes] in Hread.
    rewrite mr_bind_return. cbn [Sail.override_PMA].
    rewrite assert_true_returns8, mr_lift_return, mr_bind_return.
    rewrite Hread. cbn [ST.not].
    unfold Sail.mag_pma_check.
    replace (Sail.is_mag_applicable_access (ST.Load ST.PageTableEntry) 8)
      with (ST.returnM false) by reflexivity.
    rewrite bind_return_pte.
    unfold Sail.is_aligned_paddr.
    change (if 64 =? 32 then 34 else 64) with 64 in *.
    rewrite uint_bv_unsigned64, Hrem. cbn [Z.eqb orb].
    rewrite mr_lift_return, mr_bind_return. constructor.
  - cbn beta iota. constructor.
Qed.

(** The Sail checks use the installed PMA regions, a fully matching TOR
    entry allowing supervisor reads, and an address outside MMIO. *)
Record sail_pte_ram_profile (base size : Z) (pmp : PmpState)
    (s : ST.regstate) (pa : paddr) : Prop := {
  pte_ram_range : range_contains base size pa W8 = true;
  pte_ram_pma : exists region,
    Sail.matching_pma_region (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) 8 = Some region /\
    ST.PMA_supports_pte_read (ST.PMA_Region_attributes region) = true;
  pte_ram_tor : R_pmp_tor0 pmp s;
  pte_ram_tor_read : pmp_perm_ok (sail_pmpcfg s 0) AccLoad = true;
  pte_ram_tor_fit : bv_unsigned pa + 8 <= 4 * bv_unsigned (sail_pmpaddr s 0);
  pte_ram_no_htif : ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None;
  pte_ram_no_clint : bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + 8;
  pte_ram_no_sig : bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + 8
}.

Theorem sail_read_pte_ram_profile base size pmp s ram pa :
  sail_pte_ram_profile base size pmp s pa ->
  Z.rem (bv_unsigned pa) 8 = 0 ->
  bv_unsigned pa + 8 < 2 ^ 64 ->
  exists tr,
    sail_run (registers_and_pte_reads base size) (Sail.read_pte (ST.Physaddr pa) 8)
      (s, ram) (Values.Ok (pte_read_payload ram pa)) (s, ram) tr /\
    ptw_read_txns base size tr = [pte_read_txn ram pa].
Proof.
  intros [Hrange (region & Hmatch & Hpteread) Htor Hperm Hfit Hhtif Hclint Hsig] Hrem Hnowrap.
  destruct (sail_check_pma_pte_aligned base size s ram pa region Hrem Hmatch Hpteread)
    as [tp Hpma].
  destruct (sail_pmp_pte_tor0 pmp base size s ram pa Htor Hperm Hfit Hnowrap)
    as [tpp Hpmp].
  destruct (sail_within_mmio_readable_non_mmio_width base size s ram pa 8
    ltac:(lia) Hhtif Hclint Hsig) as [tm Hmmio].
  apply plain_read_run_no_pte in Hpma as [Hpma Htp].
  apply plain_read_run_no_pte in Hpmp as [Hpmp Htpp].
  apply plain_read_run_no_pte in Hmmio as [Hmmio Htm].
  eexists. split.
  - eapply sail_read_pte_exact; try eassumption.
    apply sail_split_misaligned_aligned8; exact Hrem.
  - repeat rewrite ptw_read_txns_app.
    rewrite Htp, Htpp, Htm. cbn [app]. now apply ptw_read_txns_single.
Qed.

Lemma sv39_pte_address_properties va level (table : mword 44) :
  let pa := sv39_walk_pte_address va level table in
  paddr_valid pa = true /\ Z.rem (bv_unsigned pa) 8 = 0 /\ bv_unsigned pa + 8 < 2 ^ 64.
Proof.
  cbv zeta.
  assert (Hvpn : 0 <= va_vpn_idx va level < 2 ^ 9).
  { destruct level as [|[|[|level]]]; apply (bv_unsigned_in_range 9). }
  assert (Htable : 0 <= bv_unsigned table < 2 ^ 44) by apply (bv_unsigned_in_range 44).
  pose proof (pte_addr_small_bound _ _ Htable Hvpn) as Hbound.
  unfold sv39_walk_pte_address. rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpa : bv_unsigned (Z_to_bv 64 (bv_unsigned table * 2 ^ 12 + 8 * va_vpn_idx va level)) =
    bv_unsigned table * 2 ^ 12 + 8 * va_vpn_idx va level).
  { rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity |].
    change (bv_modulus 64) with (2 ^ 64). lia. }
  split.
  - unfold paddr_valid. apply bool_decide_true. now rewrite Hpa.
  - rewrite Hpa. split; [|lia].
    replace (bv_unsigned table * 2 ^ 12 + 8 * va_vpn_idx va level)
      with ((512 * bv_unsigned table + va_vpn_idx va level) * 8) by ring.
    apply Z.rem_mul. lia.
Qed.

(** The checked read certificate consumed by the recursive Sv39 theorems.
    The platform's matching region supplies RocqVM's two PTW PMA bits. *)
Theorem sv39_paired_pte_read_ram_profile cfg cs base size va s ram level table :
  let pa := sv39_walk_pte_address va level table in
  sail_pte_ram_profile base size (csr_pmp cs) s pa ->
  lookup_pma (cfg_regions cfg) pa 8 = Some pma_ram_attrs ->
  sv39_paired_pte_read cfg cs base size va s ram level table (pte_read_payload ram pa).
Proof.
  intros pa Hprofile Hregion.
  destruct (sv39_pte_address_properties va level table) as (Hvalid & Halign & Hnowrap).
  constructor.
  - rewrite (pmp_check_tor0_sail _ _ _ _ _ _ (pte_ram_tor _ _ _ _ _ Hprofile)).
    unfold pmp_tor0_sail_decide.
    rewrite shiftl_bv_unsigned2, uint_bv_unsigned64.
    rewrite sail_pmpRangeMatch_full.
    + exact (pte_ram_tor_read _ _ _ _ _ Hprofile).
    + apply (proj1 (bv_unsigned_in_range 64 _)).
    + reflexivity.
    + exact (pte_ram_tor_fit _ _ _ _ _ Hprofile).
  - unfold pma_check_access, pma_check_range. rewrite Hvalid.
    change (width_bytes_Z W8) with 8. unfold pa in Hregion. rewrite Hregion. discriminate.
  - exact (sail_read_pte_ram_profile _ _ _ _ _ _ Hprofile Halign Hnowrap).
Qed.
