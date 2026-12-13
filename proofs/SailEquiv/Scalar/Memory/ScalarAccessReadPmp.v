(** * Relating successful source range protection to generated Sail PMP runs *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv
  Sv39EquivPmpScan ScalarAccessPmpScan ScalarAccessSourceGeometry ScalarAccessGeometry
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_no_denied_member checks a w allowed :
  scalar_first_denied checks = None ->
  In (a, w, allowed) checks -> allowed = true.
Proof.
  induction checks as [|[[addr width] ok] checks IH].
  - contradiction.
  - destruct ok; cbn [scalar_first_denied]; intros Hnone Hin; [|discriminate].
    destruct Hin as [Heq | Hin]; [now inversion Heq | now apply IH].
Qed.

Local Ltac scalar_pmp_use_allow Hrun acc ok Hok :=
  lazymatch type of Hrun with
  | sail_run _ _ _ ?result _ _ =>
      let Hresult := fresh "Hresult" in
      assert (Hresult : result = None) by
        (change (scalar_pmp_result acc ok = None);
         unfold scalar_pmp_result; rewrite Hok; reflexivity);
      rewrite Hresult in Hrun
  end.

Theorem sail_scalar_ram_pmp_from_source_checks_using cfg rom cs s ram pa len attrs eff
    (store : bool) :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  let acc := if store then AccStore else AccLoad in
  scalar_first_denied (scalar_physical_checks cs eff acc pa len attrs) = None ->
  exists more chunk,
    (len = S more * chunk)%nat /\ (1 <= chunk)%nat /\
    Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
      ST.returnM (Z.of_nat (S more), Z.of_nat chunk) /\
    forall i, 0 <= i < Z.of_nat (S more) ->
      exists tr, sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)))
          (Z.of_nat chunk) (pmp_sail_access acc) (pmp_sail_priv eff))
        (s, mkSailPhysicalMemory rom ram) None (s, mkSailPhysicalMemory rom ram) tr.
Proof.
  intros Hpmp Hlegal Hlen Hram acc Hallowed.
  set (w := scalar_uniform_width pa len).
  set (count := (len / width_bytes w)%nat).
  assert (Hcover : (count * width_bytes w = len)%nat) by apply scalar_uniform_width_covers.
  assert (Hcount : (1 <= count)%nat) by (destruct count; cbn in Hcover; lia).
  destruct (scalar_aligned_odd_range pa len) eqn:Hodd.
  - exists 0%nat, len. split; [lia | split; [lia |]].
    pose proof (sail_scalar_nonstandard_ram_plan cs eff acc pa len attrs Hlen Hodd Hram)
      as (Hsplit & _ & Hplan).
    split; [exact Hsplit |].
    intros i Hi. replace i with 0 by lia.
    replace (0 * Z.of_nat len) with 0 by lia.
    rewrite sail_scalar_address_offset, bv_add_Z_0.
    set (ok := pmp_check_loop (csr_pmp cs) eff (bv_unsigned pa)
      (Z.of_nat len) acc all_pmp_indices).
    assert (Hin : In (pa, w, ok) (scalar_physical_checks cs eff acc pa len attrs)).
    { rewrite Hplan. apply in_map_iff. exists 0%nat. split.
      - fold w ok. replace (Z.of_nat 0 * width_bytes_Z w) with 0 by lia.
        now rewrite sail_scalar_address_offset, bv_add_Z_0.
      - apply in_seq. fold w count. lia. }
    pose proof (scalar_no_denied_member _ _ _ _ Hallowed Hin) as Hok.
    destruct (sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram pa
      (Z.of_nat len) eff acc Hpmp Hlegal ltac:(unfold bv_modulus; cbn; lia))
      as [trace Hrun].
    scalar_pmp_use_allow Hrun acc ok Hok. now exists trace.
  - destruct (len / width_bytes w)%nat as [|more] eqn:Hcount_exact;
      unfold count in Hcover, Hcount; try rewrite Hcount_exact in Hcover, Hcount; [lia |].
    exists more, (width_bytes w). split; [lia | split].
    + destruct w; cbn [width_bytes]; lia.
    + split.
      * pose proof (sail_scalar_native_width_agrees pa len Hlen Hodd) as Hsplit.
        fold w in Hsplit. unfold width_bytes_Z in Hsplit.
        now rewrite Hcount_exact in Hsplit.
      * intros i Hi.
        set (p := @add_vec_int 64 pa (i * Z.of_nat (width_bytes w))).
        set (ok := pmp_check (csr_pmp cs) eff p w acc).
        assert (Hin : In (p, w, ok) (scalar_physical_checks cs eff acc pa len attrs)).
        { unfold scalar_physical_checks. rewrite Hodd. apply in_map_iff.
          exists (Z.to_nat i). split.
          - fold w. assert (Hp : p = bv_add_Z pa (Z.of_nat (Z.to_nat i * width_bytes w))).
            { unfold p. rewrite sail_scalar_address_offset, Nat2Z.inj_mul, Z2Nat.id by lia.
              reflexivity. }
            now rewrite <- Hp.
          - apply in_seq. fold w. rewrite Hcount_exact. lia. }
        pose proof (scalar_no_denied_member _ _ _ _ Hallowed Hin) as Hok.
        assert (Hbytes : 0 <= Z.of_nat (width_bytes w) < bv_modulus 64).
        { destruct w; cbv [bv_modulus width_bytes Z.of_nat]; lia. }
        destruct (sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram p
          (Z.of_nat (width_bytes w)) eff acc Hpmp Hlegal Hbytes) as [trace Hrun].
        scalar_pmp_use_allow Hrun acc ok Hok. now exists trace.
Qed.

Theorem sail_scalar_ram_pmp_from_source_checks cfg rom cs s ram pa len attrs eff :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccLoad pa len attrs) = None ->
  exists more chunk,
    (len = S more * chunk)%nat /\ (1 <= chunk)%nat /\
    Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
      ST.returnM (Z.of_nat (S more), Z.of_nat chunk) /\
    forall i, 0 <= i < Z.of_nat (S more) ->
      exists tr, sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)))
          (Z.of_nat chunk) (ST.Load ST.Data) (pmp_sail_priv eff))
        (s, mkSailPhysicalMemory rom ram) None (s, mkSailPhysicalMemory rom ram) tr.
Proof. exact (sail_scalar_ram_pmp_from_source_checks_using cfg rom cs s ram pa len attrs eff false). Qed.

Theorem sail_scalar_ram_store_pmp_from_source_checks cfg rom cs s ram pa len attrs eff :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  (1 <= len <= 8)%nat ->
  pma_mem_type attrs = MainMemory ->
  scalar_first_denied (scalar_physical_checks cs eff AccStore pa len attrs) = None ->
  exists more chunk,
    (len = S more * chunk)%nat /\ (1 <= chunk)%nat /\
    Sail.split_misaligned (ST.Physaddr pa) (Z.of_nat len) 0 ST.CanSplit =
      ST.returnM (Z.of_nat (S more), Z.of_nat chunk) /\
    forall i, 0 <= i < Z.of_nat (S more) ->
      exists tr, sail_run (sail_scalar_physical_effects cfg)
        (Sail.pmpCheck (ST.Physaddr (@add_vec_int 64 pa (i * Z.of_nat chunk)))
          (Z.of_nat chunk) (ST.Store ST.Data) (pmp_sail_priv eff))
        (s, mkSailPhysicalMemory rom ram) None (s, mkSailPhysicalMemory rom ram) tr.
Proof. exact (sail_scalar_ram_pmp_from_source_checks_using cfg rom cs s ram pa len attrs eff true). Qed.
