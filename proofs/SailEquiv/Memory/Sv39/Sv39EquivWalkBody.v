From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import RAM Interface.
From RocqVM.ISA Require Import Sv39 CSR PMP.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  RamReadAdapter Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun Sv39EquivSuperpage Sv39EquivAddress.

Import ListNotations.
Import Sv39Equiv Sv39EquivValidity Sv39EquivValidityRun
  Sv39EquivPteRead Sv39EquivPtw Sv39EquivWalkRun Sv39EquivSuperpage Sv39EquivAddress.
Open Scope Z_scope.

Local Lemma assert_true_returns msg :
  ST.Defs.assert_exp' (E := ST.exception) true msg = ST.returnM eq_refl.
Proof. reflexivity. Qed.

Local Lemma register_trace_has_no_pte_reads base size A (m : ST.M A) s x s' tr :
  sail_run (with_registers reject_effects) m s x s' tr ->
  ptw_read_txns base size tr = [].
Proof.
  induction 1 as [|T oc k st value sm result finish trace Hhandle Hrun IH].
  - reflexivity.
  - destruct oc; try discriminate Hhandle; exact IH.
Qed.

Lemma s_stage_validity_run base size s ram pte :
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  exists ti,
    sail_run (registers_and_pte_reads base size)
      (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage)
      (s, ram) (negb (vm_pte_valid pte)) (s, ram) ti /\
    ptw_read_txns base size ti = [].
Proof.
  intros Hsse Hpbmt.
  destruct (pte_is_invalid_sail_run pte s Hsse Hpbmt) as [ti Hi].
  rewrite sail_invalid_profile_core_eq in Hi.
  assert (Hipair : sail_run (registers_and_pte_reads base size)
    (Sail.pte_is_invalid (flags_of pte) (ext_of pte) ST.S_Stage)
    (s, ram) (negb (vm_pte_valid pte)) (s, ram) ti).
  { apply (sail_run_embed (with_registers reject_effects) (registers_and_pte_reads base size) (fun s' => (s', ram))) in Hi; [exact Hi|].
    intros U oc st ans st' H. destruct oc; try discriminate H;
      cbn [with_registers registers_and_pte_reads with_pte_ram_reads
        registers_and_ram_reads with_registers_and_bus] in *;
      injection H as <- <-; reflexivity. }
  exists ti. split; [exact Hipair|].
  eapply register_trace_has_no_pte_reads. exact Hi.
Qed.

Local Ltac run_s_stage_read Hread :=
  cbn [Sail._rec_pt_walk Sail.ptw_start_callback Sail.__id Sail.xlen Sail.pagesize_bits];
  do 2 (
    lazymatch goal with
    | |- sail_run _ (ST.Defs.catch_early_return
        (ST.Defs.bind (ST.Defs.liftR (ST.Defs.assert_exp' ?flag ?msg)) _)) _ _ _ _ =>
      change flag with true;
      rewrite (assert_true_returns msg), mr_lift_return, mr_bind_return;
      cbn beta iota zeta
    end);
  rewrite translate_PTE_addr_s_stage, mr_lift_return, mr_bind_return;
  cbn beta iota zeta;
  repeat rewrite mr_bind_return;
  eapply run_lift_then_catch; [intros; reflexivity | exact Hread |];
  cbn beta iota zeta.

(** Execute the actual S-stage walker through its checked PTE read and
    invalid-PTE return. The validity guard reads registers only, preserving
    the PTE-read projection of the supplied read trace. *)
Theorem sail_sv39_rec_invalid_run base size va table level access priv mxr do_sum
    s ram pte tr_read :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  vm_pte_valid pte = false ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
      (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hsse Hpbmt Hinvalid Hread.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hinvalid in Hipair. change (negb false) with true in Hipair.
  exists (tr_read ++ ti)%list. split.
  2: now rewrite ptw_read_txns_app, Hti, app_nil_r.
  intros global acc.
  destruct level as [|[|[|level]]]; [| | | lia].
  all: destruct acc; run_s_stage_read Hread.
  all: lazymatch goal with
       | |- context [Z.gtb ?current 0] =>
         let positive := eval compute in (Z.gtb current 0) in
         change (Z.gtb current 0) with positive
       end.
  all: try rewrite svnapot_disabled, mr_lift_return.
  all: unfold ST.Defs.and_boolM at 1.
  all: rewrite mr_bind_return.
  all: cbn beta iota zeta.
  all: lazymatch goal with
  | |- sail_run _ (ST.Defs.catch_early_return (ST.Defs.bind (if ?test then _ else _) _)) _ _ _ _ =>
    destruct test
  end.
  all: rewrite ?mr_bind_return, ?mr_bind_returnm;
    cbn beta iota zeta;
    try (unfold ST.Defs.and_boolM at 1; rewrite mr_bind_return; cbn beta iota zeta; rewrite mr_bind_returnm);
    unfold ST.Defs.or_boolM at 1;
    rewrite <- (app_nil_r ti).
  all: eapply run_lift_then_catch2;
    [ intros; reflexivity | exact Hipair |
      cbn beta iota zeta; repeat rewrite mr_bind_return; constructor ].
Qed.

(** Execute the actual S-stage walker through its checked PTE read and
    invalid-PTE return. The validity guard reads registers only, preserving
    the PTE-read projection of the supplied read trace. *)
Theorem sail_sv39_invalid_run base size va table level access priv mxr do_sum s ram pte tr_read :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  vm_pte_valid pte = false ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hsse Hpbmt Hinvalid Hread.
  destruct (sail_sv39_rec_invalid_run base size va table level access priv mxr do_sum
    s ram pte tr_read Hlevel Hsse Hpbmt Hinvalid Hread) as [tr [Hrun Htrace]].
  exists tr. split; [apply Hrun|exact Htrace].
Qed.

Theorem sv39_invalid_pte_step_agrees cfg cs vm_priv vm_access
    base size va table level access priv mxr do_sum s ram pte tr_read :
  (level < 3)%nat ->
  let pa := Z_to_bv 64 (Z.shiftl (bv_unsigned table) 12 + 8 * va_vpn_idx va level) in
  pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = true ->
  pma_check_access cfg pa W8 AccLoad false true <> None ->
  pte_is_valid_shape pte = false ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr pa) 8) (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  ptw_read_txns base size tr_read = [(BusLoad pa W8 RPTW, BusOk pte)] ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    [(BusLoad pa W8 RPTW, BusOk pte)] None (Some (page_fault_exc vm_access)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr /\
    sail_ptw_trace_agrees base size (registers_and_pte_reads base size)
      (@to_sail_word 27 (va_vpn va)) va access priv mxr do_sum table s ram
      level (bv_unsigned table) [(BusLoad pa W8 RPTW, BusOk pte)] tr.
Proof.
  intros Hlevel pa Hpmp Hpma Hshape Hsse Hpbmt Hread Hproj.
  split; [now apply PTW_InvalidPte|].
  assert (Hpa : sail_pte_addr (Z.of_nat level) va table = pa).
  { unfold pa. destruct level as [|[|[|level]]]; try lia.
    - apply sail_pte_addr0_eq.
    - apply sail_pte_addr1_eq.
    - apply sail_pte_addr2_eq. }
  assert (Hinvalid : vm_pte_valid pte = false).
  { unfold vm_pte_valid. now rewrite Hshape. }
  rewrite <- Hpa in Hread.
  destruct (sail_sv39_invalid_run base size va table level access priv mxr do_sum
    s ram pte tr_read Hlevel Hsse Hpbmt Hinvalid Hread) as [tr [Hrun Htrace]].
  exists tr. split; [exact Hrun|].
  eapply SailPtwLeaf; [exact Hrun|].
  now rewrite Htrace.
Qed.

Local Lemma s_stage_catch_lift base size R (m : ST.M R) s v s' tr :
  sail_run (registers_and_pte_reads base size) m s v s' tr ->
  sail_run (registers_and_pte_reads base size)
    (ST.Defs.catch_early_return (ST.Defs.liftR m)) s v s' tr.
Proof.
  induction 1 as [|T oc k st value sm result finish trace Hhandle Hrun IH].
  - constructor.
  - destruct oc; try discriminate Hhandle.
    all: cbn [ST.Defs.catch_early_return ST.Defs.liftR ST.Defs.try_catch
      ST.Defs.bind ST.Interface.iMon_bind].
    all: econstructor; [exact Hhandle | exact IH].
Qed.

Lemma valid_pte_napot_test pte :
  vm_pte_valid pte = true ->
  @eq_vec 1 (Sail._get_PTE_Ext_N (ext_of pte)) ('b"1") = false.
Proof.
  intro Hvalid.
  apply vm_pte_valid_shape in Hvalid. unfold pte_is_valid_shape in Hvalid.
  apply Bool.andb_true_iff in Hvalid as [Hvalid _].
  apply Bool.andb_true_iff in Hvalid as [_ Hzero].
  rewrite (reserved_true_ext_zero pte Hzero).
  reflexivity.
Qed.

Definition sail_sv39_next_table (pte : word64) : mword 44 :=
  autocast (@Sail.PPN_of_PTE 64 (@to_sail_word 64 pte)).

Local Ltac run_s_stage_valid_guard pte Hvalid Hrun :=
  unfold ST.Defs.and_boolM at 1;
  rewrite mr_bind_return;
  cbn beta iota zeta;
  lazymatch goal with
  | |- sail_run _ (ST.Defs.catch_early_return (ST.Defs.bind (if ?test then _ else _) _)) _ _ _ _ =>
    replace test with false by (symmetry; exact (valid_pte_napot_test pte Hvalid))
  end;
  cbn iota;
  rewrite mr_bind_returnm;
  cbn beta;
  unfold ST.Defs.or_boolM at 1;
  eapply run_lift_then_catch2; [intros; reflexivity | exact Hrun |];
  cbn beta iota zeta;
  rewrite mr_bind_return;
  cbn beta iota zeta.

Local Ltac select_nonleaf Hnonleaf :=
  lazymatch goal with
  | |- context [if Sail.pte_is_non_leaf ?flags then _ else _] =>
    replace (Sail.pte_is_non_leaf flags) with true by (symmetry; exact Hnonleaf)
  end;
  cbn iota.

Theorem sail_sv39_rec_nonleaf_run_global base size va table level access priv mxr do_sum
    s ram pte tr_read tr_next
    (result_at : bool -> Values.result (ST.PTW_Output 39 * unit) (ST.PTW_Error * unit)) :
  (level < 2)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  vm_pte_valid pte = true ->
  Sail.pte_is_non_leaf (flags_of pte) = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat (S level)) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  (forall next_global (next_acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
    sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        (sail_sv39_next_table pte) (Z.of_nat level) next_global
        ST.S_Stage tt (Z.of_nat level) next_acc)
      (s, ram) (result_at next_global) (s, ram) tr_next) ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat (S level))),
    sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat (S level)) global ST.S_Stage tt (Z.of_nat (S level)) acc)
      (s, ram) (result_at (global ||
        @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1"))) (s, ram) tr) /\
    ptw_read_txns base size tr = (ptw_read_txns base size tr_read ++
      ptw_read_txns base size tr_next)%list.
Proof.
  intros Hlevel Hsse Hpbmt Hvalid Hnonleaf Hread Hnext.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hvalid in Hipair. change (negb true) with false in Hipair.
  exists (tr_read ++ ti ++ tr_next)%list. split.
  2: now rewrite !ptw_read_txns_app, Hti.
  intros global acc.
  destruct level as [|[|level]]; [| |lia].
  all: destruct acc; run_s_stage_read Hread.
  all: lazymatch goal with
       | |- context [Z.gtb ?current 0] => change (Z.gtb current 0) with true
       end.
  all: run_s_stage_valid_guard pte Hvalid Hipair; select_nonleaf Hnonleaf.
  all: apply s_stage_catch_lift, Hnext.
Qed.

Theorem sail_sv39_rec_nonleaf_run base size va table level access priv mxr do_sum
    s ram pte tr_read tr_next res :
  (level < 2)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  vm_pte_valid pte = true ->
  Sail.pte_is_non_leaf (flags_of pte) = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat (S level)) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  (forall next_global (next_acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
    sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        (sail_sv39_next_table pte) (Z.of_nat level) next_global
        ST.S_Stage tt (Z.of_nat level) next_acc)
      (s, ram) res (s, ram) tr_next) ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat (S level))),
    sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat (S level)) global ST.S_Stage tt (Z.of_nat (S level)) acc)
      (s, ram) res (s, ram) tr) /\
    ptw_read_txns base size tr = (ptw_read_txns base size tr_read ++
      ptw_read_txns base size tr_next)%list.
Proof.
  exact (sail_sv39_rec_nonleaf_run_global base size va table level access priv mxr do_sum
    s ram pte tr_read tr_next (fun _ => res)).
Qed.

Theorem sail_sv39_rec_nonleaf_at_zero_run base size va table access priv mxr do_sum
    s ram pte tr_read :
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  vm_pte_valid pte = true ->
  Sail.pte_is_non_leaf (flags_of pte) = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr 0 va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) 0),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
          table 0 global ST.S_Stage tt 0 acc)
        (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hsse Hpbmt Hvalid Hnonleaf Hread.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hvalid in Hipair. change (negb true) with false in Hipair.
  exists (tr_read ++ ti)%list. split.
  2: now rewrite ptw_read_txns_app, Hti, app_nil_r.
  intros global acc. destruct acc. run_s_stage_read Hread.
  change (Z.gtb 0 0) with false.
  rewrite <- (app_nil_r ti).
  run_s_stage_valid_guard pte Hvalid Hipair. select_nonleaf Hnonleaf.
  constructor.
Qed.

Theorem sail_sv39_rec_misaligned_run base size va table level access priv mxr do_sum
    s ram pte tr_read :
  (0 < level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = false ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_Misaligned tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hsse Hpbmt Hshape Hleaf Halign Hread.
  assert (Hvalid : vm_pte_valid pte = true).
  { unfold vm_pte_valid. now rewrite Hshape, Hleaf. }
  assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = false).
  { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
    now apply Bool.negb_true_iff in Hleaf. }
  assert (Hmis : generated_ptw_misaligned (level_of_nat level) pte = true)
    by now rewrite generated_ptw_misaligned_eq, Halign.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hvalid in Hipair. change (negb true) with false in Hipair.
  exists (tr_read ++ ti)%list. split.
  2: now rewrite ptw_read_txns_app, Hti, app_nil_r.
  intros global acc. destruct level as [|[|[|level]]]; try lia.
  all: destruct acc; run_s_stage_read Hread.
  all: lazymatch goal with
       | |- context [Z.gtb ?current 0] => change (Z.gtb current 0) with true
       end.
  all: rewrite <- (app_nil_r ti); run_s_stage_valid_guard pte Hvalid Hipair.
  all: lazymatch goal with
       | |- context [if Sail.pte_is_non_leaf ?flags then _ else _] =>
         replace (Sail.pte_is_non_leaf flags) with false by (symmetry; exact Hnonleaf)
       end.
  all: cbn iota.
  all: lazymatch goal with
       | |- context [if neq_vec ?slice ?zero then _ else _] =>
         replace (neq_vec slice zero) with true by (symmetry; exact Hmis)
       end.
  all: constructor.
Qed.

Theorem sail_sv39_rec_no_access_run base size va table level access priv mxr do_sum
    s ram fault tr_read :
  (level < 3)%nat ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Err fault) (s, ram) tr_read ->
  forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
    sail_run (registers_and_pte_reads base size)
      (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
      (s, ram) (Values.Err (ST.PTW_No_Access tt, tt)) (s, ram) tr_read.
Proof.
  intros Hlevel Hread global acc.
  rewrite <- (app_nil_r tr_read).
  destruct level as [|[|[|level]]]; try lia.
  all: destruct acc; run_s_stage_read Hread; constructor.
Qed.

Lemma sail_sv39_next_table_unsigned pte :
  bv_unsigned (sail_sv39_next_table pte) = pte_ppn pte.
Proof.
  unfold sail_sv39_next_table. rewrite autocast_refl.
  apply sail_ptw_next_table_ppn.
Qed.

Definition sv39_walk_pte_address (va : vaddr) (level : nat) (table : mword 44) : paddr :=
  Z_to_bv 64 (Z.shiftl (bv_unsigned table) 12 + 8 * va_vpn_idx va level).

Record sv39_paired_pte_read cfg cs base size va s ram level table pte : Prop := {
  sv39_walk_pmp : pmp_check (csr_pmp cs) PrivS (sv39_walk_pte_address va level table)
    W8 AccLoad = true;
  sv39_walk_pma : pma_check_access cfg (sv39_walk_pte_address va level table)
    W8 AccLoad false true <> None;
  sv39_walk_read : exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.read_pte (ST.Physaddr (sv39_walk_pte_address va level table)) 8)
      (s, ram) (Values.Ok pte) (s, ram) tr /\
    ptw_read_txns base size tr = [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW,
                                   BusOk pte)]
}.

(** A chain of checked reads that follows valid nonleaf PTEs and terminates
    at a fault. The indices carry the exact transactions and Sail fault. *)
Inductive sv39_fault_walk_reads cfg cs base size va s ram :
    nat -> mword 44 -> list BusTxn -> ST.PTW_Error -> Prop :=
| Sv39InvalidReadsEnd level table pte :
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = false ->
    sv39_fault_walk_reads cfg cs base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] (ST.PTW_Invalid_PTE tt)
| Sv39InvalidReadsReserved level table pte :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    (pte_D pte = true \/ pte_A pte = true \/ pte_U pte = true) ->
    sv39_fault_walk_reads cfg cs base size va s ram (S level) table
      [(BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte)] (ST.PTW_Invalid_PTE tt)
| Sv39InvalidReadsNonLeafAtZero table pte :
    sv39_paired_pte_read cfg cs base size va s ram 0 table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    sv39_fault_walk_reads cfg cs base size va s ram 0 table
      [(BusLoad (sv39_walk_pte_address va 0 table) W8 RPTW, BusOk pte)] (ST.PTW_Invalid_PTE tt)
| Sv39FaultReadsMisaligned level table pte :
    (0 < level)%nat ->
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = false ->
    sv39_fault_walk_reads cfg cs base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)]
      (ST.PTW_Misaligned tt)
| Sv39FaultReadsNoAccess level table fault tr :
    let pa := sv39_walk_pte_address va level table in
    (pmp_check (csr_pmp cs) PrivS pa W8 AccLoad = false \/
     pma_check_access cfg pa W8 AccLoad false true = None) ->
    sail_run (registers_and_pte_reads base size)
      (Sail.read_pte (ST.Physaddr pa) 8) (s, ram) (Values.Err fault) (s, ram) tr ->
    ptw_read_txns base size tr = [] ->
    sv39_fault_walk_reads cfg cs base size va s ram level table [] (ST.PTW_No_Access tt)
| Sv39FaultReadsNext level table pte next fault :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_fault_walk_reads cfg cs base size va s ram level (sail_sv39_next_table pte) next fault ->
    sv39_fault_walk_reads cfg cs base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: next) fault.


Definition sv39_invalid_walk_reads cfg cs base size va s ram level table txns : Prop :=
  sv39_fault_walk_reads cfg cs base size va s ram level table txns (ST.PTW_Invalid_PTE tt).

Definition sv39_walk_exception access (fault : ST.PTW_Error) : Exception :=
  match fault with
  | ST.PTW_No_Access _ => access_fault_exc access
  | _ => page_fault_exc access
  end.

Lemma sv39_walk_pte_address_eq va level table :
  (level < 3)%nat ->
  sail_pte_addr (Z.of_nat level) va table = sv39_walk_pte_address va level table.
Proof.
  intro Hlevel. unfold sv39_walk_pte_address.
  destruct level as [|[|[|level]]]; try lia.
  - apply sail_pte_addr0_eq.
  - apply sail_pte_addr1_eq.
  - apply sail_pte_addr2_eq.
Qed.

Theorem sv39_fault_walk_agrees cfg cs vm_priv vm_access base size
    va s ram level table txns fault access priv mxr do_sum :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_fault_walk_reads cfg cs base size va s ram level table txns fault ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (sv39_walk_exception vm_access fault)) /\
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (fault, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape
     |level table pte Hbus Hshape Hleaf Hbad
     |table pte Hbus Hshape Hleaf
     |level table pte Hpositive Hbus Hshape Hleaf Halign
     |level table error tre pa Hdenied Hread Htrace
     |level table pte next fault Hbus Hshape Hleaf HA HD HU Htail IH].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split; [now apply PTW_InvalidPte|].
    assert (Hinvalid : vm_pte_valid pte = false) by (unfold vm_pte_valid; now rewrite Hshape).
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_invalid_run base size va table level access priv mxr do_sum
      s ram pte tr Hlevel Hsse Hpbmt Hinvalid Hread) as [out [Hrun Hout]].
    exists out. split; [exact Hrun|now rewrite Hout].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split; [now apply PTW_NonLeafReservedBits|].
    assert (Hinvalid : vm_pte_valid pte = false).
    { unfold vm_pte_valid. rewrite Hshape, Hleaf.
      destruct Hbad as [HD | [HA | HU]]; rewrite ?HD, ?HA, ?HU;
        destruct (pte_A pte), (pte_D pte), (pte_U pte); reflexivity. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_invalid_run base size va table (S level) access priv mxr do_sum
      s ram pte tr Hlevel Hsse Hpbmt Hinvalid Hread) as [out [Hrun Hout]].
    exists out. split; [exact Hrun|now rewrite Hout].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split; [now apply PTW_NonLeafAt0|].
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (vm_pte_valid pte) eqn:Hvalid.
    + destruct (sail_sv39_rec_nonleaf_at_zero_run base size va table access priv mxr do_sum
        s ram pte tr Hsse Hpbmt Hvalid Hnonleaf Hread) as [out [Hrun Hout]].
      exists out. split; [exact Hrun|now rewrite Hout].
    + destruct (sail_sv39_rec_invalid_run base size va table 0 access priv mxr do_sum
        s ram pte tr Hlevel Hsse Hpbmt Hvalid Hread) as [out [Hrun Hout]].
      exists out. split; [exact Hrun|now rewrite Hout].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split.
    { apply PTW_LeafFault; try assumption. now left. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_misaligned_run base size va table level access priv mxr do_sum
      s ram pte tr ltac:(lia) Hsse Hpbmt Hshape Hleaf Halign Hread) as [out [Hrun Hout]].
    exists out. split; [exact Hrun|now rewrite Hout].
  - subst pa. split; [now apply PTW_PmpPmaFault|].
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    exists tre. split; [now apply sail_sv39_rec_no_access_run with (fault := error)|exact Htrace].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia)) as [Hvm [tail_trace [Htail_run Htail_trace]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run base size va table level access priv mxr do_sum
      s ram pte tr tail_trace (Values.Err (fault, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as [out [Hrun Hout]].
    exists out. split; [exact Hrun|].
    now rewrite Hout, Htrace, Htail_trace.
Qed.

Theorem sv39_invalid_walk_agrees cfg cs vm_priv vm_access base size
    va s ram level table txns access priv mxr do_sum :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_invalid_walk_reads cfg cs base size va s ram level table txns ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns.
Proof.
  exact (sv39_fault_walk_agrees cfg cs vm_priv vm_access base size
    va s ram level table txns (ST.PTW_Invalid_PTE tt) access priv mxr do_sum).
Qed.

Corollary sv39_fault_walk_entry_agrees cfg cs vm_priv vm_access base size
    va s ram level table txns fault access priv mxr do_sum :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_fault_walk_reads cfg cs base size va s ram level table txns fault ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (sv39_walk_exception vm_access fault)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (fault, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hsse Hpbmt Hreads.
  destruct (sv39_fault_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns fault access priv mxr do_sum Hlevel Hsse Hpbmt Hreads)
    as [Hvm [tr [Hrun Htrace]]].
  split; [exact Hvm|].
  exists tr. split; [apply Hrun|exact Htrace].
Qed.


Corollary sv39_invalid_walk_entry_agrees cfg cs vm_priv vm_access base size
    va s ram level table txns access priv mxr do_sum :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_invalid_walk_reads cfg cs base size va s ram level table txns ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv mxr do_sum
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_Invalid_PTE tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hsse Hpbmt Hreads.
  destruct (sv39_invalid_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns access priv mxr do_sum Hlevel Hsse Hpbmt Hreads)
    as [Hvm [tr [Hrun Htrace]]].
  split; [exact Hvm|].
  exists tr. split; [apply Hrun|exact Htrace].
Qed.


(** Ordinary S-stage instruction fetches and scalar data accesses. *)
Inductive sv39_permission_access : AccessType -> ST.MemoryAccessType ST.mem_payload -> Prop :=
| Sv39PermFetch : sv39_permission_access AccFetch (ST.InstructionFetch tt)
| Sv39PermLoad : sv39_permission_access AccLoad (ST.Load ST.Data)
| Sv39PermStore : sv39_permission_access AccStore (ST.Store ST.Data).

Inductive sv39_permission_priv : PrivilegeMode -> ST.Privilege -> Prop :=
| Sv39PermUser : sv39_permission_priv PrivU ST.User
| Sv39PermSupervisor : sv39_permission_priv PrivS ST.Supervisor.

(** Sail checks A/D bits outside [check_PTE_permission]. Set the needed
    bits before comparing this check with RocqVM's combined predicate. *)
Theorem sail_sv39_permission_eq cs priv vm_priv access vm_access pte :
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  pte_is_valid_shape pte = true ->
  pte_A pte = true ->
  (vm_access = AccStore -> pte_D pte = true) ->
  Sail.check_PTE_permission access priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
    (bv_bit (csr_mstatus cs) mstatus_SUM_bit) (flags_of pte) (ext_of pte) tt =
    ST.returnM (if pte_check_perm cs vm_priv vm_access pte
      then ST.PTE_Check_Success tt
      else ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
Proof.
  intros Hpriv Haccess Hshape HA HD.
  unfold pte_is_valid_shape in Hshape.
  apply Bool.andb_true_iff in Hshape as [_ Hrw].
  unfold Sail.check_PTE_permission, flags_of, pte_check_perm.
  cbn beta zeta. rewrite pte_U_eq, pte_R_eq, pte_W_eq, pte_X_eq, HA.
  destruct Hpriv; destruct Haccess;
    destruct (pte_R pte), (pte_W pte), (pte_X pte); cbn in Hrw; try discriminate;
    destruct (pte_U pte);
    destruct (bv_bit (csr_mstatus cs) mstatus_MXR_bit);
    destruct (bv_bit (csr_mstatus cs) mstatus_SUM_bit);
    try rewrite HD by reflexivity;
    reflexivity.
Qed.

Local Ltac run_s_stage_aligned_leaf pte Hvalid Hipair Hnonleaf Hmis Hperm check :=
  lazymatch goal with
       | |- context [Z.gtb ?current 0] =>
         let positive := eval compute in (Z.gtb current 0) in
         change (Z.gtb current 0) with positive
       end;
  run_s_stage_valid_guard pte Hvalid Hipair;
  lazymatch goal with
       | |- context [if Sail.pte_is_non_leaf ?flags then _ else _] =>
         replace (Sail.pte_is_non_leaf flags) with false by (symmetry; exact Hnonleaf)
       end;
  cbn iota;
  try lazymatch goal with
       | |- context [if neq_vec ?slice ?zero then _ else _] =>
         replace (neq_vec slice zero) with false by (symmetry; exact Hmis)
       end;
  cbn iota;
  rewrite mr_seq_return;
  lazymatch goal with
       | |- context [Sail.check_PTE_permission ?acc ?p ST.S_Stage ?mxr ?sum ?flags ?ext tt] =>
         replace (Sail.check_PTE_permission acc p ST.S_Stage mxr sum flags ext tt)
            with (ST.returnM check)
            by (symmetry; exact Hperm)
       end;
  rewrite mr_lift_return, mr_bind_return.

Theorem sail_sv39_rec_permission_rejected base size va table level access priv
    cs s ram pte tr_read :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  Sail.check_PTE_permission access priv ST.S_Stage
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
      (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      (flags_of pte) (ext_of pte) tt =
      ST.returnM (ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread.
  assert (Hvalid : vm_pte_valid pte = true).
  { unfold vm_pte_valid. now rewrite Hshape, Hleaf. }
  assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = false).
  { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
    now apply Bool.negb_true_iff in Hleaf. }
  assert (Hmis : generated_ptw_misaligned (level_of_nat level) pte = false)
    by now rewrite generated_ptw_misaligned_eq, Halign.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hvalid in Hipair. change (negb true) with false in Hipair.
  exists (tr_read ++ ti)%list. split.
  2: now rewrite ptw_read_txns_app, Hti, app_nil_r.
  intros global acc. destruct level as [|[|[|level]]]; try lia.
  all: destruct acc; run_s_stage_read Hread.
  all: rewrite <- (app_nil_r ti).
  all: run_s_stage_aligned_leaf pte Hvalid Hipair Hnonleaf Hmis Hperm
    (ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt)).
  all: constructor.
Qed.

Theorem sail_sv39_rec_permission_fault base size va table level access priv vm_access vm_priv
    cs s ram pte tr_read :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_A pte = true ->
  (vm_access = AccStore -> pte_D pte = true) ->
  pte_check_perm cs vm_priv vm_access pte = false ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hdeny Hread.
  eapply sail_sv39_rec_permission_rejected; try eassumption.
  now rewrite (sail_sv39_permission_eq cs priv vm_priv access vm_access pte
    Hpriv Haccess Hshape HA HD), Hdeny.
Qed.

Theorem sv39_aligned_leaf_permission_fault_agrees cfg cs vm_priv vm_access base size
    va s ram level table pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_A pte = true ->
  (vm_access = AccStore -> pte_D pte = true) ->
  pte_check_perm cs vm_priv vm_access pte = false ->
  sv39_paired_pte_read cfg cs base size va s ram level table pte ->
  let txns := [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] in
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hdeny
    [Hpmp Hpma [tr [Hread Htrace]]] txns.
  split.
  { unfold txns. apply PTW_LeafFault; try assumption. now right. }
  rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
  destruct (sail_sv39_rec_permission_fault base size va table level access priv vm_access vm_priv
    cs s ram pte tr Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hdeny Hread)
    as [out [Hrun Htrace_out]].
  exists out. split; [apply Hrun|now rewrite Htrace_out].
Qed.

Local Lemma s_stage_menvcfg_read base size s ram :
  exists tr,
    sail_run (registers_and_pte_reads base size) (ST.Defs.read_reg menvcfg)
      (s, ram) (ST.register_lookup menvcfg s) (s, ram) tr /\
    ptw_read_txns base size tr = [].
Proof.
  eexists. split.
  - econstructor; [reflexivity|constructor].
  - reflexivity.
Qed.

Definition sail_sv39_leaf_ppn (level : nat) (va : vaddr) (pte : word64) : mword 44 :=
  let vpn := @to_sail_word 27 (va_vpn va) in
  let ppn := @Sail.PPN_of_PTE 64 (@to_sail_word 64 pte) in
  match level with
  | O => ppn
  | S O => @concat_vec 35 9 (@subrange_vec_dec 44 ppn 43 9)
      (@subrange_vec_dec 27 vpn 8 0)
  | _ => @concat_vec 26 18 (@subrange_vec_dec 44 ppn 43 18)
      (@subrange_vec_dec 27 vpn 17 0)
  end.

Definition sail_sv39_leaf_output level va table pte global : ST.PTW_Output 39 :=
  @ST.Build_PTW_Output 39 (sail_sv39_leaf_ppn level va pte)
    pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table))
    (Z.of_nat level) ST.PBMT_PMA
    (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1")).

Theorem sail_sv39_rec_leaf_success_from_permission base size va table level access priv
    cs s ram pte tr_read :
  (level < 3)%nat ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  Sail.check_PTE_permission access priv ST.S_Stage
    (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
    (flags_of pte) (ext_of pte) tt = ST.returnM (ST.PTE_Check_Success tt) ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (sail_sv39_leaf_output level va table pte global, tt))
        (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hsse Hpbmt Hshape Hleaf Halign Hperm Hread.
  assert (Hvalid : vm_pte_valid pte = true).
  { unfold vm_pte_valid. now rewrite Hshape, Hleaf. }
  assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = false).
  { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
    now apply Bool.negb_true_iff in Hleaf. }
  assert (Hmis : generated_ptw_misaligned (level_of_nat level) pte = false)
    by now rewrite generated_ptw_misaligned_eq, Halign.
  destruct (s_stage_validity_run base size s ram pte Hsse Hpbmt) as [ti [Hipair Hti]].
  rewrite Hvalid in Hipair. change (negb true) with false in Hipair.
  destruct (s_stage_menvcfg_read base size s ram) as [tm [Hmen Htm]].
  exists (tr_read ++ ti ++ tm)%list. split.
  2: now rewrite !ptw_read_txns_app, Hti, Htm, app_nil_r.
  intros global acc.
  destruct level as [|[|[|level]]]; try lia.
  all: destruct acc; run_s_stage_read Hread.
  all: run_s_stage_aligned_leaf pte Hvalid Hipair Hnonleaf Hmis Hperm (ST.PTE_Check_Success tt).
  all: cbn beta iota zeta.
  all: try (
    rewrite svnapot_disabled, mr_lift_return;
    unfold ST.Defs.and_boolM at 1;
    rewrite mr_bind_return;
    cbn beta iota zeta;
    rewrite mr_bind_returnm).
  all: repeat rewrite mr_bind_return.
  all: cbn beta iota zeta.
  all: unfold ST.Defs.or_boolM at 1.
  all: rewrite <- (app_nil_r tm).
  all: eapply run_lift_then_catch3; [intros; reflexivity | exact Hmen |].
  all: cbn beta iota zeta.
  all: rewrite Hpbmt.
  all: repeat rewrite mr_bind_return.
  all: constructor.
Qed.

Theorem sail_sv39_rec_leaf_success_exact base size va table level access priv vm_access vm_priv
    cs s ram pte tr_read :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_A pte = true ->
  (vm_access = AccStore -> pte_D pte = true) ->
  pte_check_perm cs vm_priv vm_access pte = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (sail_sv39_leaf_output level va table pte global, tt))
        (s, ram) tr) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hallow Hread.
  eapply sail_sv39_rec_leaf_success_from_permission; try eassumption.
  now rewrite (sail_sv39_permission_eq cs priv vm_priv access vm_access pte
    Hpriv Haccess Hshape HA HD), Hallow.
Qed.

Theorem sail_sv39_rec_leaf_success base size va table level access priv vm_access vm_priv
    cs s ram pte tr_read :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_A pte = true ->
  (vm_access = AccStore -> pte_D pte = true) ->
  pte_check_perm cs vm_priv vm_access pte = true ->
  sail_run (registers_and_pte_reads base size)
    (Sail.read_pte (ST.Physaddr (sail_pte_addr (Z.of_nat level) va table)) 8)
    (s, ram) (Values.Ok pte) (s, ram) tr_read ->
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      exists out,
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
      ST.PTW_Output_pte out = pte /\
      ST.PTW_Output_level out = Z.of_nat level /\
      ST.PTW_Output_ppn out = sail_sv39_leaf_ppn level va pte /\
      ST.PTW_Output_pbmt out = ST.PBMT_PMA) /\
    ptw_read_txns base size tr = ptw_read_txns base size tr_read.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hallow Hread.
  destruct (sail_sv39_rec_leaf_success_exact base size va table level access priv vm_access vm_priv
    cs s ram pte tr_read Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hallow Hread)
    as [tr [Hrun Htrace]].
  exists tr. split; [|exact Htrace].
  intros global acc. exists (sail_sv39_leaf_output level va table pte global).
  repeat split; try reflexivity. exact (Hrun global acc).
Qed.

Local Lemma extract_sv39_slice (s l o m n : N) (v : bv n) :
  (s + l <= m)%N ->
  bv_extract s l (bv_extract o m v) = bv_extract (o + s) l v.
Proof.
  intro Hsl. apply bv_eq. rewrite !bv_extract_unsigned.
  apply Z.bits_inj_iff'. intros i Hi.
  rewrite !bv_wrap_spec by lia.
  destruct (Z_lt_ge_dec i (Z.of_N l)) as [Hil | Hil].
  - rewrite bool_decide_eq_true_2 by exact Hil.
    cbn [andb]. rewrite !Z.shiftr_spec by lia.
    rewrite bv_wrap_spec by lia.
    rewrite bool_decide_eq_true_2.
    + cbn [andb]. rewrite Z.shiftr_spec by lia.
      rewrite N2Z.inj_add.
      replace (i + Z.of_N s + Z.of_N o) with (i + (Z.of_N o + Z.of_N s)) by lia.
      reflexivity.
    + apply N2Z.inj_le in Hsl. rewrite N2Z.inj_add in Hsl. lia.
  - rewrite bool_decide_eq_false_2 by lia. reflexivity.
Qed.

Local Ltac normalize_walk_slice :=
  unfold subrange_vec_dec;
  repeat rewrite autocast_refl;
  unfold to_word_idx;
  repeat rewrite MachineWord.cast_idx_refl;
  unfold MachineWord.slice.

Theorem sail_sv39_leaf_paddr_agrees level va pte :
  (level < 3)%nat ->
  sail_final_paddr (sail_sv39_leaf_ppn level va pte) va =
  pte_compose_paddr (level_of_nat level) pte va.
Proof.
  intros Hlevel. destruct level as [|[|[|level]]]; try lia.
  - cbn [sail_sv39_leaf_ppn level_of_nat].
    rewrite <- (tlb_get_ppn_4K_assembled pte va). apply sail_final_paddr_4K_eq.
  - cbn [sail_sv39_leaf_ppn level_of_nat].
    rewrite <- (sail_final_paddr_2M_eq pte va), tlb_get_ppn_2M_assembled.
    rewrite sail_PPN_eq.
    normalize_walk_slice.
    change (sail_final_paddr
      (@concat_vec 35 9 (bv_extract 9 35 (bv_extract 10 44 pte))
        (bv_extract 0 9 (bv_extract 12 27 va))) va =
      sail_final_paddr (@concat_vec 35 9 (bv_extract 19 35 pte) (bv_extract 12 9 va)) va).
    rewrite !extract_sv39_slice by lia. reflexivity.
  - cbn [sail_sv39_leaf_ppn level_of_nat].
    rewrite <- (sail_final_paddr_1G_eq pte va), tlb_get_ppn_1G_assembled.
    rewrite sail_PPN_eq.
    normalize_walk_slice.
    change (sail_final_paddr
      (@concat_vec 26 18 (bv_extract 18 26 (bv_extract 10 44 pte))
        (bv_extract 0 18 (bv_extract 12 27 va))) va =
      sail_final_paddr (@concat_vec 26 18 (bv_extract 28 26 pte) (bv_extract 12 18 va)) va).
    rewrite !extract_sv39_slice by lia. reflexivity.
Qed.

Theorem sv39_aligned_leaf_success_agrees cfg cs vm_priv vm_access base size
    va s ram level table pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  pte_is_valid_shape pte = true ->
  pte_is_leaf pte = true ->
  pte_superpage_aligned (level_of_nat level) pte = true ->
  pte_check_perm cs vm_priv vm_access pte = true ->
  sv39_paired_pte_read cfg cs base size va s ram level table pte ->
  let txns := [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] in
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat level, pte)) None /\
  exists tr out,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    ST.PTW_Output_pte out = pte /\
    ST.PTW_Output_level out = Z.of_nat level /\
    sail_final_paddr (ST.PTW_Output_ppn out) va = pte_compose_paddr (level_of_nat level) pte va.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign Hallow
    [Hpmp Hpma [tr [Hread Htrace]]] txns.
  split.
  { unfold txns. now apply PTW_LeafOk. }
  assert (HA : pte_A pte = true).
  { unfold pte_check_perm in Hallow.
    apply Bool.andb_true_iff in Hallow as [_ Had].
    now apply Bool.andb_true_iff in Had as [HA _]. }
  assert (HD : vm_access = AccStore -> pte_D pte = true).
  { intro Heq. subst vm_access. unfold pte_check_perm in Hallow.
    apply Bool.andb_true_iff in Hallow as [_ Had].
    now apply Bool.andb_true_iff in Had as [_ HD]. }
  rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
  destruct (sail_sv39_rec_leaf_success base size va table level access priv vm_access vm_priv
    cs s ram pte tr Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hallow Hread)
    as [out_tr [Hrun Htrace_out]].
  unfold Sail.pt_walk.
  destruct (Hrun false (ST.Defs.Zwf_guarded (Z.of_nat level)))
    as [out [Hout [Hpte [Hlvl [Hppn Hpbmt_out]]]]].
  exists out_tr, out. repeat split; try assumption.
  - now rewrite Htrace_out.
  - rewrite Hppn. now apply sail_sv39_leaf_paddr_agrees.
Qed.

(** Checked reads along a successful path, indexed by its final PTE and level. *)
Inductive sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram :
    nat -> mword 44 -> list BusTxn -> nat -> word64 -> Prop :=
| Sv39SuccessReadsLeaf level table pte :
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = true ->
    pte_check_perm cs vm_priv vm_access pte = true ->
    sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)] level pte
| Sv39SuccessReadsNext level table pte next leaf_level leaf_pte :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram level
      (sail_sv39_next_table pte) next leaf_level leaf_pte ->
    sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: next)
      leaf_level leaf_pte.

Local Lemma sv39_walk_global_flag_eq pte :
  @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1") = pte_G pte.
Proof.
  unfold flags_of, Sail._get_PTE_Flags_G.
  rewrite pte_flags_of_word64_eq, slice_bit5_8, sail_one_test_bit.
  apply bv_bit_extract_low. lia.
Qed.

(** A successful S-stage walk inherits the G bit from every PTE it reads. *)
Definition sv39_walk_has_global (txns : list BusTxn) : bool :=
  existsb (fun txn =>
    match txn with
    | (BusLoad _ W8 RPTW, BusOk pte) => pte_G pte
    | _ => false
    end) txns.

Theorem sv39_success_walk_fields_and_global_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns /\
    (forall global,
      ST.PTW_Output_pte (out_at global) = leaf_pte /\
      ST.PTW_Output_level (out_at global) = Z.of_nat leaf_level /\
      sail_final_paddr (ST.PTW_Output_ppn (out_at global)) va =
        pte_compose_paddr (level_of_nat leaf_level) leaf_pte va /\
      ST.PTW_Output_pbmt (out_at global) = ST.PBMT_PMA /\
      ST.PTW_Output_ppn (out_at global) = sail_sv39_leaf_ppn leaf_level va leaf_pte /\
      ST.PTW_Output_global (out_at global) = (global || sv39_walk_has_global txns)%bool).
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign Hallow
     |level table pte next leaf_level leaf_pte Hbus Hshape Hleaf HA HD HU Htail IH].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split; [now apply PTW_LeafOk|].
    assert (HA : pte_A pte = true).
    { unfold pte_check_perm in Hallow.
      apply Bool.andb_true_iff in Hallow as [_ Had].
      now apply Bool.andb_true_iff in Had as [HA _]. }
    assert (HD : vm_access = AccStore -> pte_D pte = true).
    { intro Heq. subst vm_access. unfold pte_check_perm in Hallow.
      apply Bool.andb_true_iff in Hallow as [_ Had].
      now apply Bool.andb_true_iff in Had as [_ HD]. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_leaf_success_exact base size va table level access priv vm_access vm_priv
      cs s ram pte tr Hlevel Hpriv Haccess Hsse Hpbmt Hshape Hleaf Halign HA HD Hallow Hread)
      as [out [Hrun Hout]].
    exists out, (sail_sv39_leaf_output level va table pte).
    split; [exact Hrun|]. split; [now rewrite Hout|].
    intro global. repeat split; try reflexivity.
    + now apply sail_sv39_leaf_paddr_agrees.
    + cbn [sail_sv39_leaf_output ST.PTW_Output_global sv39_walk_has_global existsb].
      now rewrite sv39_walk_global_flag_eq, Bool.orb_false_r.
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia)) as [Hvm [tail_trace [tail_out [Htail_run [Htail_trace Hfields]]]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run_global base size va table level access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      s ram pte tr tail_trace (fun global => Values.Ok (tail_out global, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as [out [Hrun Hout]].
    exists out, (fun global => tail_out
      (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1"))).
    split; [exact Hrun|].
    split; [now rewrite Hout, Htrace, Htail_trace|].
    intro global.
    destruct (Hfields (global || @eq_vec 1 (Sail._get_PTE_Flags_G (flags_of pte)) ('b"1")))
      as [Hpte [Hlvl [Hpa [Hpbmt_out [Hppn Hglobal]]]]].
    repeat split; try assumption.
    rewrite Hglobal. cbn [sv39_walk_has_global existsb].
    now rewrite sv39_walk_global_flag_eq, Bool.orb_assoc.
Qed.

Theorem sv39_success_walk_fields_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns /\
    (forall global,
      ST.PTW_Output_pte (out_at global) = leaf_pte /\
      ST.PTW_Output_level (out_at global) = Z.of_nat leaf_level /\
      sail_final_paddr (ST.PTW_Output_ppn (out_at global)) va =
        pte_compose_paddr (level_of_nat leaf_level) leaf_pte va /\
      ST.PTW_Output_pbmt (out_at global) = ST.PBMT_PMA /\
      ST.PTW_Output_ppn (out_at global) = sail_sv39_leaf_ppn leaf_level va leaf_pte).
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_fields_and_global_agree cfg cs vm_priv vm_access base size
    va s ram level table txns leaf_level leaf_pte access priv
    Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [out_at [Hrun [Htrace Hfields]]]]].
  split; [exact Hvm |].
  exists tr, out_at. split; [exact Hrun |]. split; [exact Htrace |].
  intro global. destruct (Hfields global) as [Hpte [Hlvl [Hpa [Hpbmt_out [Hppn _]]]]].
  repeat split; assumption.
Qed.

Corollary sv39_success_walk_entry_fields_and_global_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr out,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    ST.PTW_Output_pte out = leaf_pte /\
    ST.PTW_Output_level out = Z.of_nat leaf_level /\
    sail_final_paddr (ST.PTW_Output_ppn out) va =
      pte_compose_paddr (level_of_nat leaf_level) leaf_pte va /\
    ST.PTW_Output_pbmt out = ST.PBMT_PMA /\
    ST.PTW_Output_ppn out = sail_sv39_leaf_ppn leaf_level va leaf_pte /\
    ST.PTW_Output_global out = sv39_walk_has_global txns.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_fields_and_global_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [out_at [Hrun [Htrace Hfields]]]]].
  split; [exact Hvm|].
  exists tr, (out_at false). split; [apply Hrun|].
  split; [exact Htrace|exact (Hfields false)].
Qed.

Corollary sv39_success_walk_entry_fields_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr out,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    ST.PTW_Output_pte out = leaf_pte /\
    ST.PTW_Output_level out = Z.of_nat leaf_level /\
    sail_final_paddr (ST.PTW_Output_ppn out) va =
      pte_compose_paddr (level_of_nat leaf_level) leaf_pte va /\
    ST.PTW_Output_pbmt out = ST.PBMT_PMA /\
    ST.PTW_Output_ppn out = sail_sv39_leaf_ppn leaf_level va leaf_pte.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_fields_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [out_at [Hrun [Htrace Hfields]]]]].
  split; [exact Hvm|].
  exists tr, (out_at false). split; [apply Hrun|].
  split; [exact Htrace|apply Hfields].
Qed.

Theorem sv39_success_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr (out_at : bool -> ST.PTW_Output 39),
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Ok (out_at global, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns /\
    (forall global,
      ST.PTW_Output_pte (out_at global) = leaf_pte /\
      ST.PTW_Output_level (out_at global) = Z.of_nat leaf_level /\
      sail_final_paddr (ST.PTW_Output_ppn (out_at global)) va =
        pte_compose_paddr (level_of_nat leaf_level) leaf_pte va).
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_fields_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [out_at [Hrun [Htrace Hfields]]]]].
  split; [exact Hvm |].
  exists tr, out_at. split; [exact Hrun |]. split; [exact Htrace |].
  intro global. destruct (Hfields global) as [Hpte [Hleaf [Hpa _]]]. auto.
Qed.

Corollary sv39_success_walk_entry_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_success_walk_reads cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns (Some (level_of_nat leaf_level, leaf_pte)) None /\
  exists tr out,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Ok (out, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns /\
    ST.PTW_Output_pte out = leaf_pte /\
    ST.PTW_Output_level out = Z.of_nat leaf_level /\
    sail_final_paddr (ST.PTW_Output_ppn out) va =
      pte_compose_paddr (level_of_nat leaf_level) leaf_pte va.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_success_walk_entry_fields_agree cfg cs vm_priv vm_access base size va s ram
    level table txns leaf_level leaf_pte access priv Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [out [Hrun [Htrace [Hpte [Hleaf [Hpa _]]]]]]]].
  split; [exact Hvm |]. exists tr, out. auto.
Qed.

(** The exception context used by the S-stage arm of [translateAddr].
    Extension and implicit-translation errors have separate handling. *)
Theorem sail_sv39_fault_exception_context va access vm_access fault gpa :
  sv39_permission_access vm_access access ->
  (fault = ST.PTW_Invalid_PTE tt \/ fault = ST.PTW_Misaligned tt \/
   fault = ST.PTW_No_Permission tt \/ fault = ST.PTW_No_Access tt) ->
  exists context,
    Sail.build_exception_context (ST.Virtaddr va) gpa access fault ST.S_Stage =
      ST.returnM context /\
    Sail.exceptionType_bits_forwards (ST.ExceptionContext_trap context) =
      Z_to_bv 6 (exception_code (sv39_walk_exception vm_access fault)) /\
    ST.ExceptionContext_excinfo context = va /\
    ST.ExceptionContext_excinfo_is_gva context = false.
Proof.
  intros Haccess Hfault. destruct Haccess.
  all: destruct Hfault as [-> | [-> | [-> | ->]]].
  all: eexists; repeat split; try reflexivity;
    change (bv_zero_extend 64 va = va); apply bv_zero_extend_idemp.
Qed.

(** A checked walk whose aligned leaf fails the ordinary U/S permission check.
    A/D faults are handled separately by Sail's translation layer. *)
Inductive sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram :
    nat -> mword 44 -> list BusTxn -> Prop :=
| Sv39PermissionFaultLeaf level table pte :
    sv39_paired_pte_read cfg cs base size va s ram level table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = true ->
    pte_superpage_aligned (level_of_nat level) pte = true ->
    pte_check_perm cs vm_priv vm_access pte = false ->
    (forall access priv,
      sv39_permission_priv vm_priv priv ->
      sv39_permission_access vm_access access ->
      Sail.check_PTE_permission access priv ST.S_Stage
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit)
        (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        (flags_of pte) (ext_of pte) tt =
        ST.returnM (ST.PTE_Check_Failure (tt, ST.PTE_No_Permission tt))) ->
    sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram level table
      [(BusLoad (sv39_walk_pte_address va level table) W8 RPTW, BusOk pte)]
| Sv39PermissionFaultNext level table pte next :
    sv39_paired_pte_read cfg cs base size va s ram (S level) table pte ->
    pte_is_valid_shape pte = true ->
    pte_is_leaf pte = false ->
    pte_A pte = false -> pte_D pte = false -> pte_U pte = false ->
    sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram level
      (sail_sv39_next_table pte) next ->
    sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram (S level) table
      ((BusLoad (sv39_walk_pte_address va (S level) table) W8 RPTW, BusOk pte) :: next).

Theorem sv39_permission_fault_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram level table txns ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr,
    (forall global (acc : Acc (Zwf.Zwf 0) (Z.of_nat level)),
      sail_run (registers_and_pte_reads base size)
        (Sail._rec_pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
          (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
          table (Z.of_nat level) global ST.S_Stage tt (Z.of_nat level) acc)
        (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) tr) /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  induction Hreads as [level table pte Hbus Hshape Hleaf Halign Hdeny Hreject
     |level table pte next Hbus Hshape Hleaf HA HD HU Htail IH].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    split.
    { apply PTW_LeafFault; try assumption. now right. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_permission_rejected base size va table level access priv
      cs s ram pte tr Hlevel Hsse Hpbmt Hshape Hleaf Halign
      (Hreject access priv Hpriv Haccess) Hread)
      as [out [Hrun Hout]].
    exists out. split; [exact Hrun|now rewrite Hout].
  - destruct Hbus as [Hpmp Hpma [tr [Hread Htrace]]].
    destruct (IH ltac:(lia)) as [Hvm [tail_trace [Htail_run Htail_trace]]].
    split.
    { rewrite sail_sv39_next_table_unsigned in Hvm. now apply PTW_NonLeafStep. }
    assert (Hvalid : vm_pte_valid pte = true).
    { unfold vm_pte_valid. now rewrite Hshape, Hleaf, HA, HD, HU. }
    assert (Hnonleaf : Sail.pte_is_non_leaf (flags_of pte) = true).
    { unfold flags_of. rewrite pte_leaf_eq in Hleaf by exact Hshape.
      now apply Bool.negb_false_iff in Hleaf. }
    rewrite <- sv39_walk_pte_address_eq in Hread by exact Hlevel.
    destruct (sail_sv39_rec_nonleaf_run base size va table level access priv
      (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
      s ram pte tr tail_trace (Values.Err (ST.PTW_No_Permission tt, tt))
      ltac:(lia) Hsse Hpbmt Hvalid Hnonleaf Hread Htail_run) as [out [Hrun Hout]].
    exists out. split; [exact Hrun|].
    now rewrite Hout, Htrace, Htail_trace.
Qed.

Corollary sv39_permission_fault_walk_entry_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns access priv :
  (level < 3)%nat ->
  sv39_permission_priv vm_priv priv ->
  sv39_permission_access vm_access access ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup menvcfg s) = MachineWord.N_to_word 1 0 ->
  sv39_permission_fault_reads cfg cs vm_priv vm_access base size va s ram level table txns ->
  sv39_ptw cfg cs vm_priv vm_access va level (bv_unsigned table)
    txns None (Some (page_fault_exc vm_access)) /\
  exists tr,
    sail_run (registers_and_pte_reads base size)
      (Sail.pt_walk 39 (@to_sail_word 27 (va_vpn va)) access priv
        (bv_bit (csr_mstatus cs) mstatus_MXR_bit) (bv_bit (csr_mstatus cs) mstatus_SUM_bit)
        table (Z.of_nat level) false ST.S_Stage tt)
      (s, ram) (Values.Err (ST.PTW_No_Permission tt, tt)) (s, ram) tr /\
    ptw_read_txns base size tr = txns.
Proof.
  intros Hlevel Hpriv Haccess Hsse Hpbmt Hreads.
  destruct (sv39_permission_fault_walk_agrees cfg cs vm_priv vm_access base size va s ram
    level table txns access priv Hlevel Hpriv Haccess Hsse Hpbmt Hreads)
    as [Hvm [tr [Hrun Htrace]]].
  split; [exact Hvm|].
  exists tr. split; [apply Hrun|exact Htrace].
Qed.
