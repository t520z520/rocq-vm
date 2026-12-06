(** * Runner LR, SC, and AMO agree with the source board step *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface CLINT.
From RocqVM.ISA Require Import Ast CSR PMP Sv39 Hart FloatFlocq.
From RocqVM.Machine Require Import Virt.
From RocqVM.Exec Require Import Runner.
From RocqVMProofs.SailEquiv Require Import RamChunks RunnerSystemSchedule RunnerHartInterruptSound
  RunnerSv39WalkSound RunnerTranslationSound RunnerFetchSound RunnerICacheFrame
  RunnerIntegerStepSound RunnerLoadChunksSound RunnerHartLoadSound RunnerRamRouteSound
  RunnerSailCoveredRounds.

Import ListNotations.
Open Scope Z_scope.

Inductive runner_atomic_instruction :=
| RunnerLR (aw : AtomicWidth) (aq rl : bool) (rd rs1 : reg_id)
| RunnerSC (aw : AtomicWidth) (aq rl : bool) (rd rs1 rs2 : reg_id)
| RunnerAMO (aw : AtomicWidth) (op : AmoOp) (aq rl : bool) (rd rs1 rs2 : reg_id).

Definition runner_atomic_decoded (atomic : runner_atomic_instruction) : Instr :=
  match atomic with
  | RunnerLR aw aq rl rd rs1 => I_LR aw aq rl rd rs1
  | RunnerSC aw aq rl rd rs1 rs2 => I_SC aw aq rl rd rs1 rs2
  | RunnerAMO aw op aq rl rd rs1 rs2 => I_AMO aw op aq rl rd rs1 rs2
  end.

Definition runner_atomic_info (atomic : runner_atomic_instruction) : AtomicWidth * reg_id * AccessType * bool :=
  match atomic with
  | RunnerLR aw _ _ _ rs1 => (aw, rs1, AccLoad, true)
  | RunnerSC aw _ _ _ rs1 _ => (aw, rs1, AccStore, true)
  | RunnerAMO aw _ _ _ _ rs1 _ => (aw, rs1, AccAMO, false)
  end.

Definition runner_atomic_request (atomic : runner_atomic_instruction) (h : HartState) pa : BusReq :=
  match atomic with
  | RunnerLR aw _ _ _ _ => BusLoad pa (atomic_width_to_access aw) RData
  | RunnerSC aw _ _ _ _ rs2 => BusStore pa (atomic_width_to_access aw) (read_xreg h rs2)
  | RunnerAMO aw op _ _ _ _ rs2 => BusAMO pa (atomic_width_to_access aw) op (read_xreg h rs2)
  end.

Definition runner_atomic_issues_request cfg (h : HartState) (atomic : runner_atomic_instruction) pa : Prop :=
  match atomic with
  | RunnerSC _ _ _ _ _ _ => reservation_matches cfg (hart_reservation h) pa = true
  | _ => True
  end.

Definition runner_atomic_checked_address board cfg master h atomic tlb fetched_exec pa tlb2 mid
    attrs : Prop :=
  let '(aw, rs1, access, lrsc) := runner_atomic_info atomic in
  let w := atomic_width_to_access aw in
  let va := read_xreg h rs1 in
  is_aligned va w = true /\
  exec_translate board cfg master (hart_csr h) tlb (hart_priv h) access va fetched_exec =
    (TransOk pa tlb2, mid) /\
  pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) access) pa w access = true /\
  pma_check_access cfg pa w access lrsc false = Some attrs /\
  runner_atomic_issues_request cfg h atomic pa.

Definition runner_atomic_route_profile board cfg master h atomic tlb fetched_exec : Prop :=
  forall pa tlb2 mid attrs sys response exec',
    runner_atomic_checked_address board cfg master h atomic tlb fetched_exec pa tlb2 mid attrs ->
    runner_state_agrees mid sys ->
    exec_bus_route board master (runner_atomic_request atomic h pa) mid = (response, exec') ->
    exists sys', bus_route_step board master (runner_atomic_request atomic h pa) sys response sys' /\
      runner_state_agrees exec' sys'.

Local Ltac runner_atomic_cache_clear :=
  rewrite ?RunnerIntegerStepSound.runner_set_icache_retire,
    ?RunnerIntegerStepSound.runner_set_icache_write_xreg,
    ?RunnerIntegerStepSound.runner_set_icache_trap;
  reflexivity.

Local Ltac runner_atomic_hart_commit board Hhart Hbus Hmid source :=
  eapply RunnerIntegerStepSound.runner_bus_clear_commit_agrees;
    [exact Hhart | | exact Hbus | exact Hmid |];
  [unfold board_hart_step; unfold runner_translation_policy in *;
   destruct (vb_sail_profile board); source
  |runner_atomic_cache_clear].

Local Ltac runner_atomic_misaligned width_arg base_reg cause Hwait Hnone Hfetch Halign :=
  eapply (StepUsing_AtomicMisaligned _ HartEvent (fun _ ev => ev)) with (aw := width_arg) (rs1 := base_reg) (exc := cause);
  [exact Hwait | exact Hnone | exact Hfetch | | exact Halign];
  solve [left; eexists _, _, _; split; reflexivity
        |right; left; eexists _, _, _, _; split; reflexivity
        |right; right; eexists _, _, _, _, _; split; reflexivity].

Local Ltac runner_atomic_checked_kind :=
  solve [left; eexists _, _, _; repeat split; reflexivity
        |right; left; eexists _, _, _, _; repeat split; reflexivity
        |right; right; eexists _, _, _, _, _; repeat split; reflexivity].

Local Ltac runner_atomic_preaccess_fault width_arg base_reg access lrsc cause walk tlb_after
    Hwait Hnone Hfetch Hbuf Halign source :=
  eapply (StepUsing_AtomicTransOrProtFault _ HartEvent (fun _ ev => ev))
    with (aw := width_arg) (rs1 := base_reg) (acc := access) (is_lrsc := lrsc)
      (exc := cause) (txns2 := walk) (tlb2 := tlb_after);
  [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf
   | runner_atomic_checked_kind | exact Halign | source].

Local Ltac runner_atomic_bus_fault width_arg base_reg access lrsc request walk tlb_after
    Hwait Hnone Hfetch Hbuf Halign Htrans Hpmp Hpma :=
  eapply (StepUsing_AtomicBusFault _ HartEvent (fun _ ev => ev))
    with (aw := width_arg) (rs1 := base_reg) (acc := access) (is_lrsc := lrsc)
      (req := request) (walk_txns := walk) (tlb2 := tlb_after);
  [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf | exact Halign
   | exact Htrans | exact Hpmp | exact Hpma |];
  solve [left; eexists _, _, _; repeat split; reflexivity
        |right; left; eexists _, _, _, _; repeat split; assumption || reflexivity
        |right; right; eexists _, _, _, _, _; repeat split; reflexivity].

Theorem exec_hart_step_atomic_sound board hid exec sys h len raw atomic tlb ic fetch_exec :
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  runner_ptw_reads_match board master ->
  runner_fetch_reads_match board master ->
  runner_atomic_route_profile board cfg master h atomic tlb fetch_exec ->
  runner_state_agrees exec sys ->
  sys_harts sys !! hid = Some h ->
  hart_icache h = ∅ ->
  hart_sbuf h = [] ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys hid)
    (clint_mtime (sys_clint sys)) = None ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (runner_atomic_decoded atomic)) tlb ic, fetch_exec) ->
  exists next, sys_silent_steps board sys next /\
    runner_state_agrees (exec_hart_step board hid exec) next.
Proof.
  intros cfg master Hptw Hloads Hroutes Hrelated Hhart Hcache Hbuf Hwait Hnone Hexec.
  pose proof (exec_fetch_instr_preserves_icache _ _ _ _ _ _ _ _ _ _ _ Hexec) as Hic.
  rewrite Hcache in Hic. subst ic.
  destruct (exec_fetch_instr_sound board cfg master h exec sys
    (FetchOk len raw (Some (runner_atomic_decoded atomic)) tlb ∅)
    fetch_exec Hptw Hloads Hrelated Hexec)
    as (fetch_txns & fetch_sys & source_out & Hfetch & Hout & Hfetch_bus & Hfetch_related).
  inversion Hout; subst source_out.
  assert (Hfind : esys_harts exec !! hid = Some h) by
    (now rewrite (runner_harts_agree _ _ Hrelated)).
  assert (Htime : clint_mtime (esys_clint exec) = clint_mtime (sys_clint sys)) by
    (now rewrite (runner_clint_agrees _ _ Hrelated)).
  unfold exec_hart_step, exec_hart_step_with_wfi_exit.
  rewrite Hfind, Hbuf, Hwait, (runner_interrupt_inputs_agree _ _ _ _ Hrelated), Htime, Hnone.
  fold cfg master. rewrite Hexec.
  destruct atomic as [aw aq rl rd rs1 | aw aq rl rd rs1 rs2 | aw op aq rl rd rs1 rs2].
  all: cbn [runner_atomic_decoded] in *; cbn beta iota zeta;
    set (va := read_xreg h rs1) in *; set (w := atomic_width_to_access aw) in *.
  all: destruct (is_aligned va w) eqn:Halign.
  all: try solve [
    cbn [negb];
    runner_atomic_hart_commit board Hhart Hfetch_bus Hfetch_related
      ltac:(first [runner_atomic_misaligned aw rs1 ExcLoadAccessFault Hwait Hnone Hfetch Halign
                  |runner_atomic_misaligned aw rs1 ExcStoreAccessFault Hwait Hnone Hfetch Halign]) ].
  all: cbn [negb].
  all: lazymatch goal with
    | |- context [exec_translate _ _ _ _ _ _ ?access _ _] =>
        set (acc := access)
    end.
  all: lazymatch goal with
    | |- context [pma_check_access _ _ _ _ ?flag false] =>
        pose (lrsc := flag)
    end.
  all: fold acc.
  all: destruct (exec_translate board cfg master (hart_csr h) tlb (hart_priv h) acc va fetch_exec)
    as [[pa tlb2|exc] walk_exec] eqn:Htranslate.
  all: destruct (exec_translate_sound board cfg master (hart_csr h) tlb (hart_priv h) acc va
    fetch_exec fetch_sys _ walk_exec Hptw Hfetch_related Htranslate)
    as (walk_txns & walk_sys & Htrans & Hwalk_bus & Hwalk_related).
  all: assert (Hfetch_walk : bus_txns_step (bus_route_step board master)
    (fetch_txns ++ walk_txns) sys walk_sys) by (eapply bus_txns_step_append; eassumption).
  all: try solve [
    runner_atomic_hart_commit board Hhart Hfetch_walk Hwalk_related
      ltac:(runner_atomic_preaccess_fault aw rs1 acc lrsc exc walk_txns tlb
          Hwait Hnone Hfetch Hbuf Halign ltac:(left; split; [exact Htrans | reflexivity])) ].
  all: destruct (pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) acc) pa w acc)
    eqn:Hpmp.
  all: cbn [negb].
  all: try solve [
    runner_atomic_hart_commit board Hhart Hfetch_walk Hwalk_related
      ltac:(runner_atomic_preaccess_fault aw rs1 acc lrsc (access_fault_exc acc) walk_txns tlb2
          Hwait Hnone Hfetch Hbuf Halign
          ltac:(right; exists pa; split; [exact Htrans | split; [now left | reflexivity]])) ].
  all: let flag := eval unfold lrsc in lrsc in
    destruct (pma_check_access cfg pa w acc flag false) as [attrs|] eqn:Hpma.
  all: try solve [
    runner_atomic_hart_commit board Hhart Hfetch_walk Hwalk_related
      ltac:(runner_atomic_preaccess_fault aw rs1 acc lrsc (access_fault_exc acc) walk_txns tlb2
          Hwait Hnone Hfetch Hbuf Halign
          ltac:(right; exists pa; split; [exact Htrans | split; [now right | reflexivity]])) ].
  2: destruct (reservation_matches cfg (hart_reservation h) pa) eqn:Hres.
  all: try solve [
    runner_atomic_hart_commit board Hhart Hfetch_walk Hwalk_related
      ltac:(eapply (StepUsing_SC_Fail _ HartEvent (fun _ ev => ev));
        [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf | exact Halign | exact Htrans
         | exact Hpmp | exact Hpma | now right]) ].
  all: lazymatch goal with |- context [exec_bus_route _ _ ?r _] => set (req := r) end.
  all: destruct (exec_bus_route board master req walk_exec) as [resp data_exec] eqn:Hroute.
  all: destruct (Hroutes pa tlb2 walk_exec attrs walk_sys resp data_exec
    ltac:(unfold runner_atomic_checked_address;
          cbn [runner_atomic_info runner_atomic_issues_request];
          split; [exact Halign | split; [exact Htranslate | split; [exact Hpmp | split; [exact Hpma | exact I || exact Hres]]]])
    Hwalk_related Hroute) as (data_sys & Hdata_bus & Hdata_related).
  all: assert (Htrace : bus_txns_step (bus_route_step board master)
    (fetch_txns ++ walk_txns ++ [(req, resp)]) sys data_sys) by
      (eapply bus_txns_step_append; [exact Hfetch_bus |];
       eapply bus_txns_step_append; [exact Hwalk_bus |];
       econstructor; [exact Hdata_bus | constructor]).
  all: destruct resp as [data|].
  all: runner_atomic_hart_commit board Hhart Htrace Hdata_related
    ltac:(first [
    (eapply (StepUsing_LR _ HartEvent (fun _ ev => ev));
      [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf | exact Halign | exact Htrans | exact Hpmp | exact Hpma])
    | (eapply (StepUsing_SC_Success _ HartEvent (fun _ ev => ev));
      [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf | exact Halign | exact Htrans | exact Hpmp | exact Hpma | exact Hres])
    | (eapply (StepUsing_AMO _ HartEvent (fun _ ev => ev));
      [exact Hwait | exact Hnone | exact Hfetch | exact Hbuf | exact Halign | exact Htrans | exact Hpmp | exact Hpma])
    | runner_atomic_bus_fault aw rs1 acc lrsc req walk_txns tlb2
        Hwait Hnone Hfetch Hbuf Halign Htrans Hpmp Hpma ]).
Qed.

Lemma runner_sail_board_atomic_route_profile ram_size hid h atomic tlb fetched_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board hid in
  let master := MasterHart hid in
  0 < ram_size <= 0x80000000 ->
  (forall pa tlb2 mid attrs,
    runner_atomic_checked_address board cfg master h atomic tlb fetched_exec pa tlb2 mid attrs ->
    req_in_range (vb_ram_base board) (vb_ram_size board) (runner_atomic_request atomic h pa) = true) ->
  runner_atomic_route_profile board cfg master h atomic tlb fetched_exec.
Proof.
  intros board cfg master Hsize Hram pa tlb2 mid attrs sys response exec' Hchecked Hrelated Hrun.
  eapply exec_sail_board_ram_route_sound; [exact Hsize | eapply Hram; exact Hchecked | exact Hrelated | exact Hrun].
Qed.

Corollary exec_sail_board_round_atomic_ram ram_size exec sys h len raw atomic tlb ic fetch_exec :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0%nat in
  let master := MasterHart 0%nat in
  0 < ram_size <= 0x80000000 ->
  (forall pa tlb2 mid attrs,
    runner_atomic_checked_address board cfg master h atomic tlb fetch_exec pa tlb2 mid attrs ->
    req_in_range (vb_ram_base board) (vb_ram_size board) (runner_atomic_request atomic h pa) = true) ->
  runner_state_agrees exec sys ->
  runner_active_hart0 board sys h ->
  hart_icache h = ∅ ->
  exec_fetch_instr board cfg master h exec =
    (FetchOk len raw (Some (runner_atomic_decoded atomic)) tlb ic, fetch_exec) ->
  runner_sail_board_round_agrees ram_size exec sys.
Proof.
  intros board cfg master Hsize Hram Hrelated [Hhart Hbuf Hwait Hnone] Hcache Hfetch.
  assert (Hbound : 0x80000000 + ram_size <= bv_modulus 64).
  { change (0x80000000 + ram_size <= 18446744073709551616). lia. }
  apply exec_sail_board_round_lift.
  eapply exec_hart_step_atomic_sound; try eassumption.
  - now apply runner_sail_board_ptw_reads_match.
  - now apply runner_sail_board_fetch_reads_match.
  - now apply runner_sail_board_atomic_route_profile.
Qed.
