From Stdlib Require Import ZArith List String.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast Decode CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import FetchWidth SeqMacro StoreBuffer.

Import ListNotations.
Open Scope Z_scope.

Definition entry : bv 64 := Z_to_bv 64 0x80000000.
Definition pc_reg : ST.register := ST.R_bitvector_64 ST.PC.
Definition vm_ram :=
  load_bytes_at entry [Z_to_bv 8 1; Z_to_bv 8 0] empty_ram.

(* Read the very same RAM image as the handwritten side. This handler
   supports only instruction fetches of 2 or 4 bytes in that region. *)
Definition fetch_bus_environment : effect_handler_on (ST.regstate * RamState) :=
  with_registers_and_bus (fun A oc =>
    match oc in SI.outcome _ T return _ -> option (T * (ST.regstate * RamState)) with
    | SI.MemRead mr => fun '(s, ram) =>
        let pa := Z_to_bv 64 (bv_unsigned (SI.MemReq.address mr)) in
        let n := SI.MemReq.size mr in
        let allowed := (N.eqb n 2 && range_contains 0x80000000 0x1000 pa W2
                     || N.eqb n 4 && range_contains 0x80000000 0x1000 pa W4)%bool in
        if (allowed && ST.ak_is_ifetch (SI.MemReq.access_kind mr))%bool
        then Some (inl (Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa (N.to_nat n))),
                        Z_to_bv _ 0), (s, ram))
        else None
    | SI.InstrAnnounce _ | SI.Message _ => fun s => Some (tt, s)
    | _ => fun _ => None
    end).

Lemma fetch_handler_preserves_ram T oc sr v sr' :
  fetch_bus_environment T oc sr = Some (v, sr') -> snd sr' = snd sr.
Proof.
  destruct sr as [s ram].
  destruct oc; cbn [fetch_bus_environment with_registers_and_bus]; intros H;
    try (discriminate H); try (now inversion H).
  match type of H with
  | context [if ?allowed then _ else _] => destruct allowed
  end; inversion H; reflexivity.
Qed.

Lemma fetch_run_preserves_ram {A} (m : ST.M A) s ram v s' ram' tr :
  sail_run fetch_bus_environment m (s, ram) v (s', ram') tr -> ram' = ram.
Proof.
  apply (sail_run_preserves snd fetch_bus_environment fetch_handler_preserves_ram).
Qed.

Definition fetch_environment : effect_handler :=
  fun A oc s => option_map (fun '(v, (s', _)) => (v, s'))
    (fetch_bus_environment A oc (s, vm_ram)).

Definition ram_region : ST.PMA_Region :=
  ST.Build_PMA_Region entry (Z_to_bv 64 0x1000)
    (ST.Build_PMA ST.MainMemory true true true true true true true
      (ST.Build_PMAMisalignedExceptions None None ST.AccessFault ST.AccessFault)
      ST.AMOCASQ ST.RsrvEventual true true true 0 0) true.

Definition fetch_state : ST.regstate :=
  ST.register_set pc_reg entry
    (ST.register_set (ST.R_Privilege ST.cur_privilege) ST.Machine
    (ST.register_set (ST.R_bitvector_64 ST.misa) (Z_to_bv 64 0x800000000014112f)
    (ST.register_set (ST.R_HartState ST.hart_state) (ST.HART_ACTIVE tt)
    (ST.register_set (ST.R_list_PMA_Region ST.pma_regions) [ram_region]
      ST.init_regstate)))).

Definition run_fixture {A} (m : ST.M A) :=
  run_sail 1024 fetch_environment m fetch_state.

Definition fetch_reads (tr : list (SI.iEvent (fun _ => ST.exception))) :
    list (Z * N) :=
  flat_map (fun e =>
    match e with
    | SI.IEvent (SI.MemRead mr) _ =>
        if ST.ak_is_ifetch (SI.MemReq.access_kind mr)
        then [(bv_unsigned (SI.MemReq.address mr), SI.MemReq.size mr)]
        else []
    | _ => []
    end) tr.

Definition observe_compressed_fetch result (_ : ST.regstate) tr :=
  match result with
  | ST.F_RVC bits => Some (bv_unsigned bits, fetch_reads tr)
  | _ => None
  end.

Example sail_fetches_c_nop_with_four_bytes :
  observe_run observe_compressed_fetch (run_fixture (Sail.fetch tt)) =
    Some (1, [(0x80000000, 4%N)]).
Proof. vm_compute. reflexivity. Qed.

Local Lemma observe_c_nop_fetch result s tr :
  observe_compressed_fetch result s tr = Some (1, [(0x80000000, 4%N)]) ->
  result = ST.F_RVC (Z_to_bv 16 1) /\ fetch_reads tr = [(0x80000000, 4%N)].
Proof.
  destruct result as [err | bits | bits | ctx]; intro Hobs;
    try (discriminate Hobs).
  injection Hobs as Hbits Hwidth.
  split; [f_equal; now apply bv_eq | exact Hwidth].
Qed.

Lemma sail_fetch_trace_witness :
  exists s' tr,
    sail_run fetch_environment (Sail.fetch tt) fetch_state
      (ST.F_RVC (Z_to_bv 16 1)) s' tr /\
    fetch_reads tr = [(0x80000000, 4%N)].
Proof.
  pose proof sail_fetches_c_nop_with_four_bytes as Hcomputed.
  apply observe_run_success in Hcomputed as
    (result & s' & tr & Hrun & Hobs).
  apply observe_c_nop_fetch in Hobs as (-> & Hwidth).
  exists s', tr. split; [eapply run_sail_sound; exact Hrun | exact Hwidth].
Qed.

(* Any adapter that preserves this fetch's request kind, address, and width
   must emit this 4-byte transaction, regardless of how it handles payloads. *)
Theorem sail_fetch_c_nop_raw_trace_obstruction `{FloatOps} :
  exists s' tr,
    sail_run fetch_environment (Sail.fetch tt) fetch_state
      (ST.F_RVC (Z_to_bv 16 1)) s' tr /\
    fetch_reads tr = [(bv_unsigned entry, 4%N)] /\
    (forall cfg irqs mtime h h' txns resp,
      In (BusLoad entry W4 RFetch, resp) txns ->
      ~ hart_step cfg irqs mtime h (HBus txns) h').
Proof.
  destruct sail_fetch_trace_witness as (s' & tr & Hrun & Hreads).
  exists s', tr. split; [exact Hrun |].
  split; [exact Hreads |].
  intros. eapply no_hart_step_four_byte_fetch; eassumption.
Qed.

Definition vm_cfg := board_to_platform_cfg (qemu_virt_config 1 0x1000) 0.
Definition vm_hart := init_hart_state entry (Z_to_bv 64 0x1000) 0.

Definition vm_pc_counters (h : HartState) : Z * Z * Z :=
  (bv_unsigned (hart_pc h), bv_unsigned (csr_mcycle (hart_csr h)),
   bv_unsigned (csr_minstret (hart_csr h))).

Definition sail_pc_counters (s : ST.regstate) : Z * Z * Z :=
  (bv_unsigned (ST.register_lookup pc_reg s),
   bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.mcycle) s),
   bv_unsigned (ST.register_lookup (ST.R_bitvector_64 ST.minstret) s)).

Example fixture_pc_counters_agree :
  vm_pc_counters vm_hart = sail_pc_counters fetch_state.
Proof. vm_compute. reflexivity. Qed.

Lemma vm_c_nop_step `{FloatOps} :
  exists h', hart_step vm_cfg empty_irq_lines (Z_to_bv 64 0) vm_hart
    (HBus [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))]) h' /\
    hart_pc h' = Z_to_bv 64 0x80000002 /\ hart_sbuf h' = [] /\
    csr_mcycle (hart_csr h') = Z_to_bv 64 1 /\
    csr_minstret (hart_csr h') = Z_to_bv 64 1.
Proof.
  assert (Hfetch : exists ic,
    fetch_instr vm_cfg vm_hart [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))]
      (FetchOk 2 (Z_to_bv 32 1)
        (Some (I_OpImm AluADD rvc_x0 rvc_x0 (Z_to_bv 64 0)))
        (hart_tlb vm_hart) ic)).
  { eexists.
    change (Z_to_bv 32 1) with (BitOps.zext32 (Z_to_bv 16 1)).
    change (Some (I_OpImm AluADD rvc_x0 rvc_x0 (Z_to_bv 64 0)))
      with (decode16 (Z_to_bv 16 1)).
    eapply Fetch_Compressed; [reflexivity | | reflexivity].
    eapply (FetchHalf_BusOk translate_addr _ _ _ _ _ _ []); [apply Trans_Bare | |]; vm_compute;
      try reflexivity; discriminate. }
  destruct Hfetch as [ic Hfetch].
  eexists. split.
  - eapply Step_IntALU; [reflexivity | reflexivity | exact Hfetch |].
    left. do 3 eexists. split; reflexivity.
  - repeat split; reflexivity.
Qed.

Example vm_c_nop_can_retire `{FloatOps} :
  exists h', hart_step vm_cfg empty_irq_lines (Z_to_bv 64 0) vm_hart
    (HBus [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))]) h' /\
    hart_pc h' = Z_to_bv 64 0x80000002.
Proof.
  destruct vm_c_nop_step as (h' & Hstep & Hpc & _).
  now exists h'.
Qed.

Example vm_c_nop_macro_step `{FloatOps} :
  exists h', hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
    (ram_bus_step 0x80000000 0x1000) vm_hart vm_ram
    [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))] h' vm_ram /\
    hart_pc h' = Z_to_bv 64 0x80000002 /\
    csr_mcycle (hart_csr h') = Z_to_bv 64 1 /\
    csr_minstret (hart_csr h') = Z_to_bv 64 1.
Proof.
  destruct vm_c_nop_step as (h' & Hstep & Hpc & Hempty & Hcy & Hir).
  exists (set_sbuf h' []). split; [|now split].
  replace [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))]
    with (hart_event_txns (HBus [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))])
      ++ map drain_txn (hart_sbuf h')) by now rewrite Hempty.
  eapply SeqMacro with (b1 := vm_ram).
  - reflexivity.
  - now constructor.
  - cbn [hart_event_txns]. econstructor; [|constructor].
    change (ram_bus_step 0x80000000 0x1000 (BusLoad entry W2 RFetch) vm_ram
      (BusOk (le_bytes_to_word64 (mem_read_bytes vm_ram entry (width_bytes W2)))) vm_ram).
    apply Ram_Load. vm_compute. reflexivity.
  - rewrite Hempty. constructor.
Qed.

(* Disabled but still queried in update_mip. Parent-module-only generation
   omitted its dispatch case and stopped with GenericFail. *)
Example sail_sscofpmf_disabled :
  match run_fixture (Sail.currentlyEnabled ST.Ext_Sscofpmf) with
  | inl (enabled, _, _) => Some enabled
  | _ => None
  end = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition c_nop_observation (cycle : Z) : Z * Z * Z :=
  (0x80000002, cycle, 1).

Example sail_try_step_without_tick :
  match run_fixture (Sail.try_step 0 false) with
  | inl (waiting, s, _) => Some (waiting, sail_pc_counters s)
  | _ => None
  end = Some (false, c_nop_observation 0).
Proof. vm_compute. reflexivity. Qed.

Definition tick_once (_ : bool) := true.

Definition run_c_nop_macro :=
  run_sail 1024 fetch_bus_environment (sail_macro_program 0 false tick_once)
    (fetch_state, vm_ram).

Definition observe_macro_fetch (waiting : bool) (sr : ST.regstate * RamState) tr :=
  Some (waiting, sail_pc_counters (fst sr), fetch_reads tr).

Example sail_c_nop_macro_observation :
  observe_run observe_macro_fetch run_c_nop_macro =
    Some (false, c_nop_observation 1, [(0x80000000, 4%N)]).
Proof. vm_compute. reflexivity. Qed.

Theorem c_nop_macro_boundary_agreement `{FloatOps} :
  exists h' s' tr,
    hart_seq_macro_step vm_cfg empty_irq_lines (Z_to_bv 64 0)
      (ram_bus_step 0x80000000 0x1000) vm_hart vm_ram
      [(BusLoad entry W2 RFetch, BusOk (Z_to_bv 64 1))] h' vm_ram /\
    sail_macro_step fetch_bus_environment 0 false tick_once
      fetch_state vm_ram false s' vm_ram tr /\
    vm_pc_counters h' = sail_pc_counters s'.
Proof.
  destruct vm_c_nop_macro_step as (h' & Hvm & Hpc & Hcy & Hir).
  pose proof sail_c_nop_macro_observation as Hcomputed.
  apply observe_run_success in Hcomputed as
    (waiting & (s' & ram) & tr & Hrun & Hobs).
  assert (Hw : waiting = false).
  { exact (f_equal (fun o => match o with Some (w, _, _) => w | _ => false end) Hobs). }
  assert (Hregs : sail_pc_counters s' = c_nop_observation 1).
  { exact (f_equal (fun o => match o with Some (_, rs, _) => rs | _ => (0, 0, 0) end) Hobs). }
  subst waiting.
  assert (Hexec : sail_run fetch_bus_environment (sail_macro_program 0 false tick_once)
    (fetch_state, vm_ram) false (s', ram) tr).
  { eapply run_sail_sound. exact Hrun. }
  apply fetch_run_preserves_ram in Hexec as Hram. subst ram.
  exists h', s', tr. split; [exact Hvm |].
  split.
  - exact Hexec.
  - unfold vm_pc_counters. now rewrite Hpc, Hcy, Hir, Hregs.
Qed.
