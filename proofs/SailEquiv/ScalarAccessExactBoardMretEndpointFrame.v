(** * The exact MRET endpoint uses mepc and preserves User-entry registers *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism SailMacro
  SailPhysicalBus SailScalarPhysicalBus MacroSchedule PCBridge ClockBridge TryStepSuccess
  SailIrqUpdate IrqEquivTimerProfile TrapEquivEntry TrapEquivSupervisor
  PrivEquiv_MretSret PrivEquiv_MretSretMacro ScalarAccessPmaRangeComposition
  ScalarAccessActiveBaseInversion ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessUpdateMipRegisterFrame ScalarAccessRetiredMacro
  ScalarAccessExactBoardMretCertificate ScalarAccessExactBoardPmpCsrWithMretReplay.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_mret_preserved_user_entry_registers : list ST.register :=
  [sail_r_misa; r_mie; ST.R_bitvector_1 ST.elp;
   SailPostlude.sail_hart_state_reg; SailPostlude.sail_written_trigger_index_reg;
   ST.R_bitvector_64 ST.medeleg; sail_mtvec_reg; sail_stvec_reg].

Definition scalar_mret_preserved_user_fetch_registers : list ST.register :=
  scalar_mret_preserved_user_entry_registers ++
  [ST.R_bitvector_64 ST.satp; ST.R_vector_64_bitvector_8 ST.pmpcfg_n;
   ST.R_vector_64_bitvector_64 ST.pmpaddr_n; ST.R_list_PMA_Region ST.pma_regions;
   ST.R_option_bitvector_64 ST.htif_tohost_base].

Theorem scalar_exact_board_mret_endpoint_frame_with_status i s mem waiting final final_mem trace :
  scalar_exact_board_mret_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  sail_pc final = ST.register_lookup mepc_reg s /\
  ST.register_lookup mstatus_reg final = mret_post_mstatus (ST.register_lookup mstatus_reg s) /\
  (forall r, In r scalar_mret_preserved_user_fetch_registers ->
    ST.register_lookup r final = ST.register_lookup r s).
Proof.
  destruct mem as [rom ram].
  intros (Hexit & Htick & cs & s_irq & fetched & fetched_mem & reentrant & ti & td & tr & tf &
    HS & Hactive & Htrigger & Hpriv & Hmpp & Hmpv & Hu & Halign & Help & Hdomain &
    Hupdate & Hdispatch & Hreenter & Hfetch) Hactual.
  set (mem := mkSailPhysicalMemory rom ram) in *.
  set (sampled := sample_retirement_state s_irq) in *.
  set (bits := Z_to_bv 32 0x30200073) in *.
  destruct (sail_scalar_certify_exact_board_mret_round_from_phases
    0x80000000 cs rom ram i s s_irq fetched fetched_mem reentrant ti td tr tf Htick HS Hactive
    Htrigger Hpriv Hmpp Hmpv Hu Halign Help Hdomain Hupdate Hdispatch Hreenter Hfetch)
    as ((body & tb & Hbody & _) & _).
  assert (Hframe : forall r : ST.register, r_mip <> r -> sail_minstret_increment_reg <> r ->
      ST.register_lookup r sampled = ST.register_lookup r s).
  { intros r Hm Hr. unfold sampled.
    eapply sail_scalar_sample_after_update_mip_register_frame; [exact HS| | |exact Hupdate].
    - exact (PrivEquiv_MretSret.xret_register_beq_other r r_mip Hm).
    - exact (PrivEquiv_MretSret.xret_register_beq_other r sail_minstret_increment_reg Hr). }
  assert (Hpriv_sampled : ST.register_lookup sail_priv_reg sampled = ST.Machine)
    by (rewrite Hframe by discriminate; exact Hpriv).
  assert (Help_sampled : ST.register_lookup (ST.R_bitvector_1 ST.elp) sampled = ('b"0"))
    by (rewrite Hframe by discriminate; exact Help).
  pose proof (scalar_exact_board_bare_ram_fetch_domain_after_update_mip 0x80000000 cs PrivM
    s mem s_irq ti ram HS Hupdate Hdomain) as Hsample_domain.
  destruct (sail_scalar_exact_board_bare_fetch_slot16_safe_trace_and_frame
    0x80000000 cs PrivM sampled rom ram (ST.F_Base bits) (fetched, fetched_mem) tf
    Hpriv_sampled Hsample_domain Hfetch) as (Hfetch_frame & _).
  injection Hfetch_frame as Hfetched Hfetched_mem. subst fetched fetched_mem.
  assert (Hdecode : sail_run handle (Sail.ext_decode bits) (sampled, mem)
    (ST.MRET tt) (sampled, mem) []).
  { unfold bits. rewrite sail_decode_mret. constructor. }
  rewrite <- Hpriv_sampled in Hdispatch, Hreenter.
  destruct (sail_run_hart_active_matched_base_execution_inversion board (input_step_no i)
    sampled mem sampled mem sampled mem bits (ST.MRET tt) reentrant td tr tf [] _ _ _
    Hdispatch Hreenter Hfetch Hdecode Help_sampled Hbody)
    as (executed & result & t_exec & Hexec & Hexit_run).
  set (entry := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4)) in Hexec.
  assert (Hentry : forall r : ST.register, sail_nextpc_reg <> r -> r_mip <> r ->
      sail_minstret_increment_reg <> r -> ST.register_lookup r entry = ST.register_lookup r s).
  { intros r Hpc Hm Hr. unfold entry, put_sail_nextpc.
    rewrite register_lookup_set_other.
    - exact (Hframe r Hm Hr).
    - exact (PrivEquiv_MretSret.xret_register_beq_other r sail_nextpc_reg Hpc). }
  assert (Hp : ST.register_lookup sail_priv_reg entry = ST.Machine)
    by (rewrite Hentry by discriminate; exact Hpriv).
  assert (Hm : bv_extract 11 2 (ST.register_lookup mstatus_reg entry) <> Z_to_bv 2 2)
    by (rewrite Hentry by discriminate; exact Hmpp).
  assert (Hv : bv_bit (ST.register_lookup mstatus_reg entry) 39 = false)
    by (rewrite Hentry by discriminate; exact Hmpv).
  assert (Hum : bv_bit (ST.register_lookup SailPostlude.sail_misa_reg entry) 20 = true)
    by (rewrite Hentry by discriminate; exact Hu).
  assert (Ha : epc_aligned (ST.register_lookup SailPostlude.sail_misa_reg entry)
    (ST.register_lookup mepc_reg entry))
    by (rewrite !Hentry by discriminate; exact Halign).
  destruct (sail_execute_MRET_runs entry Hp Hm Hv Hum Ha)
    as (t_expected & body_expected & Hexpected & Hstatus & _ & Hnewpc & Hbody_frame).
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hexpected) as Hphysical.
  destruct (sail_run_deterministic _ _ _ _ _ _ _ _ _ Hexec Hphysical)
    as (Hresult & Hexecuted & _).
  change (result = ST.Retire_Success tt) in Hresult. subst result.
  destruct Hexit_run as (_ & Hbody_eq). rewrite Hexecuted in Hbody_eq.
  injection Hbody_eq as Hbody_eq. subst body_expected.
  assert (Hactive_irq : ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt).
  { rewrite <- (sample_retirement_lookup_other SailPostlude.sail_hart_state_reg s_irq eq_refl).
    change (ST.register_lookup SailPostlude.sail_hart_state_reg sampled = ST.HART_ACTIVE tt).
    rewrite Hframe by discriminate. exact Hactive. }
  assert (Hactive_body : ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt)
    by (rewrite Hbody_frame, Hentry by discriminate; exact Hactive).
  assert (Htrigger_body : ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None)
    by (rewrite Hbody_frame, Hentry by discriminate; exact Htrigger).
  destruct (sail_scalar_macro_retired_from_active board (input_step_no i) (input_exit_wait i)
    s mem s_irq body mem _ ti tb Hupdate Hactive_irq Hbody Hactive_body Htrigger_body)
    as (canonical_trace & Hcanonical).
  rewrite Htick in Hactual.
  destruct (sail_macro_step_deterministic _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hactual Hcanonical)
    as (-> & -> & -> & _).
  split; [reflexivity|]. split; [reflexivity|]. split.
  - change (sail_pc (SailPostlude.account_dispatch_state true (put_sail_pc body (sail_nextpc body))) =
      ST.register_lookup mepc_reg s).
    rewrite SailPostlude.account_dispatch_preserves_pc, sail_pc_put_pc, Hnewpc.
    exact (Hentry mepc_reg ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)).
  - split.
    + change (ST.register_lookup mstatus_reg (SailPostlude.account_dispatch_state true
        (put_sail_pc body (sail_nextpc body))) = mret_post_mstatus (ST.register_lookup mstatus_reg s)).
      rewrite SailPostlude.account_dispatch_state_lookup_other by reflexivity.
      unfold put_sail_pc. rewrite register_lookup_set_other by reflexivity.
      rewrite Hstatus. now rewrite Hentry by discriminate.
    + intros r Hr. unfold scalar_mret_preserved_user_fetch_registers,
        scalar_mret_preserved_user_entry_registers in Hr.
      cbn [app In] in Hr.
      change (ST.register_lookup r (SailPostlude.account_dispatch_state true
      (put_sail_pc body (sail_nextpc body))) = ST.register_lookup r s).
      destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]];
      rewrite SailPostlude.account_dispatch_state_lookup_other by reflexivity;
      unfold put_sail_pc; rewrite register_lookup_set_other by reflexivity;
      rewrite Hbody_frame, Hentry by discriminate; reflexivity.
Qed.

Theorem scalar_exact_board_mret_endpoint_frame i s mem waiting final final_mem trace :
  scalar_exact_board_mret_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem waiting final final_mem trace ->
  waiting = false /\ final_mem = mem /\
  sail_pc final = ST.register_lookup mepc_reg s /\
  (forall r, In r scalar_mret_preserved_user_entry_registers ->
    ST.register_lookup r final = ST.register_lookup r s).
Proof.
  intros Hphase Hrun.
  destruct (scalar_exact_board_mret_endpoint_frame_with_status i s mem waiting final final_mem trace
    Hphase Hrun) as (Hwaiting & Hmem & Hpc & _ & Hframe).
  refine (conj Hwaiting (conj Hmem (conj Hpc _))).
  intros r Hr. apply Hframe.
  unfold scalar_mret_preserved_user_fetch_registers.
  apply in_or_app. now left.
Qed.
