(** * Recover the ordinary trap control frame from the exact endpoints *)
From Stdlib Require Import List ZArith.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus SailScalarPhysicalBus HartStateEquiv
  SailRun RamWriteAdapter FenceEquiv ScalarAccessBoardTraceRegisterFrame
  ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaTranslationReflect.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_sail_trace_keeps_mseccfg (trace : list SailEvent) : bool :=
  forallb (fun event => match event with
    | SI.IEvent (SI.RegWrite r _ _) _ => negb (ST.register_beq (ST.R_bitvector_64 ST.mseccfg) r)
    | _ => true
    end) trace.

Lemma scalar_sail_trace_keeps_mseccfg_correct trace :
  scalar_sail_trace_keeps_mseccfg trace = true <->
  Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace.
Proof.
  unfold scalar_sail_trace_keeps_mseccfg. rewrite forallb_forall, Forall_forall.
  split; intros Htrace [T effect answer] Hin; specialize (Htrace _ Hin);
    destruct effect; cbn [sail_event_preserves_register] in *; try exact I; try reflexivity.
  - intros <-. discriminate Htrace.
  - now rewrite (register_beq_false_of_neq _ _ Htrace).
Qed.

Theorem scalar_exact_board_ordinary_trap_controls_from_mseccfg_frame `{FloatOps}
    ram_size sys h s step_no sys' s' tlb ic interrupt cause address :
  let board := sail_rva20s64_board_config ram_size in
  let trapped := apply_trap (set_icache (set_tlb h tlb) ic) interrupt cause address in
  R_scalar_exact_board_boundary ram_size sys h s ->
  R_scalar_exact_board_boundary ram_size sys' trapped s' ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' trapped s' ->
  ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s' =
    ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s ->
  scalar_board_controls_preserved s s'.
Proof.
  intros board trapped Hbefore Hafter Hclock Hsecurity.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hbefore) as Hcontrols.
  pose proof (scalar_exact_boundary_controls _ _ _ _ Hafter) as Hcontrols'.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hbefore) as Hhart.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hafter) as Hhart'.
  destruct Hclock as [_ [Hcycle Hretire]].
  assert (Hmachine : csr_menvcfg (hart_csr trapped) = csr_menvcfg (hart_csr h)).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _)%bool; reflexivity. }
  assert (Hsupervisor : csr_senvcfg (hart_csr trapped) = csr_senvcfg (hart_csr h)).
  { unfold trapped, apply_trap, take_trap. cbn beta zeta. destruct (negb _ && _)%bool; reflexivity. }
  intros r Hin. unfold scalar_board_control_registers in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]].
  - rewrite (scalar_exact_board_sv39_pma _ _ Hcontrols').
    symmetry. exact (scalar_exact_board_sv39_pma _ _ Hcontrols).
  - rewrite (scalar_exact_board_sv39_htif _ _ Hcontrols').
    symmetry. exact (scalar_exact_board_sv39_htif _ _ Hcontrols).
  - exact Hcycle.
  - exact Hretire.
  - exact Hsecurity.
  - now rewrite (R_hart_menvcfg _ _ Hhart'), (R_hart_menvcfg _ _ Hhart).
  - now rewrite (R_hart_senvcfg _ _ Hhart'), (R_hart_senvcfg _ _ Hhart).
Qed.

Theorem scalar_exact_board_ordinary_trap_controls_from_actual_trace `{FloatOps}
    ram_size sys h s step_no sys' s' tlb ic interrupt cause address waiting final_mem trace :
  let board := sail_rva20s64_board_config ram_size in
  let trapped := apply_trap (set_icache (set_tlb h tlb) ic) interrupt cause address in
  R_scalar_exact_board_boundary ram_size sys h s ->
  R_scalar_exact_board_boundary ram_size sys' trapped s' ->
  scalar_board_clocked_macro_execution board step_no sys h s sys' trapped s' ->
  sail_macro_step (sail_scalar_physical_effects board) step_no false (fun _ => true)
    s (mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) waiting s' final_mem trace ->
  Forall (sail_event_preserves_register (ST.R_bitvector_64 ST.mseccfg)) trace ->
  scalar_board_controls_preserved s s'.
Proof.
  intros board trapped Hbefore Hafter Hclock Hrun Htrace.
  apply (scalar_exact_board_ordinary_trap_controls_from_mseccfg_frame ram_size sys h s
    step_no sys' s' tlb ic interrupt cause address Hbefore Hafter Hclock).
  exact (sail_scalar_trace_preserves_register board _ _ _ _ _ _ _ Hrun Htrace).
Qed.
