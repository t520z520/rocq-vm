(** * Exact reset replay of schedules with typed PMP CSR phases *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule SeqMacroOutcome ClockBridge PCBridge CsrComposition
  CsrEquiv_DecodeMscratch IrqEquivTimerProfile BoundaryOutcomeAgreement
  ScheduledOutcomeUniqueness DirectRelaxedBoard ScalarAccessBoardInitialBare ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaMixedRawDataTrapReplay ScalarAccessBoardExactPmaMmioTraceReplay
  ScalarAccessBoardExactPmaLabelledMmioTraceReplay ScalarAccessBoardExactPmaCertifiedMmioReplay
  ScalarAccessPmpSlot16 ScalarAccessPmpSlot16Trace ScalarAccessPmpSlot16CertifiedSchedule
  ScalarAccessPmpcfgCsrWrite ScalarAccessPmpcfgActiveSlot16Trace ScalarAccessPmpaddrIndexedCsr
  ScalarAccessExactBoardRamFetchRegisterFrame ScalarAccessExactBoardPmpCsrCanonicalCertificate.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Definition scalar_exact_board_csr_round_phases ram_size i s mem addr operand rd immediate op : Prop :=
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  let raw := encode_csr_raw addr operand rd immediate op in
  exists cs s_irq fetched fetched_mem body body_mem reentrant ti t_dispatch t_reenter t_fetch t_exec,
    let sampled := sample_retirement_state s_irq in
    let execution := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    macro_ticks_once i /\
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true /\
    sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti /\
    ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt /\
    ST.register_lookup sail_priv_reg s = ST.Machine /\
    sail_run effects (Sail.dispatchInterrupt ST.Machine)
      (sampled, mem) None (sampled, mem) t_dispatch /\
    sail_run effects (Sail.prevent_reentrance ST.TA_Breakpoint ST.Machine)
      (sampled, mem) reentrant (sampled, mem) t_reenter /\
    sail_run effects (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, fetched_mem) t_fetch /\
    scalar_exact_board_ram_fetch_domain ram_size cs s (sail_main_ram mem) /\
    ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") /\
    sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
      (execution, fetched_mem) Sail.RETIRE_SUCCESS (body, body_mem) t_exec /\
    ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt /\
    ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None.

Definition scalar_exact_board_pmp_csr_round_phases ram_size i s mem : Prop :=
  (exists second operand rd immediate modify,
    scalar_exact_board_csr_round_phases ram_size i s mem
      (scalar_pmpcfg_csr_addr second) operand rd immediate (scalar_pmpcfg_active_op modify)) \/
  (exists index operand rd immediate modify, (index < 16)%nat /\
    scalar_exact_board_csr_round_phases ram_size i s mem
      (scalar_pmpaddr_indexed_csr index) operand rd immediate (scalar_pmpcfg_active_op modify)).

Lemma scalar_exact_board_pmp_csr_phases_supply_round_certificate ram_size i s mem :
  scalar_exact_board_pmp_csr_round_phases ram_size i s mem ->
  scalar_pmp_slot16_not_tor_locked s ->
  scalar_pmp_slot16_round_safe ram_size i s mem.
Proof.
  destruct mem as [rom ram].
  intros [(second & operand & rd & immediate & modify & Hphases) |
    (index & operand & rd & immediate & modify & Hindex & Hphases)] Hslot.
  all: destruct Hphases as (cs & s_irq & fetched & fetched_mem & body & body_mem &
    reentrant & ti & t_dispatch & t_reenter & t_fetch & t_exec & Htick & Hmisa &
    Hupdate & Hactive_before & Hpriv & Hdispatch & Hreenter & Hfetch & Hdomain &
    Help & Hexec & Hactive_after & Htrigger).
  - exact (sail_scalar_certify_exact_board_pmpcfg_slot16_round_from_phases
      ram_size cs rom ram i s s_irq fetched fetched_mem body body_mem second operand rd immediate
      modify reentrant ti t_dispatch t_reenter t_fetch t_exec
      Htick Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hdomain Help
      Hslot Hexec Hactive_after Htrigger).
  - exact (sail_scalar_certify_exact_board_pmpaddr_slot16_round_from_phases
      ram_size cs rom ram i s s_irq fetched fetched_mem body body_mem index operand rd immediate
      modify reentrant ti t_dispatch t_reenter t_fetch t_exec
      Htick Hmisa Hupdate Hactive_before Hpriv Hdispatch Hreenter Hfetch Hdomain Help
      Hindex Hexec Hactive_after Htrigger).
Qed.

Lemma scalar_exact_board_schedule_with_pmp_csr_phases ram_size admissible
    s mem inputs boundaries sf memf :
  let effects := sail_scalar_physical_effects (sail_rva20s64_board_config ram_size) in
  sail_macro_schedule effects
    (fun i st m => admissible i st m /\ scalar_exact_board_pmp_csr_round_phases ram_size i st m)
    s mem inputs boundaries sf memf ->
  sail_macro_schedule effects
    (fun i st m => scalar_pmp_slot16_not_tor_locked st ->
      admissible i st m /\ scalar_pmp_slot16_round_safe ram_size i st m)
    s mem inputs boundaries sf memf.
Proof.
  cbn zeta.
  induction 1 as [s mem | s mem i waiting si mi trace inputs boundaries sf mf Hadmit Hrun Hrest IH].
  - constructor.
  - destruct Hadmit as [Hadmit Hphases].
    econstructor; [|exact Hrun|exact IH].
    intro Hslot. split; [exact Hadmit|].
    exact (scalar_exact_board_pmp_csr_phases_supply_round_certificate ram_size i s mem Hphases Hslot).
Qed.

Section PmpCsrReplay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition boundary := scalar_exact_board_machine_pmm_boundary initial_ram disk sectors.

Theorem scalar_exact_board_replay_pmp_csr_phases_from_reset inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle
    (fun i s m => scalar_exact_board_labelled_memory_csr_mmio_input initial_ram disk sectors i s m /\
      scalar_exact_board_pmp_csr_round_phases 0x80000000 i s m)
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_mmio_trace_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    sail_schedule_outcomes handle s0 (board_memory sys0) inputs boundaries
      (map (fun round => macro_boundary_outcome (fst round)) observations) /\
    clos_refl_trans SysState (relaxed_sail_board_step board) sys0 sysf /\
    boundary sysf hf sf /\ memf = board_memory sysf /\
    Forall (fun round => Forall scalar_pmp_slot16_event_safe (snd round)) boundaries /\
    scalar_pmp_slot16_not_tor_locked sf.
Proof.
  intros sys0 h0 s0 Hschedule.
  apply (scalar_exact_board_replay_labelled_memory_csr_mmio_from_reset_with_round_certificates
    initial_ram disk sectors inputs boundaries sf memf).
  exact (scalar_exact_board_schedule_with_pmp_csr_phases
    0x80000000 _ _ _ _ _ _ _ Hschedule).
Qed.

End PmpCsrReplay.
