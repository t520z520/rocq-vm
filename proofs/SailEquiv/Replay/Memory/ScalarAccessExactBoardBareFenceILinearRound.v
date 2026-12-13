(** Closed typed aligned FENCE.I provider for the generic linear RAM schedule.
    The checked aligned fetch callback supplies the matched source/Sail fetch;
    the FENCE.I round supplies the typed retired step and successor invariant. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareFenceIForwardRound.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardBareAlignedFetchCallback.
From RocqVMProofs.SailEquiv Require Import ScalarAccessExactBoardLinearRamSchedule.
From RocqVMProofs.SailEquiv Require Import SailBridge.
From RocqVMProofs.SailEquiv Require Import SailRun.
From RocqVMProofs.SailEquiv Require Import SailMacro.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus.
From RocqVMProofs.SailEquiv Require Import MacroSchedule.
From RocqVMProofs.SailEquiv Require Import HartStateEquiv.
From RocqVMProofs.SailEquiv Require Import FenceEquiv.
From RocqVMProofs.SailEquiv Require Import PCBridge.
From RocqVMProofs.SailEquiv Require Import ClockBridge.
From RocqVMProofs.SailEquiv Require Import TryStepSuccess.
From RocqVMProofs.SailEquiv Require Import IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SeqMacroOutcome.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaRamOutcomeSchedule.
From RocqVMProofs.SailEquiv Require Import ScalarAccessDirectTranslationCache.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceRamTrace.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require Import ICacheBoundary.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardFenceIRawNonCompressed.
From RocqVMProofs.SailEquiv Require Import BareFetch.
Import ListNotations.
Open Scope Z_scope.

Local Definition fencei_linear_board := sail_rva20s64_board_config 0x80000000.
Local Definition fencei_linear_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition fencei_linear_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs fencei_linear_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.
Local Definition fencei_linear_retired (h : HartState) (tlb : TlbState) :=
  set_sbuf (retire_to (set_icache (set_tlb h tlb) ∅)
    (bv_add_Z (hart_pc h) 4)) [].
Local Definition fencei_linear_tick (h : HartState) (sys : SysState) :=
  scalar_source_board_tick (scalar_source_board h sys (sys_ram sys)).

Definition exact_fencei_step := unit.
Definition exact_fencei_advance (_ : exact_fencei_step) : Z := 4.
Definition exact_fencei_ready := scalar_bare_fencei_source_ready.
Definition exact_fencei_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (_ : exact_fencei_step) : Prop :=
  Z.rem (bv_unsigned pc) 4 = 0 /\
  decode32 (ram_word32 ram pc) = Some I_FenceI /\
  range_contains (vb_ram_base fencei_linear_board) (vb_ram_size fencei_linear_board)
    pc W4 = true /\
  pmp_check pmp PrivM pc W4 AccFetch = true.

Section FenceIProvider.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Theorem scalar_exact_board_bare_fencei_linear_provider :
  @linear_round_provider FO initial_ram disk sectors
    exact_fencei_step exact_fencei_advance exact_fencei_ready
    exact_fencei_head fencei_linear_input.
Proof.
  unfold linear_round_provider.
  intros sys h s n x Hinv Hready Hhead.
  destruct x.
  destruct Hhead as (Halign & Hdecode & Hrange & Hpmp).
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  assert (Hlow : bv_extract 0 2 (ram_word32 (sys_ram sys) (hart_pc h)) = Z_to_bv 2 3).
  { exact (scalar_fencei_raw_low_bits _ Hdecode). }
  assert (Hcoherent : icache_byte_matches_ram (sys_ram sys) (hart_icache h)).
  { exact (proj1 (proj2 Hinv)). }
  set (raw := ram_word32 (sys_ram sys) (hart_pc h)).
  set (ic1 := icache_insert_half (hart_icache h) (hart_pc h)
      (ram_half (sys_ram sys) (hart_pc h))).
  set (ic := icache_insert_half ic1 (bv_add_Z (hart_pc h) 2)
      (ram_half (sys_ram sys) (bv_add_Z (hart_pc h) 2))).
  assert (Hfetch_callback : forall sampled,
      R_hart h sampled ->
      R_scalar_direct_translation_cache (hart_tlb h) sampled ->
      scalar_exact_board_sv39_controls 0x80000000 sampled ->
      ST.register_lookup sail_r_misa sampled = ST.register_lookup sail_r_misa s ->
      fetch_instr_direct (board_to_platform_cfg fencei_linear_board 0) h
        (fetch32_txns (sys_ram sys) (hart_pc h))
        (FetchOk 4 raw (Some I_FenceI) (hart_tlb h) ic) /\
      bus_txns_step (ram_bus_step (vb_ram_base fencei_linear_board)
        (vb_ram_size fencei_linear_board))
        (fetch32_txns (sys_ram sys) (hart_pc h)) (sys_ram sys) (sys_ram sys) /\
      exists fetched ftrace,
        sail_run (sail_scalar_physical_effects fencei_linear_board) (Sail.fetch tt)
          (sampled, fencei_linear_memory sys) (ST.F_Base raw)
          (fetched, fencei_linear_memory sys) ftrace /\
        R_scalar_direct_translation_cache (hart_tlb h) fetched /\
        (forall r, r <> sail_tlb_reg ->
          ST.register_lookup r fetched = ST.register_lookup r sampled)).
  { intros sampled Hrel Hcache Hcontrols Hmisa'.
    destruct (scalar_exact_board_bare_aligned_fetch_callback sys h
        Hcoherent Hpriv Hbare Hlegal Halign Hrange Hpmp Hlow
        sampled Hrel Hcache Hcontrols)
      as (Hsource_fetch & Hbus & _ & fetched & ftrace & Hfetch_run & _ & Hfetch_cache & Hframe).
    change (fetch_instr_direct (board_to_platform_cfg fencei_linear_board 0)
      h (fetch32_txns (sys_ram sys) (hart_pc h))
      (FetchOk 4 raw (decode32 raw) (hart_tlb h) ic)) in Hsource_fetch.
    rewrite Hdecode in Hsource_fetch.
    split; [exact Hsource_fetch|]. split; [exact Hbus|].
    exists fetched, ftrace. exact (conj Hfetch_run (conj Hfetch_cache Hframe)). }
  assert (Hsafe : Forall scalar_ram_load_store_success
      (fetch32_txns (sys_ram sys) (hart_pc h))).
  { unfold fetch32_txns. constructor; [apply scalar_ram_read_txn_success|].
    constructor; [apply scalar_ram_read_txn_success|constructor]. }
  destruct (scalar_exact_board_bare_fencei_forward_round
      initial_ram disk sectors sys h s n (hart_tlb h) ic
      Hinv (conj Hwait (conj Hpriv (conj Hmie Hlegal))) Hdecode Hfetch_callback Hsafe)
    as (fetched & t_fetch & paired_trace & Hpc & Hsource & Hfetch_run & Hmacro
      & Houtcome & Hrelated & Hclock & Hinv' & Hready' & Hcontrols & Hmmio
      & Hicache & Hdet).
  set (txns := fetch32_txns (sys_ram sys) (hart_pc h)).
  set (h' := fencei_linear_retired h (hart_tlb h)).
  set (sys' := fencei_linear_tick h' sys).
  set (final := tick_clock_state (successful_try_step_state
    (put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)))).
  set (observation := mkHartMacroObservation HRetired txns).
  exists h', sys', final, paired_trace, observation.
  split; [exact Hpc|].
  split; [change (csr_pmp (hart_csr h') = csr_pmp (hart_csr h));
    unfold h', fencei_linear_retired; cbn [set_sbuf retire_to set_icache set_tlb
      set_pc set_csr bump_counters bump_counters_with set_counters]; reflexivity|].
  split; [exact Hready'|].
  split; [reflexivity|]. split; [reflexivity|].
  split.
  - constructor; [exact Hsource|exact Houtcome|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects fencei_linear_board)
      n false (fun _ => true) s (fencei_linear_memory sys) false final
      (fencei_linear_memory sys') paired_trace).
    unfold sys', fencei_linear_memory. cbn [fencei_linear_tick scalar_source_board_tick
      scalar_source_board]. exact Hmacro.
Qed.
End FenceIProvider.
