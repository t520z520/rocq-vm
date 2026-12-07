(** * Add covered observed split STORE protection traps to finite RAM replay *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus SailScalarPhysicalBus
  SeqMacroOutcome BoundaryOutcomeAgreement MacroSchedule PCBridge ClockBridge IrqEquivUpdateFull
  MemComposition ScalarAccessExecuteStore ScalarAccessPointerMask ScalarAccessBoardControls
  ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessSourceTranslationDeterminism
  ScalarAccessBoardExactPmaReachableSplitStoreProtection
  ScalarAccessBoardExactPmaRawRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessBoardExactPmaRawStoreProtectionOutcomeSchedule ScalarAccessBoardInitialBare ScalarAccessBoardExactPma.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_served_store_protection_route cs priv tlb va len ram : Prop :=
  exists pa retained_tlb walk,
    translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa retained_tlb) /\
    bus_txns_step bus walk ram ram /\
    (pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).

(** An independently served translation for the same fragment cannot fault
    in translation or select an accepted address outside RAM. *)
Lemma scalar_exact_board_served_store_protection_route_reflects cs priv tlb va len ram walk result :
  scalar_exact_board_served_store_protection_route cs priv tlb va len ram ->
  translate_addr_direct cfg cs tlb priv AccStore va walk result ->
  bus_txns_step bus walk ram ram ->
  exists pa retained_tlb,
    result = TransOk pa retained_tlb /\
    (pma_check_range cfg pa (Z.of_nat len) AccStore false false = None \/
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = true).
Proof.
  intros (pa & retained_tlb & known_walk & Hknown & Hknown_bus & Hpolicy) Hactual Hactual_bus.
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb priv AccStore va
    walk result known_walk (TransOk pa retained_tlb) Hactual Hknown Hactual_bus Hknown_bus)
    as (_ & Hresult).
  exists pa, retained_tlb. exact (conj Hresult Hpolicy).
Qed.

Definition scalar_exact_board_served_split_store_protection_routes cs priv tlb va first width bytes ram : Prop :=
  exists pa_low mid_tlb walk_low,
    let mid_ram := mem_write_bytes ram pa_low (firstn (Z.to_nat first) bytes) in
    translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) /\
    bus_txns_step bus walk_low ram ram /\
    (pma_check_range cfg pa_low first AccStore false false = None \/
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low (Z.to_nat first) = true) /\
    scalar_exact_board_served_store_protection_route cs priv mid_tlb (@add_vec_int 64 va first)
      (Z.to_nat (width - first)) mid_ram.

Lemma scalar_exact_board_served_split_store_low_route cs priv tlb va first width bytes ram :
  0 <= first ->
  scalar_exact_board_served_split_store_protection_routes cs priv tlb va first width bytes ram ->
  scalar_exact_board_served_store_protection_route cs priv tlb va (Z.to_nat first) ram.
Proof.
  intros Hfirst (pa & retained_tlb & walk & Htranslate & Hbus & Hpolicy & _).
  exists pa, retained_tlb, walk.
  split; [exact Htranslate|]. split; [exact Hbus|].
  now rewrite Z2Nat.id by exact Hfirst.
Qed.

Lemma scalar_exact_board_served_store_protection_route_excludes_residual cs priv tlb va len ram walk result :
  scalar_exact_board_served_store_protection_route cs priv tlb va len ram ->
  translate_addr_direct cfg cs tlb priv AccStore va walk result ->
  bus_txns_step bus walk ram ram ->
  ((exists exc, result = TransFault exc) \/
   (exists pa retained_tlb attrs,
     result = TransOk pa retained_tlb /\
     pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs /\
     sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa len = false)) ->
  False.
Proof.
  intros Hroute Hactual Hbus Hresidual.
  destruct (scalar_exact_board_served_store_protection_route_reflects
    cs priv tlb va len ram walk result Hroute Hactual Hbus) as (pa & retained_tlb & -> & Hpolicy).
  destruct Hresidual as [(exc & Hefault) | (actual_pa & actual_tlb & attrs & Heok & Hpma & Hrange)].
  - discriminate Hefault.
  - injection Heok as Hpa Htlb. subst actual_pa actual_tlb.
    destruct Hpolicy as [Hdenied|Hinside].
    + pose proof (eq_trans (eq_sym Hdenied) Hpma) as Himpossible. discriminate Himpossible.
    + pose proof (eq_trans (eq_sym Hinside) Hrange) as Himpossible. discriminate Himpossible.
Qed.

Lemma scalar_exact_board_served_split_store_high_route cs priv tlb va first width bytes ram
    pa_low mid_tlb walk_low :
  scalar_exact_board_served_split_store_protection_routes cs priv tlb va first width bytes ram ->
  translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low mid_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  scalar_exact_board_served_store_protection_route cs priv mid_tlb (@add_vec_int 64 va first)
    (Z.to_nat (width - first)) (mem_write_bytes ram pa_low (firstn (Z.to_nat first) bytes)).
Proof.
  intros (known_pa & known_tlb & known_walk & Hknown & Hknown_bus & _ & Hhigh)
    Hactual Hactual_bus.
  destruct (scalar_source_direct_translation_ram_deterministic
    (vb_ram_base board) (vb_ram_size board) ram cfg cs tlb priv AccStore va
    walk_low (TransOk pa_low mid_tlb) known_walk (TransOk known_pa known_tlb)
    Hactual Hknown Hactual_bus Hknown_bus) as (_ & Hresult).
  injection Hresult as Hpa Htlb. now subst known_pa known_tlb.
Qed.

Section SplitStoreProtectionSchedule.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition boundary := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

(** The input supplies the covered branch of the reached split STORE
    classifier. That branch retains the actual virtual error and the
    served data StoreFault, in addition to the next exact boundary. *)
Definition scalar_exact_board_observed_split_store_protection_input i s mem : Prop :=
  input_exit_wait i = false /\ input_tick i = (fun _ => true) /\
  forall sys h waiting final final_mem trace,
    mem = board_memory sys ->
    boundary sys h s ->
    scalar_pmm_disabled s PrivM ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists w (imm : bv 12) rs1 rs2 first tlb ic fetch_txns
        fetched t_fetch fault_priv context fault_pc executed t_virtual
        trapped sys' final_ram data_txns address retained_tlb,
      let raw := encode_store w imm rs1 rs2 in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let va := bv_add (read_xreg h rs1) (sext64 imm) in
      let ram := sys_ram sys in
      let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
      let code := exception_code ExcStoreAccessFault in
      0 < first < width_bytes_Z w /\
      @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
        ST.returnM (first, width_bytes_Z w - first) /\
      translation_active cs (effective_priv cs priv AccStore) = true /\
      fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) /\
      bus_txns_step bus fetch_txns ram ram /\
      scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
        (sys_rom sys) ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic)
        (ST.F_Base raw) tlb fetched t_fetch /\
      sail_run handle
        (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
          (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
        (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
      sail_exception_outcome context = HTrap false code address /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
        (word_to_le_bytes w (read_xreg h rs2)) data_txns
        (StoreFault ExcStoreAccessFault address [] retained_tlb) /\
      bus_txns_step bus data_txns ram final_ram /\
      waiting = false /\
      final_mem = board_memory sys' /\
      sys_ram sys' = final_ram /\ hart_icache trapped = ic /\ hart_tlb trapped = retained_tlb /\
      hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) bus h ram
        (mkHartMacroObservation (HTrap false code address) (fetch_txns ++ data_txns))
        trapped final_ram /\
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace (HTrap false code address) /\
      scalar_board_clocked_macro_execution board (input_step_no i) sys h s sys' trapped final /\
      boundary sys' trapped final /\ scalar_board_controls_preserved s final.

Theorem scalar_exact_board_observed_split_store_protection_is_framed i s mem :
  scalar_exact_board_observed_split_store_protection_input i s mem ->
  scalar_exact_board_framed_ram_trap_input initial_ram disk sectors i s mem.
Proof.
  intros (_ & _ & Hcovered) sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun.
  destruct (Hcovered sys h waiting final final_mem trace Hmem Hinvariant Hpmm Hrun)
    as (w & imm & rs1 & rs2 & first & tlb & ic & fetch_txns &
        fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual &
        trapped & sys' & final_ram & data_txns & address & retained_tlb &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hmemory & Hram & _ & _ &
        Hsource & Hobserve & Hclock & Hnext & Hcontrols).
  subst mem.
  exists sys', trapped, (exception_code ExcStoreAccessFault), address, (fetch_txns ++ data_txns).
  split; [exact Hmemory|]. constructor; try assumption.
  rewrite Hram. exact Hsource.
Qed.

Definition scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input i s mem : Prop :=
  scalar_exact_board_ram_outcome_schedule_with_store_protection_input initial_ram disk sectors i s mem \/
  scalar_exact_board_observed_split_store_protection_input i s mem.

Theorem scalar_exact_board_ram_outcome_schedule_with_split_store_protection_matcher :
  scalar_exact_board_ram_outcome_matcher initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input.
Proof.
  intros i sys h s waiting final final_mem trace Hinvariant Hpmm [Hprior | Hsplit] Hrun.
  - exact (scalar_exact_board_ram_outcome_schedule_with_store_protection_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm Hprior Hrun).
  - apply (scalar_exact_board_raw_ram_outcome_schedule_matcher initial_ram disk sectors
      i sys h s waiting final final_mem trace Hinvariant Hpmm); [|exact Hrun].
    right. now apply scalar_exact_board_observed_split_store_protection_is_framed.
Qed.

Theorem scalar_exact_board_replay_ram_outcome_schedule_with_split_store_protection_from_reset
    inputs boundaries sf memf :
  let sys0 := scalar_board_reset_sys 0x80000000 initial_ram disk sectors in
  let h0 := scalar_board_reset_hart in
  let s0 := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  sail_macro_schedule handle scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input
    s0 (board_memory sys0) inputs boundaries sf memf ->
  exists sysf hf observations,
    scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys0 h0 s0
      inputs boundaries observations sysf hf /\
    boundary sysf hf sf /\ scalar_pmm_disabled sf PrivM /\ memf = board_memory sysf.
Proof.
  intros sys0 h0 s0 Hschedule.
  exact (scalar_exact_board_replay_ram_outcome_schedule_from_reset initial_ram disk sectors
    scalar_exact_board_ram_outcome_schedule_with_split_store_protection_input
    inputs boundaries sf memf
    scalar_exact_board_ram_outcome_schedule_with_split_store_protection_matcher Hschedule).
Qed.
End SplitStoreProtectionSchedule.
