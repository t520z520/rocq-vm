(** * RV64M retirement at the exact-PMA board boundary *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull XRegBridge MulEquiv_Macro MulEquiv_DivMacro
  ScalarAccessBoardPagedMul ScalarAccessBoardPagedDiv ScalarAccessBoardDispatchMulDiv
  MacroSchedule ICacheBoundary SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessSourceRamTrace ScalarAccessSourceBoardMacro ScalarAccessBoardIntWrite
  ScalarAccessBoardControls ScalarAccessBoardClockSchedule ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaIntWrite ScalarAccessBoardExactPmaFetchFaultSchedule.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_mul_div_from_matched_fetch_with_controls `{FloatOps}
    sys h s step_no (instruction : DecodedMulDiv) (rd : reg_id) tlb ic txns fetched t_fetch :
  let raw := encode_board_mul_div instruction rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := mul_div_value instruction h in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  mul_div_decoded_ok instruction ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final /\
    scalar_board_controls_preserved s final.
Proof.
  intros raw irqs mtime sampled value retired h_final sys_final
    Hboundary Hwait Hnone Hvalid Hmatch Htrace.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (Hsource_decode : decode32 raw = Some (vm_mul_div_instr instruction rd)).
  { unfold raw. destruct instruction as [c|c]; cbn [mul_div_decoded_ok encode_board_mul_div
      vm_mul_div_instr] in Hvalid |- *.
    - exact (ScalarAccessBoardPagedMul.board_mul_decode_source c rd Hvalid).
    - exact (ScalarAccessBoardPagedDiv.board_div_decode_source c rd). }
  assert (Hdecode : forall addressed,
    ST.register_lookup sail_r_misa addressed = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      addressed (sail_mul_div_instr instruction rd) addressed trace).
  { intros addressed Hmf. unfold raw. destruct instruction as [c|c];
      cbn [mul_div_decoded_ok encode_board_mul_div sail_mul_div_instr] in Hvalid |- *.
    - apply ScalarAccessBoardPagedMul.board_mul_decode_sail; [exact Hvalid|].
      now rewrite Hmf, Hmisa.
    - apply ScalarAccessBoardPagedDiv.board_div_decode_sail. rewrite Hmf, Hmisa.
      apply bv_eq. reflexivity. }
  assert (Hexecute : forall body, R_hart (set_icache (set_tlb h tlb) ic) body -> exists trace,
    sail_run (with_registers reject_effects) (Sail.execute (sail_mul_div_instr instruction rd))
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace).
  { intros body Hr. pose proof (R_hart_xregs _ _ Hr) as Hx.
    unfold value. destruct instruction as [c|c];
      cbn [mul_div_decoded_ok sail_mul_div_instr mul_div_value] in Hvalid |- *.
    - now apply execute_mul_body.
    - now apply execute_div_body. }
  assert (Hsource_step :
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_mul_div_instr instruction rd)) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns) retired).
  { intro Hf. unfold retired, value. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|].
    destruct instruction as [c|c]; destruct c; cbn [vm_mul_div_instr vm_mul_instr vm_div_instr
      mul_div_value mul_value div_value];
      first [ (right; right; right; right; left; do 3 eexists; now split)
            | (right; right; right; right; right; left; do 3 eexists; now split) ]. }
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  rewrite Hsource_decode in Hsource.
  exact (scalar_exact_board_int_write_from_fetch_with_controls 0x80000000 sys h s step_no 4 raw
    (vm_mul_div_instr instruction rd) (sail_mul_div_instr instruction rd) (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone
    (fun _ _ _ _ =>
      conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ t_fetch (conj Hfetch (conj Hcache Hframe))))))
    (fun sampled fetched result td tf te _ Hmf Hlanding Hdispatch Hgenerated Hexec =>
      scalar_sail_base_write_active board (board_memory sys) s sampled fetched result step_no raw
        (sail_mul_div_instr instruction rd) td tf te Hdecode Hmf Hlanding Hdispatch Hgenerated Hexec)
    Hexecute Hsource_step Htrace).
Qed.

Theorem scalar_exact_board_mul_div_from_matched_fetch `{FloatOps}
    sys h s step_no (instruction : DecodedMulDiv) (rd : reg_id) tlb ic txns fetched t_fetch :
  let raw := encode_board_mul_div instruction rd in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  let value := mul_div_value instruction h in
  let retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
    (bv_add_Z (hart_pc h) 4) in
  let h_final := set_sbuf retired [] in
  let sys_final := scalar_source_board_tick (scalar_source_board h_final sys (sys_ram sys)) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  mul_div_decoded_ok instruction ->
  scalar_exact_board_fetch_match h sampled (sys_rom sys) (sys_ram sys) txns
    (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  Forall scalar_ram_load_store_success txns ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h (sys_ram sys)
      (mkHartMacroObservation HRetired txns) h_final (sys_ram sys) /\
    sail_macro_step handle step_no false (fun _ => true)
      s (board_memory sys) false final (board_memory sys) trace /\
    sail_macro_observes_hart_outcome handle step_no false s (board_memory sys) false trace HRetired /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final h_final final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final h_final final.
Proof.
  cbv zeta.
  intros Hboundary Hwait Hnone Hvalid Hfetch Htrace.
  destruct (scalar_exact_board_mul_div_from_matched_fetch_with_controls
    sys h s step_no instruction rd tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hvalid Hfetch Htrace)
    as (final & trace & Hsource & Hmacro & Houtcome & Hclocked & Hexact & _).
  exists final, trace. exact (conj Hsource (conj Hmacro (conj Houtcome (conj Hclocked Hexact)))).
Qed.

Definition scalar_exact_board_mul_div_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists instruction rd fetched trace,
    mul_div_decoded_ok instruction /\
    sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base (encode_board_mul_div instruction rd)) (fetched, mem) trace).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_mul_div_round i sys h s :
  related sys h s ->
  scalar_exact_board_mul_div_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros (Hreach & Hcoherent & Hboundary)
    (_ & _ & Hactive & Hdispatch & instruction & rd & fetched & t_fetch & Hvalid & Hactual).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s (encode_board_mul_div instruction rd)
    fetched t_fetch Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct (scalar_exact_board_mul_div_from_matched_fetch sys h s (input_step_no i)
    instruction rd tlb ic txns fetched t_fetch Hboundary Hwait Hnone Hvalid Hmatch Htrace)
    as (final & trace & _ & Hrun & _ & Hclocked & Hexact).
  set (h' := set_sbuf (retire_to
    (write_xreg (set_icache (set_tlb h tlb) ic) rd (mul_div_value instruction h))
    (bv_add_Z (hart_pc h) 4)) []).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  destruct Hclocked as [[Hsource _ _] _].
  exists sys', h', final, trace. split; [exact Hsource|]. split; [exact Hrun|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hexact].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
    unfold h', retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
