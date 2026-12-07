(** * Exact-PMA replay of straight-line base integer writeback *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv IrqEquivTimerProfile
  IrqEquivUpdateFull MacroSchedule ICacheBoundary XRegBridge ScalarAccessBoardIntWrite
  ScalarAccessBoardExactPmaIntWrite
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardBoundaryComposition ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Theorem scalar_exact_board_base_write_round i sys h s raw fetched tf ins sail_insn rd value :
  let cfg := board_to_platform_cfg board 0 in
  related sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None ->
  sail_run handle (Sail.fetch tt)
    (sample_retirement_state (sail_mip_before_callback s), board_memory sys)
    (ST.F_Base raw) (fetched, board_memory sys) tf ->
  decode32 raw = Some ins ->
  (forall ps, ST.register_lookup sail_r_misa ps = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      ps sail_insn ps trace) ->
  (forall body tlb ic, R_hart (set_icache (set_tlb h tlb) ic) body ->
    exists trace, sail_run (with_registers reject_effects) (Sail.execute sail_insn)
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd value) trace) ->
  (forall txns tlb ic,
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some ins) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h (HRetired, HBus txns)
      (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value) (bv_add_Z (hart_pc h) 4))) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros cfg (Hreach & Hcoherent & Hboundary) Hwait Hnone Hactual Hdecode Hsail Hexec Hstep.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Halign & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Halign Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct Hmatch as (Hsource & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  rewrite Hdecode in Hsource.
  destruct (scalar_exact_board_int_write_from_fetch 0x80000000 sys h s (input_step_no i) 4
    raw ins sail_insn (ST.F_Base raw)
    rd value tlb ic txns Hboundary Hwait Hnone)
    as (final & trace & _ & Hrun & _ & Hclocked & Hexact).
  - intros _ _ _ _. exact (conj Hsource (conj Hbus (ex_intro _ fetched (ex_intro _ tf
      (conj Hfetch (conj Hcache Hframe)))))).
  - intros sampled ps result td tf' te _ Hdecode_misa Hlanding Hd Hf He.
    exact (scalar_sail_base_write_active board (board_memory sys) s sampled ps result
      (input_step_no i) raw sail_insn td tf' te Hsail Hdecode_misa Hlanding Hd Hf He).
  - intros body Hr. exact (Hexec body tlb ic Hr).
  - exact (Hstep txns tlb ic).
  - exact Htrace.
  - set (h' := set_sbuf (retire_to
      (write_xreg (set_icache (set_tlb h tlb) ic) rd value)
      (bv_add_Z (hart_pc h) 4)) []).
    set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
    destruct Hclocked as [[Hsource_steps _ _] _].
    exists sys', h', final, trace. split; [exact Hsource_steps|]. split; [exact Hrun|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hexact].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache h')).
      unfold h', retire_to, write_xreg.
      destruct (bool_decide (bv_unsigned rd = 0)); exact Hicache.
Qed.

End Replay.
