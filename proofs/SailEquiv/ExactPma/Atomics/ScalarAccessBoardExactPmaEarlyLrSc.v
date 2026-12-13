(** * Exact-PMA replay of misaligned LR and SC before data translation *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge HartStateEquiv
  IrqEquivUpdateFull MacroSchedule ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler ScalarAccessLrScRawDecode
  ScalarAccessLrScMisaligned ScalarAccessBoardLrScMisaligned ScalarAccessBoardDispatchLrScMisaligned
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaEarlyAddressTrap ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_misaligned_lrsc_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h, related sys h s -> mem = board_memory sys ->
      bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
      scalar_base_misaligned_lrsc_encoding h s raw).

Theorem scalar_exact_board_misaligned_lrsc_round i sys h s :
  related sys h s ->
  scalar_exact_board_misaligned_lrsc_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated (_ & _ & Hactive & Hdispatch & raw & fetched & tf & Hactual & Hpolicy).
  pose proof (Hpolicy sys h Hrelated eq_refl) as [Hop Hencoding].
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  set (cfg := board_to_platform_cfg board 0).
  set (h_read := set_icache (set_tlb h tlb) ic).
  destruct Hencoding as [aw aq rl rd rs1 Hdecode Halign Hpmm_machine |
    aw aq rl rd rs1 rs2 Hdecode Halign Hpmm_machine]; rewrite Hdecode in Hsource_fetch.
  - set (sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
    set (va := read_xreg h rs1).
    set (code := exception_code ExcLoadAccessFault).
    set (htrap := apply_trap h_read false code va).
    set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
    assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched nil).
    { rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 Hop Hdecode). constructor. }
    pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccLoad) Hpmm_machine) as Hmask.
    pose proof (scalar_source_lr_misaligned_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic aw aq rl rd rs1 Hwait Hnone) as Hsource.
    destruct (scalar_exact_board_address_trap_from_fetch 0x80000000 sys h s (input_step_no i)
      raw txns tlb ic (I_LR aw aq rl rd rs1) sail_insn va ExcLoadAccessFault (ST.E_Load_Access_Fault tt)
      Hboundary Hwait Hnone
      ltac:(exact (conj Hsource_fetch (conj Hbus
        (ex_intro _ fetched (ex_intro _ tf (ex_intro _ nil
          (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe)))))))))
      Htrace ScalarAccessLoad
      ltac:(intros body Hbody Hcontrols HS;
        exact (sail_board_lr_misaligned_body_from_profile board h_read body (board_memory sys)
          aw aq rl rs1 rd Hbody Hpaging Hsatp Hstatus HS
          (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask) Halign))
      (fun Hfetch_source => Hsource Hfetch_source Halign)
      Hepc Hsd (fun _ => Hnonguest) (Hvec code))
      as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
    exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hfinal].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); exact Hicache.
  - set (sail_insn := ST.STORECON (aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
    set (va := read_xreg h rs1).
    set (code := exception_code ExcStoreAccessFault).
    set (htrap := apply_trap h_read false code va).
    set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
    assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched nil).
    { rewrite (scalar_decoded_sc_sail_decode raw aw aq rl rd rs1 rs2 Hop Hdecode). constructor. }
    pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccStore) Hpmm_machine) as Hmask.
    pose proof (scalar_source_sc_misaligned_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) h txns 4 raw tlb ic aw aq rl rd rs1 rs2 Hwait Hnone) as Hsource.
    destruct (scalar_exact_board_address_trap_from_fetch 0x80000000 sys h s (input_step_no i)
      raw txns tlb ic (I_SC aw aq rl rd rs1 rs2) sail_insn va ExcStoreAccessFault (ST.E_SAMO_Access_Fault tt)
      Hboundary Hwait Hnone
      ltac:(exact (conj Hsource_fetch (conj Hbus
        (ex_intro _ fetched (ex_intro _ tf (ex_intro _ nil
          (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe)))))))))
      Htrace ScalarAccessStore
      ltac:(intros body Hbody Hcontrols HS;
        exact (sail_board_sc_misaligned_body_from_profile board h_read body (board_memory sys)
          aw aq rl rs1 rs2 rd Hbody Hpaging Hsatp Hstatus HS
          (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask) Halign))
      (fun Hfetch_source => Hsource Hfetch_source Halign)
      Hepc Hsd (fun _ => Hnonguest) (Hvec code))
      as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
    exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
    split.
    + eapply rt_trans; [exact Hreach|].
      now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
    + split; [|exact Hfinal].
      change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
      unfold htrap, apply_trap, take_trap. cbn beta zeta.
      destruct (_ && _); exact Hicache.
Qed.

End Replay.
