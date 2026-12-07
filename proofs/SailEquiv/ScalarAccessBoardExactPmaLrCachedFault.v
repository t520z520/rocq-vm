(** * Exact-PMA replay of aligned LR faults from a denied Sv39 cache entry *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge HartStateEquiv
  IrqEquivTimerProfile PmpEquiv IrqEquivUpdateFull MacroSchedule ICacheBoundary
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarAccessBoardTranslationProfile
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler ScalarAccessLrScRawDecode
  ScalarAccessPaging ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessAtomicCachedTranslationFault ScalarAccessAtomicNoncanonicalFault
  Sv39EquivAtomicPermission Sv39EquivWalkBody
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaEarlyAddressTrap ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaLrTrap.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_board_lr_cached_fault_body_from_profile board h s rom ram aw aq rl rs1 rd e :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := read_xreg h rs1 in
  let mem := mkSailPhysicalMemory rom ram in
  let ctx := scalar_address_exception_context (ST.E_Load_Page_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  R_scalar_direct_translation_cache (hart_tlb h) s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  Sail._get_MEnvcfg_SSE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  Sail._get_MEnvcfg_PBMTE (ST.register_lookup (ST.R_bitvector_64 ST.menvcfg) s) =
    MachineWord.N_to_word 1 0 ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translation_active cs eff = true ->
  sv39_va_canonical va = true ->
  tlb_direct_lookup (hart_tlb h) (satp_asid (csr_satp cs)) va = Some e ->
  pte_check_perm cs eff AccLoad (tlb_pte e) = false ->
  exists trace, sail_run handle
    (Sail.execute (ST.LOADRES (aq, rl, ST.Regidx rs1, width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)))
    (s, mem) result (s, mem) trace.
Proof.
  intros handle cs priv eff va mem ctx result Hrel Hcache Hprofile Hsatp Hstatus HS Hpmm Hukte
    Hsse Hpbmt Halign Hactive Hcanonical Hlookup Hdeny.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  assert (Hnotmachine : eff <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  destruct (Hpaging Hnotmachine) as (_ & Hmisa & Hsxl & _).
  destruct (scalar_sv39_cached_atomic_fault_from_direct_translation_cache board
    (board_to_platform_cfg board 0) h s rom ram AccLoad va (ST.LoadReserved (aq, rl, ST.Data))
    (pmp_sail_priv eff) e Hrel Hcache Hactive Hcanonical Hpriv (Sv39AtomicPermLR aq rl)
    Hmisa Hsxl Hukte Hsse Hpbmt Hlookup Hdeny) as (_ & ttranslate & Htranslate & _).
  exact (sail_board_lr_translation_fault_body_from_context board h s mem aw aq rl rs1 rd
    (ST.E_Load_Page_Fault tt) ttranslate Hrel Hpaging Hstatus HS Hpmm Halign Htranslate).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_lr_cached_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists raw aw aq rl rd rs1 fetched trace,
    bv_extract 0 7 raw = Z_to_bv 7 0x2F /\
    decode32 raw = Some (I_LR aw aq rl rd rs1) /\
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h txns tlb ic,
      related sys h s -> mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccLoad in
      let va := read_xreg h rs1 in
      is_aligned va (atomic_width_to_access aw) = true /\
      translation_active cs eff = true /\
      sv39_va_canonical va = true /\
      exists e,
        tlb_direct_lookup tlb (satp_asid (csr_satp cs)) va = Some e /\
        pte_check_perm cs eff AccLoad (tlb_pte e) = false).

Theorem scalar_exact_board_lr_cached_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_lr_cached_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & raw & aw & aq & rl & rd & rs1 & fetched & tf & Hop & Hdecode &
     Hactual & Hpolicy).
  pose proof Hrelated as (Hreach & Hcoherent & Hboundary).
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
  destruct (Hpolicy sys h txns tlb ic Hrelated eq_refl Hsource_fetch)
    as (Halign & Htranslated & Hcanonical & entry & Hlookup & Hdeny).
  rewrite Hdecode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.LOADRES (aq, rl, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (va := read_xreg h rs1).
  set (code := exception_code ExcLoadPageFault).
  set (htrap := apply_trap h_read false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { rewrite (scalar_decoded_lr_sail_decode raw aw aq rl rd rs1 Hop Hdecode). constructor. }
  assert (Hmask : scalar_pmm_disabled s (effective_priv (hart_csr h) (hart_priv h) AccLoad)).
  { apply Hpmm. intro Hmachine.
    unfold translation_active in Htranslated. now rewrite Hmachine in Htranslated. }
  destruct (scalar_exact_board_address_trap_from_fetch_with_cache 0x80000000 sys h s (input_step_no i)
    raw txns tlb ic (I_LR aw aq rl rd rs1) sail_insn va ExcLoadPageFault (ST.E_Load_Page_Fault tt)
    Hboundary Hwait Hnone
    ltac:(split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
    Htrace ScalarPageLoad
    ltac:(intros body Hbody Hcontrols Hbody_cache HS;
      assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
      [eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
        intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
        unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
      destruct Hexact_controls as [_ _ Hukte Hsse Hpbmt];
      exact (sail_board_lr_cached_fault_body_from_profile board h_read body (sys_rom sys) (sys_ram sys)
        aw aq rl rs1 rd entry Hbody Hbody_cache Hpaging Hsatp Hstatus HS
        (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask)
        (fun _ => Hukte) Hsse Hpbmt Halign Htranslated Hcanonical Hlookup Hdeny))
    ltac:(intros Hfetch_source;
      exact (scalar_source_atomic_translation_fault cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h (I_LR aw aq rl rd rs1) aw rs1 AccLoad true txns 4 raw tlb ic
        Hwait Hnone Hfetch_source (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
        ltac:(cbn [scalar_atomic_source_access]; repeat split) Halign
        ltac:(eapply TransDirect_TlbHitFault; eassumption)))
    Hepc Hsd (fun _ => Hnonguest) (Hvec code))
    as (final & trace & _ & Hsail & _ & [[Hschedule _ _] _] & Hfinal).
  exists sys_final, htrap, final, trace. split; [exact Hschedule|]. split; [exact Hsail|].
  split.
  - eapply rt_trans; [exact Hreach|].
    now apply ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_silent_steps_reachable.
  - split; [|exact Hfinal].
    change (icache_byte_matches_ram (sys_ram sys) (hart_icache htrap)).
    unfold htrap, apply_trap, take_trap. cbn beta zeta.
    destruct (_ && _); exact Hicache.
Qed.

End Replay.
