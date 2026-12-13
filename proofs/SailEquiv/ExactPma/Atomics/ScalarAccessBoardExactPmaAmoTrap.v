(** * Exact-PMA replay of noncanonical AMO.W and AMO.D translation faults *)
From Stdlib Require Import List ZArith Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Sv39 Hart Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailScalarPhysicalBusEmbed ClockBridge PCBridge
  HartStateEquiv MachineRegisterEquiv PmpEquiv IrqEquivTimerProfile XRegBridge
  IrqEquivUpdateFull MacroSchedule ICacheBoundary ScalarAccessPointerMask
  ScalarAccessBoardControls ScalarAccessBoardTranslationProfile ScalarAccessOrdinaryTrapHandler
  ScalarAccessPaging ScalarAccessBoardAtomicGeometry
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessAtomicExecuteFault ScalarAccessAtomicNoncanonicalFault Sv39EquivCanonical
  Sv39EquivAtomicPermission Sv39EquivWalkBody AmoEquivRam
  ScalarAccessBoardPagedAmoExecute ScalarAccessAmoEncoding ScalarAccessAmoSailDecode
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaEarlyAddressTrap ScalarAccessBoardClockSchedule ScalarAccessSourceBoardMacro.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_board_amo_noncanonical_body_from_profile board h s rom ram aw op aq rl rs1 rs2 rd :
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccAMO in
  let va := read_xreg h rs1 in
  let mem := mkSailPhysicalMemory rom ram in
  let sop := sail_amoop_of_vm op in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Page_Fault tt) va in
  let result := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
  R_hart h s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  scalar_pmm_disabled s eff ->
  (pmp_sail_priv eff = ST.User ->
    Sail._get_SEnvcfg_UKTE (ST.register_lookup (ST.R_bitvector_64 ST.senvcfg) s) =
      MachineWord.N_to_word 1 0) ->
  is_aligned va (atomic_width_to_access aw) = true ->
  translation_active cs eff = true ->
  sv39_va_canonical va = false ->
  exists trace, sail_run handle
    (Sail.execute (ST.AMO (sop, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
      width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)))
    (s, mem) result (s, mem) trace.
Proof.
  intros handle cs priv eff va mem sop ctx result Hrel Hprofile Hsatp Hstatus HS Hpmm Hukte
    Halign Hactive Hcanonical.
  pose proof (scalar_paging_registers_from_hart h s eff Hrel Hprofile Hsatp) as Hpaging.
  assert (Hnotmachine : eff <> PrivM).
  { intro Hmachine. unfold translation_active in Hactive. now rewrite Hmachine in Hactive. }
  assert (Hpriv : sv39_permission_priv eff (pmp_sail_priv eff))
    by (destruct eff; [constructor | constructor | contradiction]).
  destruct (Hpaging Hnotmachine) as (Hsatp_reg & Hmisa & Hsxl & _).
  set (access := sail_amo_access sop aq rl).
  destruct (sail_sv39_mode_from_registers (vb_ram_base board) (vb_ram_size board) s ram cs eff
    (pmp_sail_priv eff) Hpriv Hactive Hsatp_reg Hmisa Hsxl) as (tmode & Hmode & _).
  destruct (sail_sv39_svukte_unqualified (vb_ram_base board) (vb_ram_size board) s ram eff
    (pmp_sail_priv eff) access Hpriv Hukte) as (tukte & Hukte_run & _).
  destruct (sv39_translate_atomic_noncanonical_agrees (board_to_platform_cfg board 0) cs
    (hart_tlb h) priv AccAMO (vb_ram_base board) (vb_ram_size board) va access
    (pmp_sail_priv eff) s ram tmode tukte Hcanonical Hactive Hpriv (Sv39AtomicPermAMO sop aq rl)
    Hmode Hukte_run) as (_ & observed & Hrun & _ & _ & _ & Hbuild).
  assert (Hextend : @Sail.zero_extend' 64 64 va = va).
  { change (bv_zero_extend 64 va = va). apply bv_zero_extend_idemp. }
  assert (Hctx : observed = ctx).
  { destruct aq, rl;
      change (ST.returnM (scalar_address_exception_context (ST.E_SAMO_Page_Fault tt)
        (@Sail.zero_extend' 64 64 va)) = ST.returnM observed) in Hbuild;
      rewrite Hextend in Hbuild; now inversion Hbuild. }
  subst observed.
  pose proof (pte_read_run_embeds_into_scalar_board board rom _ _ _ _ _ _ Hrun) as Htranslate.
  destruct (scalar_mstatus_mode_legal_effective_privilege _ Hstatus) as [Hmpv Hmpp].
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  destruct (sail_board_amo_setup_from_profile board h s mem sop aq rl rs1 aw
    (R_hart_xregs _ _ Hrel) (R_mc_mstatus _ _ (R_hart_machine_csrs _ _ Hrel))
    (R_hart_privilege _ _ Hrel) Hmpv Hmpp HS Hpmm Hpaging)
    as (tinfo & taddr & tpriv & Hinfo & Haddr & Hpriv_read).
  assert (Htrap : exists ttrap, sail_run handle (Sail.trap ctx) (s, mem) result (s, mem) ttrap).
  { unfold Sail.trap, result, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  destruct (sail_aligned_atomic_virtual_geometry va aw Halign) as [Haligned _].
  eexists.
  exact (sail_execute_amo_from_translation_fault handle ltac:(intros T e [regs ram']; reflexivity)
    op aw aq rl rs1 rs2 rd (ST.Virtaddr va) ai (pmp_sail_priv priv) ctx result
    (s, mem) (s, mem) (s, mem) (s, mem) (s, mem)
    tinfo taddr tpriv _ ttrap Haligned Hinfo Haddr Hpriv_read Htranslate Htrap).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Section Replay.
Context {H : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_amo_noncanonical_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  (exists aw op aq rl rd rs1 rs2 fetched trace,
    let raw := scalar_amo_word aw op aq rl rs1 rs2 rd in
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    forall sys h,
      related sys h s -> mem = board_memory sys ->
      let cs := hart_csr h in
      let eff := effective_priv cs (hart_priv h) AccAMO in
      let va := read_xreg h rs1 in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va (atomic_width_to_access aw) = true /\
      translation_active cs eff = true /\
      sv39_va_canonical va = false).

Theorem scalar_exact_board_amo_noncanonical_round i sys h s :
  related sys h s ->
  scalar_exact_board_amo_noncanonical_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated
    (_ & _ & Hactive & Hdispatch & aw & op & aq & rl & rd & rs1 & rs2 & fetched & tf & Hactual & Hpolicy).
  destruct (Hpolicy sys h Hrelated eq_refl) as (Hmachine & Halign & Htranslated & Hcanonical).
  destruct Hrelated as (Hreach & Hcoherent & Hboundary).
  assert (Hwait : hart_wait h = false)
    by exact (proj2 (proj2 (R_hart_wait h s (scalar_exact_boundary_hart _ _ _ _ Hboundary))) Hactive).
  pose proof (ScalarAccessBoardExactPmaFetchFaultSchedule.scalar_exact_board_source_no_irq
    sys h s Hboundary Hdispatch) as Hnone.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Hpc & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  set (raw := scalar_amo_word aw op aq rl rs1 rs2 rd) in *.
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched tf
    Hboundary Hpaging Hsatp Hlegal Hcoherent Hpc Hactual)
    as (txns & tlb & ic & Hmatch & Htrace & Hicache).
  destruct Hmatch as (Hsource_fetch & Hbus & _ & Hfetch & _ & Hcache & Hframe).
  unfold raw in Hsource_fetch. rewrite scalar_amo_decode in Hsource_fetch.
  set (h_read := set_icache (set_tlb h tlb) ic).
  set (sail_insn := ST.AMO (sail_amoop_of_vm op, aq, rl, ST.Regidx rs2, ST.Regidx rs1,
    width_bytes_Z (atomic_width_to_access aw), ST.Regidx rd)).
  set (va := read_xreg h rs1).
  set (code := exception_code ExcStorePageFault).
  set (htrap := apply_trap h_read false code va).
  set (sys_final := scalar_source_board_tick (scalar_source_board htrap sys (sys_ram sys))).
  assert (Hdecode_sail : sail_run (with_registers reject_effects) (Sail.ext_decode raw)
    fetched sail_insn fetched []).
  { unfold sail_insn, raw. rewrite sail_decode_amo_symbolic. destruct aw; constructor. }
  pose proof (Hpmm (effective_priv (hart_csr h) (hart_priv h) AccAMO) Hmachine) as Hmask.
  destruct (scalar_exact_board_address_trap_from_fetch 0x80000000 sys h s (input_step_no i)
    raw txns tlb ic (I_AMO aw op aq rl rd rs1 rs2) sail_insn va ExcStorePageFault (ST.E_SAMO_Page_Fault tt)
    Hboundary Hwait Hnone
    ltac:(split; [exact Hsource_fetch|]; split; [exact Hbus|];
      exists fetched, tf, []; exact (conj Hfetch (conj Hdecode_sail (conj Hcache Hframe))))
    Htrace ScalarPageStore
    ltac:(intros body Hbody Hcontrols HS;
      assert (Hexact_controls : scalar_exact_board_sv39_controls 0x80000000 body);
      [eapply scalar_exact_board_sv39_controls_frame;
        [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)];
        intros r Hr; apply Hcontrols; unfold scalar_exact_board_sv39_control_registers in Hr;
        unfold scalar_board_control_registers; cbn [In] in Hr |- *; tauto|];
      destruct Hexact_controls as [_ _ Hukte _ _];
      exact (sail_board_amo_noncanonical_body_from_profile board h_read body (sys_rom sys) (sys_ram sys)
        aw op aq rl rs1 rs2 rd Hbody Hpaging Hsatp Hstatus HS
        (scalar_board_controls_frame_pmm s body _ Hcontrols Hmask)
        (fun _ => Hukte) Halign Htranslated Hcanonical))
    ltac:(intros Hfetch_source;
      exact (scalar_source_atomic_noncanonical_fault cfg (derive_irqs board sys 0)
        (clint_mtime (sys_clint sys)) h (I_AMO aw op aq rl rd rs1 rs2) aw rs1 AccAMO false txns 4 raw tlb ic
        Hwait Hnone Hfetch_source (scalar_exact_boundary_sbuf_empty _ _ _ _ Hboundary)
        ltac:(cbn [scalar_atomic_source_access]; repeat split) Halign Htranslated Hcanonical))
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
