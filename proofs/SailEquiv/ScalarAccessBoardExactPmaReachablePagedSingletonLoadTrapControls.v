(** * Full controls for actual reachable singleton LOAD traps *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement MemComposition
  ScalarAccessPointerMask ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaDispatchStoreProtection ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaEncodedLoadTrapInversion
  ScalarAccessBoardExactPmaObservedPagedSingletonLoadTrap
  ScalarAccessBoardExactPmaRamOutcomeAdapters ScalarAccessSourceGeometry ScalarAccessBoardExactPmaRamRoundInvariant
  ScalarAccessBoardTraceRegisterFrame ScalarAccessBoardControls ScalarAccessBoardExactPmaTrapControlFromBoundary
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaEncodedLoadTrapControls ScalarAccessBoardExactPmaObservedSingletonLoadTranslationTrap
  ScalarAccessBoardExactPmaPagedLoadFragmentErrorReflect ScalarAccessBoardExactPmaSplitLoadTranslationFaultReflect
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaFetchTotal
  HartStateEquiv PmpEquiv PCBridge ClockBridge FenceEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardTranslationProfile PrivEquiv_MretSretMacro ScalarAccessBoardCachePostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_paged_singleton_load_trap_controls_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
    tlb ic fetch_txns waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let handle := sail_scalar_physical_effects board in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let raw := encode_load w signed imm rs rd in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step bus fetch_txns ram ram ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  scalar_board_controls_preserved s final.
Proof.
  intros board cfg bus handle rom ram mem raw cs priv eff va Hinvariant Hwait Hwidth
    Hfetch Hfetch_bus Hactive Hranges Hroute Hactual Hobserve.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & Hepc & Hsd & Hstatus_bits & Hvec & Hpmm).
  assert (Heffective_pmm : scalar_pmm_disabled s eff).
  { apply Hpmm. intro Hmachine. now rewrite Hmachine in Hactive. }
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb ic ram Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hfetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error sys h s step_no w signed imm rs rd
    tlb ic fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus Heffective_pmm Hactual Hobserve)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hlabel).
  set (entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4)).
  pose proof Hmatch as (_ & _ & _ & _ & Hfetched & Hcache & Hfetch_frame).
  assert (Hentry : R_hart (set_tlb h tlb) entry) by (apply R_hart_put_sail_nextpc; exact Hfetched).
  assert (Hentry_cache : R_scalar_direct_translation_cache tlb entry).
  { apply (scalar_direct_cache_lookup_frame tlb fetched); [|exact Hcache].
    unfold entry, put_sail_nextpc. now rewrite register_lookup_set_other by reflexivity. }
  pose proof (scalar_board_controls_through_translation s fetched entry Hfetch_frame
    ltac:(reflexivity)) as Hentry_frame.
  assert (Hcontrols : scalar_exact_board_sv39_controls 0x80000000 entry).
  { eapply scalar_exact_board_sv39_controls_frame;
      [|exact (scalar_exact_boundary_controls _ _ _ _ Hboundary)].
    intros r Hin. apply Hentry_frame.
    unfold scalar_exact_board_sv39_control_registers in Hin.
    unfold scalar_board_control_registers. cbn [In] in Hin |- *. tauto. }
  pose proof (scalar_board_controls_frame_pmm s entry eff Hentry_frame Heffective_pmm) as Hpmm_entry.
  assert (Hsingle : scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]).
  { now rewrite Hactive. }
  destruct (scalar_exact_board_singleton_load_virtual_fault_fragment (set_tlb h tlb)
    entry rom ram rs imm w (ST.Trap (fault_priv, context, fault_pc)) executed t_virtual
    Hentry Hpaging Hsatp Hstatus Hpmm_entry Hsingle Hvirtual)
    as (error & t_info & t_addr & t_pre & t_page & t_fragment & Hfragment & Hoff & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hgva : Sail.access_is_gva ai = false)
    by (unfold ai, Sail.access_is_gva; destruct eff; reflexivity).
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  assert (Hlen : (1 <= width_bytes w <= 8)%nat) by (destruct w; cbn; lia).
  assert (Hwidth_Z : Z.of_nat (width_bytes w) = width_bytes_Z w) by (destruct w; reflexivity).
  rewrite <- Hwidth_Z in Hfragment.
  destruct (scalar_exact_board_paged_load_fragment_error_reflects_with_body_frame 0x80000000
    (set_tlb h tlb) entry rom ram va (width_bytes w) [] ai error executed t_fragment
    Hsize Hlen Hentry Hentry_cache Hpaging Hsatp Hcontrols Hlegal eq_refl Hgva Hactive
    ltac:(rewrite Hwidth_Z; exact Hroute) Hfragment)
    as (data_txns & walk & exc & target & data_tlb & translated & original & t_translate & _ & _ & _ &
      Hexecuted & Hbody & _ & Herr & Hraw & _ & Hbody_frame & exception & Hkind & Hcontext).
  subst error.
  destruct (scalar_split_load_reported_trap
    (ST.register_lookup sail_priv_reg translated) original (sail_pc translated) va)
    as (reported & Hadjust & Hclass).
  assert (Hsame : ST.Trap (fault_priv, context, fault_pc) =
    ST.Trap (ST.register_lookup sail_priv_reg translated, reported, sail_pc translated)).
  { exact (eq_trans Hoff Hadjust). }
  assert (Hctx : context = reported) by congruence.
  assert (Hsame_label : HTrap false cause trap_address = HTrap false (exception_code exc) target).
  { rewrite Hctx in Hlabel. exact (eq_trans (eq_sym Hlabel) (eq_trans Hclass Hraw)). }
  rewrite Hsame_label in Hobserve.
  rewrite Hsame, Hexecuted in Hvirtual.
  rewrite Hcontext in Hadjust.
  exact (scalar_exact_board_encoded_load_trap_controls_from_body sys h s step_no w signed imm rs rd
    tlb ic fetch_txns fetched t_fetch data_tlb translated exc exception target reported t_virtual
    waiting final final_mem trace Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus Heffective_pmm
    Hkind Hbody Hbody_frame Hepc Hsd (fun _ => Hstatus_bits) (Hvec (exception_code exc))
    (eq_sym Hadjust) Hvirtual Hactual Hobserve).
Qed.
