(** * A low translation fault short-circuits a split LOAD *)
From Stdlib Require Import List ZArith Lia Bool.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PCBridge ClockBridge
  SailPhysicalBus SailScalarPhysicalBus HartStateEquiv PmpEquiv Sv39EquivPmpScan
  Sv39EquivWalkRun ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation
  SatpModePreservation MemComposition ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessOrdinaryTrapHandler ScalarAccessVirtualReadSplitFault ScalarAccessMisalignedRam
  ScalarAccessSourceRamTrace ScalarAccessBoardSourceTranslationFault
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaLoadTranslationContext.

Import ListNotations.
Open Scope Z_scope.

(** Only the low walk is served. Both models fault at the initial virtual
    address and retain their pre-data translation caches. *)
Theorem scalar_exact_board_two_fragment_load_low_translation_fault
    h s rom ram va w first ai exc walk paging_trace :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let width := width_bytes_Z w in
  let second := width - first in
  R_hart h s ->
  R_scalar_direct_translation_cache tlb s ->
  scalar_exact_board_sv39_controls 0x80000000 s ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 < first < width ->
  @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second) ->
  translation_active cs eff = true ->
  ST.AccessInfo_eff_privilege ai = pmp_sail_priv eff ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) true (s, mem) paging_trace ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists exception pre low_walk low_trap,
    let ctx := scalar_address_exception_context exception va in
    let outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s) in
    scalar_address_exception exc exception /\
    scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) walk (LoadFault exc va tlb) /\
    load_scalar_using translate_addr_direct cfg cs priv [] tlb va w walk (LoadFault exc va tlb) /\
    Forall scalar_ram_load_store_success walk /\
    Sv39EquivWalkRun.ptw_read_txns (vb_ram_base board) (vb_ram_size board) low_walk = walk /\
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Err outcome) (s, mem) (pre ++ paging_trace ++ (low_walk ++ low_trap)).
Proof.
  intros board cfg handle mem bus cs priv tlb eff width second Hrel Hcache Hcontrols Hpaging
    Hsatp Hlegal Hfirst Hsplit Hactive Hpriv Hpaged Hsource Hbus.
  destruct (scalar_exact_board_load_translation_fault_context h s rom ram va walk exc
    Hrel Hcache Hcontrols Hpaging Hsatp Hlegal Hsource Hbus)
    as (exception & low_walk & Hkind & Htranslate & Hwalk).
  set (ctx := scalar_address_exception_context exception va).
  set (outcome := ST.Trap (ST.register_lookup sail_priv_reg s, ctx, sail_pc s)).
  change (sail_run handle
    (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (Values.Err (ctx, tt)) (s, mem) low_walk) in Htranslate.
  rewrite <- Hpriv in Htranslate.
  assert (Htrap : exists tr, sail_run handle (Sail.trap ctx) (s, mem) outcome (s, mem) tr).
  { unfold Sail.trap, outcome, sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as [low_trap Htrap].
  assert (Hlow : sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr va) first (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Err outcome) (s, mem) (low_walk ++ low_trap)).
  { unfold Sail.translate_and_read_value.
    eapply sail_run_bind; [exact Htranslate|].
    cbn beta iota zeta. rewrite <- (app_nil_r low_trap).
    eapply sail_run_bind with (tr1 := low_trap) (tr2 := []);
      [exact Htrap|constructor]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg s).
  assert (Hpre : exists pre, sail_run handle (ST.Defs.read_reg reg) (s, mem) current (s, mem) pre).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as [pre Hpre].
  destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hplan).
  fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
  assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
  rewrite Hsecond in Hplan. change (true && true)%bool with true in Hplan.
  assert (Hmisaligned : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate Hplan. }
  assert (Hranges : scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) walk (LoadFault exc va tlb)).
  { rewrite Hactive, Hplan. now apply ScalarReadRangesTranslationFault. }
  exists exception, pre, low_walk, low_trap. split; [exact Hkind|].
  split; [exact Hranges|]. split.
  - apply (proj2 (load_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
      tlb va w walk (LoadFault exc va tlb) eq_refl Hmisaligned)). exact Hranges.
  - split.
    + exact (scalar_sail_board_fault_translation_trace_success 0x80000000 0 cs tlb priv
        AccLoad va walk exc ram ltac:(lia) Hsource Hbus).
    + split; [exact Hwalk|].
      exact (sail_vmem_read_addr_two_fragments_low_fault handle
        ltac:(intros T e [regs memory]; reflexivity) (ST.Virtaddr va) w ai first
        (s, mem) (s, mem) current outcome pre paging_trace (low_walk ++ low_trap)
        Hfirst Hpre ltac:(apply MemComposition.memory_trigger_before_disabled)
        eq_refl Hsplit Hpaged Hlow).
Qed.
