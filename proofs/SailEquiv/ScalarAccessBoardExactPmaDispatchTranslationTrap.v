(** * Reset-reachable raw dispatch of exact-PMA data translation faults *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPhysicalBus
  SailScalarPhysicalBus SeqMacroOutcome BoundaryOutcomeAgreement ClockBridge IrqEquivUpdateFull
  ICacheBoundary ScalarAccessBoardInitialBare ScalarAccessBoardClockSchedule
  ScalarAccessBoardAlignedLoadTranslationTrapFull ScalarAccessBoardAlignedStoreTranslationTrap
  ScalarAccessLoadRawDecode ScalarAccessStoreRawDecode
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessBoardExactPmaFetchCoherence ScalarAccessBoardExactPmaDataTranslationTrap
  ScalarAccessBoardExactPmaDispatchStoreProtection.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_translation_fault_effective_nonmachine cfg cs tlb priv access va walk exc :
  translate_addr_direct cfg cs tlb priv access va walk (TransFault exc) ->
  effective_priv cs priv access <> PrivM.
Proof.
  intros Htranslate Hmachine.
  assert (Hactive : translation_active cs (effective_priv cs priv access) = true).
  { inversion Htranslate; eassumption. }
  rewrite Hmachine in Hactive. discriminate.
Qed.

Local Lemma scalar_exact_board_translation_trap_cache sys h fetch_bus raw tlb ic code va :
  let board := sail_rva20s64_board_config 0x80000000 in
  let ram := sys_ram sys in
  let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  icache_byte_matches_ram ram (hart_icache h) ->
  fetch_instr_direct (board_to_platform_cfg board 0) h fetch_bus
    (FetchOk 4 raw (decode32 raw) tlb ic) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) fetch_bus ram ram ->
  icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros board ram htrap sys_final Hcoherent Hsource Hbus.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache
    0x80000000 h ram fetch_bus 4 raw (decode32 raw) tlb ic ram
    ltac:(lia) Hcoherent Hsource Hbus)) as Hcache.
  change (icache_byte_matches_ram ram (hart_icache htrap)).
  unfold htrap, apply_trap, take_trap. cbn beta zeta.
  destruct (_ && _); exact Hcache.
Qed.

Theorem scalar_exact_board_dispatch_reachable_aligned_load_translation_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w signed rd rs delta tlb ic fetch_bus walk exc fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) delta in
  let code := exception_code exc in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va code h_read htrap sys_final
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hfetch_ok Hfetch Halign Htranslate Hwalk.
  pose proof (scalar_exact_board_translation_trap_cache sys h fetch_bus raw tlb ic code va
    Hcoherent (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hfinal_cache.
  destruct (scalar_load_raw_decode raw w signed rd rs delta Hop Hdecode)
    as (imm & Hraw & Hdelta & Hwidth).
  subst raw delta.
  assert (Hcause : exists page : bool, exc = if page then ExcLoadPageFault else ExcLoadAccessFault).
  { destruct (scalar_direct_translation_fault_kind cfg cs tlb priv AccLoad va walk exc Htranslate)
      as [Hpage|Haccess].
    - exists true. exact Hpage.
    - exists false. exact Haccess. }
  destruct Hcause as [page ->].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  pose proof (Hpmm eff ltac:(intro Hmachine;
    exact (False_rect _ (scalar_translation_fault_effective_nonmachine
      cfg cs tlb priv AccLoad va walk _ Htranslate Hmachine)))) as Hmask.
  destruct (scalar_exact_board_aligned_load_translation_trap_from_fetch sys h s step_no
    w signed imm rs rd tlb ic fetch_bus walk page fetched t_fetch
    Hwidth Hboundary Hwait Hnone Hfetch_ok Hfetch
    Hpaging Hsatp Hstatus Hlegal Hmask Halign Htranslate Hwalk Hepc Hsd (fun _ => Hnonguest) (Hvec code))
    as (final & trace & Hsource & Hrun & Houtcome & Hround & Hfinal).
  exists final, trace.
  exact (conj Hsource (conj Hrun (conj Houtcome (conj Hround (conj Hfinal Hfinal_cache))))).
Qed.

Theorem scalar_exact_board_dispatch_reachable_aligned_store_translation_fault `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w rs1 rs2 delta tlb ic fetch_bus walk exc fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) delta in
  let code := exception_code exc in
  let h_read := set_icache (set_tlb h tlb) ic in
  let htrap := apply_trap h_read false code va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  is_aligned va w = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) ->
  bus_txns_step bus walk ram ram ->
  exists final trace,
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va code h_read htrap sys_final
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hfetch_ok Hfetch Halign Htranslate Hwalk.
  pose proof (scalar_exact_board_translation_trap_cache sys h fetch_bus raw tlb ic code va
    Hcoherent (proj1 Hfetch) (proj1 (proj2 Hfetch))) as Hfinal_cache.
  destruct (scalar_store_raw_decode raw w rs1 rs2 delta Hop Hdecode)
    as (imm & Hraw & Hdelta).
  subst raw delta.
  assert (Hcause : exists page : bool, exc = if page then ExcStorePageFault else ExcStoreAccessFault).
  { destruct (scalar_store_direct_translation_fault_kind cfg cs tlb priv AccStore va walk exc Htranslate)
      as [Hpage|Haccess].
    - exists true. exact Hpage.
    - exists false. exact Haccess. }
  destruct Hcause as [page ->].
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & Hepc & Hsd & Hnonguest & Hvec & Hpmm).
  pose proof (Hpmm eff ltac:(intro Hmachine;
    exact (False_rect _ (scalar_translation_fault_effective_nonmachine
      cfg cs tlb priv AccStore va walk _ Htranslate Hmachine)))) as Hmask.
  destruct (scalar_exact_board_aligned_store_translation_trap_from_fetch sys h s step_no
    w imm rs1 rs2 tlb ic fetch_bus walk page fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hfetch
    Hpaging Hsatp Hstatus Hlegal Hmask Halign Htranslate Hwalk Hepc Hsd (fun _ => Hnonguest) (Hvec code))
    as (final & trace & Hsource & Hrun & Houtcome & Hround & Hfinal).
  exists final, trace.
  exact (conj Hsource (conj Hrun (conj Houtcome (conj Hround (conj Hfinal Hfinal_cache))))).
Qed.

(** Recover the matching raw source fetch, then classify the data route
    at the direct TLB selected by that fetch. *)
Theorem scalar_exact_board_load_translation_fault_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w signed rd rs delta fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs) delta in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x03 ->
  decode32 raw = Some (I_Load w signed rd rs delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  is_aligned va w = true ->
  (forall fetch_bus tlb ic,
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bus_txns_step bus fetch_bus ram ram ->
    exists walk exc,
      translate_addr_direct cfg cs tlb priv AccLoad va walk (TransFault exc) /\
      bus_txns_step bus walk ram ram) ->
  exists fetch_bus walk exc tlb ic final trace,
    let code := exception_code exc in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv va
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Halign Hroute.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (fetch_bus & tlb & ic & Hmatch & Htrace & _).
  destruct (Hroute fetch_bus tlb ic (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (walk & exc & Htranslate & Hwalk).
  destruct (scalar_exact_board_dispatch_reachable_aligned_load_translation_fault
    initial_ram disk sectors sys h s step_no raw w signed rd rs delta tlb ic fetch_bus walk exc fetched t_fetch
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Htrace Hmatch Halign Htranslate Hwalk)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists fetch_bus, walk, exc, tlb, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hicache))))).
Qed.

(** Recover the matching raw source fetch, then classify the data route
    at the direct TLB selected by that fetch. *)
Theorem scalar_exact_board_store_translation_fault_actual_sampled_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no raw w rs1 rs2 delta fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs1) delta in
  clos_refl_trans SysState (fun before after => exists event, sys_step board before event after)
    (scalar_board_reset_sys 0x80000000 initial_ram disk sectors) sys ->
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  bv_extract 0 7 raw = Z_to_bv 7 0x23 ->
  decode32 raw = Some (I_Store w rs1 rs2 delta) ->
  icache_byte_matches_ram ram (hart_icache h) ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state (sail_mip_before_callback s), mem)
    (ST.F_Base raw) (fetched, mem) t_fetch ->
  is_aligned va w = true ->
  (forall fetch_bus tlb ic,
    fetch_instr_direct cfg h fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) ->
    bus_txns_step bus fetch_bus ram ram ->
    exists walk exc,
      translate_addr_direct cfg cs tlb priv AccStore va walk (TransFault exc) /\
      bus_txns_step bus walk ram ram) ->
  exists fetch_bus walk exc tlb ic final trace,
    let code := exception_code exc in
    let htrap := apply_trap (set_icache (set_tlb h tlb) ic) false code va in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code va) (fetch_bus ++ walk)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final /\
    icache_byte_matches_ram (sys_ram sys_final) (hart_icache htrap).
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv va
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Hactual Halign Hroute.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & _ & Hlegal & Haligned & _).
  destruct (scalar_exact_board_actual_base_fetch_match sys h s raw fetched t_fetch
    Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hactual)
    as (fetch_bus & tlb & ic & Hmatch & Htrace & _).
  destruct (Hroute fetch_bus tlb ic (proj1 Hmatch) (proj1 (proj2 Hmatch)))
    as (walk & exc & Htranslate & Hwalk).
  destruct (scalar_exact_board_dispatch_reachable_aligned_store_translation_fault
    initial_ram disk sectors sys h s step_no raw w rs1 rs2 delta tlb ic fetch_bus walk exc fetched t_fetch
    Hreach Hboundary Hwait Hnone Hop Hdecode Hcoherent Htrace Hmatch Halign Htranslate Hwalk)
    as (final & trace & Hmain & Hrun & Houtcome & Hclocked & Hexact & Hicache).
  exists fetch_bus, walk, exc, tlb, ic, final, trace.
  exact (conj Hmain (conj Hrun (conj Houtcome (conj Hclocked (conj Hexact Hicache))))).
Qed.
