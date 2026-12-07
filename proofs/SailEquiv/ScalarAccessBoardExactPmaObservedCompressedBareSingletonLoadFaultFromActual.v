(** * Finalize a Bare compressed LOAD fault directly from Sail *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge
  SailMacro BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  PCBridge ClockBridge IrqEquivUpdateFull ScalarAccessBoardControls ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessSourceRamTrace ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaObservedCompressedPagedLoadFaultFromData
  ScalarAccessBoardExactPmaCompressedBareSingletonLoadFaultFromActual
  ScalarAccessBoardExactPmaCompressedBareAlignedLoadFaultFromActual
  ScalarAccessBoardExactPmaLoadVirtualErrorAddressPhase ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPaging ScalarPagingProfilePreservation HartStateEquiv PmpEquiv ScalarAccessOrdinaryTrapHandler
  ScalarAccessRvcOrdinaryLoadDecode.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_bare_compressed_load_observed_fault_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  translation_active cs eff = false ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  (pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists exc target data_tlb data_txns,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic1) false (exception_code exc) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code exc) target /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.

Proof.
  intros rom ram mem s_irq sampled entry h_read encoding w rs rd imm
    va cs priv eff irqs mtime Hinvariant Hform Hmatch Hbare Hmachine Hroute Hmacro Hobserve.
  refine (scalar_exact_board_compressed_load_observed_fault_from_data initial_ram disk sectors
    sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hinvariant Hform Hmatch Hmachine _ Hmacro Hobserve).
  intros outer executed t_exec Hentry Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hread.
  destruct (scalar_exact_board_load_error_address_phase 0x80000000 h_read entry mem w
    rs imm outer executed t_exec Hentry Hpaging Hsatp Hstatus Hpmm Hread)
    as (inner & t_vmem & t_info & t_addr & Hfragment & Hoffset & _).
  pose proof (scalar_paging_registers_from_hart h_read entry eff Hentry Hpaging Hsatp) as Hprofile.
  destruct Hcontrols as [Htable Hhtif _ _ _].
  assert (Hsource_fault : exists fault reads,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb1 va w reads
      (LoadFault ExcLoadAccessFault fault tlb1) /\
    bus_txns_step bus reads ram ram /\
    Forall scalar_ram_load_store_success reads /\
    executed = (entry, mem) /\
    inner = ST.Trap (ST.register_lookup sail_priv_reg entry,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault, sail_pc entry)).
  { destruct (is_aligned va w) eqn:Halign.
    - destruct (scalar_exact_board_bare_aligned_load_fault_from_actual
        cs priv tlb1 entry rom ram va w inner executed t_vmem Halign Hprofile Hbare Htable
        Hhtif (R_hart_pmp _ _ Hentry) Hlegal Hroute Hfragment)
        as (Hsource & Hfinal & Hinner & _).
      exists va, []. split; [exact Hsource|]. split; [constructor|]. split; [constructor|].
      exact (conj Hfinal Hinner).
    - destruct (scalar_exact_board_bare_misaligned_singleton_load_fault_from_actual
        cs priv tlb1 entry rom ram va w inner executed t_vmem Halign Hprofile Hbare Htable
        Hhtif (R_hart_pmp _ _ Hentry) Hlegal Hroute Hfragment)
        as (fault & reads & Hsource & Hbus & Hsafe & Hfinal & Hinner & _).
      exists fault, reads. exact (conj Hsource (conj Hbus (conj Hsafe (conj Hfinal Hinner)))). }
  destruct Hsource_fault as (fault & reads & Hsource & Hbus & Hsafe & Hfinal & Hinner).
  rewrite Hinner in Hoffset.
  exists ExcLoadAccessFault, fault, tlb1, reads, entry, (ST.E_Load_Access_Fault tt).
  refine (conj _ (conj Hoffset (conj Hsource (conj Hbus (conj Hsafe
    (conj Hfinal (conj Hentry (conj Hcache _)))))))).
  - constructor.
  - intros. reflexivity.
Qed.

Theorem scalar_exact_board_bare_misaligned_compressed_load_observed_fault_reflects `{FloatOps}
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace cause trap_address :
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory rom ram in
  let s_irq := sail_mip_before_callback s in
  let sampled := sample_retirement_state s_irq in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  rvc_ordinary_load_bits half ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
    (ST.F_RVC half) tlb1 fetched t_fetch ->
  translation_active cs eff = false ->
  is_aligned va w = false ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  (pma_check_range cfg va (width_bytes_Z w) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) va (width_bytes w) = true) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists exc target data_tlb data_txns,
    let htrap := apply_trap (set_icache (set_tlb h data_tlb) ic1) false (exception_code exc) target in
    let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
    HTrap false cause trap_address = HTrap false (exception_code exc) target /\
    fetch_instr_direct cfg h fetch_txns
      (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
    load_scalar_using translate_addr_direct cfg cs priv (hart_sbuf h) tlb1
      va w data_txns (LoadFault exc target data_tlb) /\
    bus_txns_step bus data_txns ram ram /\
    hart_tlb htrap = data_tlb /\ hart_icache htrap = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false cause trap_address) (fetch_txns ++ data_txns)) htrap ram /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final htrap final /\
    scalar_board_controls_preserved s final.

Proof.
  intros rom ram mem s_irq sampled entry h_read encoding w rs rd imm
    va cs priv eff irqs mtime Hinvariant Hform Hmatch Hbare _ Hmachine Hroute Hmacro Hobserve.
  exact (scalar_exact_board_bare_compressed_load_observed_fault_reflects initial_ram disk sectors
    sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hinvariant Hform Hmatch Hbare Hmachine Hroute Hmacro Hobserve).
Qed.
