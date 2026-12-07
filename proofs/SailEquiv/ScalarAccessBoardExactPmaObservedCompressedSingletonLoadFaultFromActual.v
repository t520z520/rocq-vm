(** * Finalize a paged singleton compressed LOAD fault directly from Sail *)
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
  ScalarAccessSourceBoardMacro ScalarAccessPointerMask
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaObservedCompressedPagedLoadFaultFromData
  ScalarAccessBoardExactPmaCompressedSingletonLoadFaultFromActual ScalarAccessRvcOrdinaryLoadDecode.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Theorem scalar_exact_board_singleton_compressed_load_observed_fault_reflects `{FloatOps}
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
  translation_active cs eff = true ->
  scalar_compressed_load_split_start h va w = None ->
  (forall pa walk tlb',
    translate_addr_direct cfg cs tlb1 priv AccLoad va walk (TransOk pa tlb') ->
    bus_txns_step bus walk ram ram ->
    pma_check_range cfg pa (width_bytes_Z w) AccLoad false false = None \/
    sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa (width_bytes w) = true) ->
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
    va cs priv eff irqs mtime Hinvariant Hform Hmatch Hpaged Hgeometry Hroute Hmacro Hobserve.
  refine (scalar_exact_board_compressed_paged_load_observed_fault_from_data initial_ram disk sectors
    sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hinvariant Hform Hmatch Hpaged _ Hmacro Hobserve).
  intros outer executed t_exec Hentry Hcache Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hread.
  destruct (scalar_exact_board_compressed_singleton_load_fault_from_actual h_read entry rom ram rs imm
    w outer executed t_exec Hgeometry Hpaged Hentry Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hroute Hread)
    as (exc & target & data_tlb & data_txns & body & exception & walk & t_fragment &
      Hkind & Hoff & Hsource & Hbus & Hsafe & Hfinal & Hrel & Htranslated_cache & Hframe & _).
  exists exc, target, data_tlb, data_txns, body, exception.
  exact (conj Hkind (conj Hoff (conj Hsource (conj Hbus (conj Hsafe
    (conj Hfinal (conj Hrel (conj Htranslated_cache Hframe)))))))).
Qed.
