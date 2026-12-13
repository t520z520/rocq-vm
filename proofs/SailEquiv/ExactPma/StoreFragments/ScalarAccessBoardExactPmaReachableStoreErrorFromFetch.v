(** * Recover a trapped encoded STORE at a reachable source fetch boundary *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus SailRunDeterminism HartStateEquiv PCBridge ClockBridge
  SeqMacroOutcome IrqEquivUpdateFull MemComposition BoundaryOutcomeAgreement
  ScalarAccessPointerMask ScalarAccessBoardControls ScalarPagingProfilePreservation SatpModePreservation
  ScalarMstatusModePreservation Sv39EquivPmpScan ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal
  ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaEncodedStoreTrapInversion.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_store_virtual_error_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (imm : bv 12) rs1 rs2
    tlb1 ic1 fetch_txns waiting final final_mem trace cause trap_address :
  let board := sail_rva20s64_board_config 0x80000000 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let raw := encode_store w imm rs1 rs2 in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) ->
  bus_txns_step bus fetch_txns ram ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch /\
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address.
Proof.
  intros board irqs mtime rom ram handle mem cs priv eff raw cfg bus sampled
    (Hreach & Hcoherent & Hboundary) Hwait Hmachine Hsource_fetch Hfetch_bus Hrun Htrap.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb1 ic1 ram Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hsource_fetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_encoded_store_trap_has_virtual_error sys h s step_no w imm rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hmatch Hpaging Hsatp Hstatus
    (Hpmm eff (fun _ => Hmachine)) Hrun Htrap)
    as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hlabel).
  exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual.
  exact (conj Hmatch (conj Hvirtual Hlabel)).
Qed.
