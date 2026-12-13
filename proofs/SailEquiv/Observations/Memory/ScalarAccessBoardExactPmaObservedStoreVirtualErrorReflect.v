(** * Recover the actual STORE body error from an observed macro trap *)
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
  ScalarAccessExecuteStore ScalarAccessBoardExactPmaRamStore ScalarAccessBoardExactPmaReachableStoreReflect.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_store_virtual_error_from_observed_trap `{FloatOps}
    sys h s step_no w (imm : bv 12) rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address :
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
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  scalar_exact_board_ram_store_route sys h w imm rs1 rs2 ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fault_priv context fault_pc executed t_virtual,
    sail_run handle
      (Sail.vmem_write (ST.Regidx rs1) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (scalar_store_payload w (read_xreg h rs2)) (ST.Store ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address.
Proof.
  intros board irqs mtime rom ram handle mem cs priv eff raw entry
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm Hroute Hrun Htrap.
  pose proof Hfetch as (Hsource_fetch & Hfetch_bus & _).
  destruct (scalar_exact_board_ram_store_reflects sys h s step_no w imm rs1 rs2
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace
    Hboundary Hwait Hnone Hfetch Hpaging Hsatp Hstatus Hlegal Hpmm
    (Hroute fetch_txns tlb1 ic1 Hsource_fetch Hfetch_bus) Hrun)
    as ([Hretired | Herror] & _).
  - destruct Hretired as (data_txns & retired & final_ram & _ & _ & _ & _ & _ & _ & Hretired & _).
    pose proof (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hretired Htrap)
      as Himpossible.
    discriminate Himpossible.
  - destruct Herror as (fault_priv & context & fault_pc & executed & t_virtual & Hvirtual & Hobserve).
    exists fault_priv, context, fault_pc, executed, t_virtual.
    split; [exact Hvirtual|].
    exact (sail_macro_hart_outcome_unique _ _ _ _ _ _ _ _ _ _ _ _ Hrun Hobserve Htrap).
Qed.
