(** * Recover a trapped encoded LOAD at a reachable source fetch boundary *)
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
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaKnownSourceFetchMatch ScalarAccessBoardExactPmaRetiredNoInterrupt
  ScalarAccessBoardExactPmaEncodedLoadTrapInversion.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_reachable_load_virtual_error_from_source_fetch_with_active `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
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
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
  scalar_pmm_disabled s PrivM ->
  fetch_instr_direct cfg h fetch_txns (FetchOk 4 raw (decode32 raw) tlb1 ic1) ->
  bus_txns_step bus fetch_txns ram ram ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace
    (HTrap false cause trap_address) ->
  exists fetched t_fetch fault_priv context fault_pc executed t_virtual irq info t_update t_active,
    let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 4) in
    scalar_exact_board_fetch_match h sampled rom ram fetch_txns
      (FetchOk 4 raw (decode32 raw) tlb1 ic1) (ST.F_Base raw) tlb1 fetched t_fetch /\
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address /\
    sail_run handle (Sail.update_mip tt) (s, mem) tt (irq, mem) t_update /\
    ST.register_lookup SailPostlude.sail_hart_state_reg irq = ST.HART_ACTIVE tt /\
    sail_run handle (Sail.run_hart_active step_no)
      (sample_retirement_state irq, mem)
      (ST.Step_Execute (ST.Trap (fault_priv, context, fault_pc), info))
      executed t_active.
Proof.
  intros board irqs mtime rom ram handle mem cs priv eff raw cfg bus sampled
    (Hreach & Hcoherent & Hboundary) Hwait Hwidth Hmachine Hsource_fetch Hfetch_bus Hrun Htrap.
  destruct (scalar_exact_board_reachable_data_profile initial_ram disk sectors sys h s
    Hreach Hboundary) as (Hpaging & Hsatp & Hstatus & Hlegal & Haligned & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_sampled_base_fetch_match_known_schedule sys h s
    fetch_txns raw tlb1 ic1 ram Hboundary Hpaging Hsatp Hlegal Hcoherent Haligned Hsource_fetch Hfetch_bus)
    as (_ & fetched & t_fetch & _ & Hmatch).
  destruct (scalar_exact_board_encoded_load_trap_has_virtual_error_and_active sys h s step_no w signed imm rs rd
    tlb1 ic1 fetch_txns fetched t_fetch waiting final final_mem trace cause trap_address
    Hboundary Hwait Hwidth Hmatch Hpaging Hsatp Hstatus
    (Hpmm eff (fun _ => Hmachine)) Hrun Htrap)
    as (fault_priv & context & fault_pc & executed & t_virtual & irq & info & t_update & t_active &
      Hvirtual & Hlabel & Hupdate & Hirq_active & Hactive).
  exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual, irq, info, t_update, t_active.
  exact (conj Hmatch (conj Hvirtual (conj Hlabel (conj Hupdate (conj Hirq_active Hactive))))).
Qed.

Theorem scalar_exact_board_reachable_load_virtual_error_from_source_fetch `{FloatOps}
    initial_ram disk sectors sys h s step_no w (signed : bool) (imm : bv 12) rs rd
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
  let eff := effective_priv cs priv AccLoad in
  let raw := encode_load w signed imm rs rd in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  hart_wait h = false ->
  (w = W8 -> signed = true) ->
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
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (entry, mem) (Values.Err (ST.Trap (fault_priv, context, fault_pc))) executed t_virtual /\
    sail_exception_outcome context = HTrap false cause trap_address.
Proof.
  intros board irqs mtime rom ram handle mem cs priv eff raw cfg bus sampled
    Hinvariant Hwait Hwidth Hmachine Hsource_fetch Hfetch_bus Hrun Htrap.
  destruct (scalar_exact_board_reachable_load_virtual_error_from_source_fetch_with_active
    initial_ram disk sectors sys h s step_no w signed imm rs rd tlb1 ic1 fetch_txns waiting final
    final_mem trace cause trap_address Hinvariant Hwait Hwidth Hmachine Hsource_fetch Hfetch_bus Hrun Htrap)
    as (fetched & t_fetch & fault_priv & context & fault_pc & executed & t_virtual & _ & _ & _ & _ &
      Hfetch & Hvirtual & Hlabel & _).
  exists fetched, t_fetch, fault_priv, context, fault_pc, executed, t_virtual.
  exact (conj Hfetch (conj Hvirtual Hlabel)).
Qed.
