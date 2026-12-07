(** * Recover a served compressed RAM LOAD fetch for every computed geometry from the actual typed retirement *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailMacro SailMacroOutcome BoundaryOutcomeAgreement SeqMacroOutcome
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  ScalarAccessPointerMask ICacheBoundary RamChunks ScalarAccessBoardControls
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchCoherence
  ScalarAccessBoardExactPmaFetchFaultSchedule ScalarAccessBoardExactPmaDispatchStoreProtection
  ScalarAccessBoardExactPmaRetiredFetchWitness ScalarAccessRvcOrdinaryLoadDecode
  ScalarAccessRvcOrdinaryLoadDecodeInverse ScalarAccessBoardExactPmaCompressedLoadRamExecutionReflect
  ScalarAccessBoardExactPmaCompressedLoadRamRetirement PCBridge.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_compressed_ram_load_policy
    sys h (half : word16) tlb ic fetched : Prop :=
  let encoding := rvc_ordinary_load_encoding half in
  let va := bv_add (read_xreg h (rvc_load_base encoding)) (sext64 (rvc_load_offset encoding)) in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb) ic in
  (exists w signed rd rs imm, decode16 half = Some (I_Load w signed rd rs imm)) /\
  scalar_exact_board_compressed_load_ram_route h_read entry (sys_rom sys) (sys_ram sys)
    va (rvc_load_width encoding).

Theorem scalar_exact_board_reachable_observed_compressed_ram_load_retires `{FloatOps}
    initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let typed := fun info : ST.instr_info =>
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) in
  let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
  (eff = PrivM -> scalar_pmm_disabled s PrivM) ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  (forall info, typed info ->
    ST.instr_info_compressed info = true /\
    forall half fetch_txns tlb1 ic1 fetched t_fetch,
      ST.instr_info_instbits info = bv_zero_extend 32 half ->
      scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
        (sys_rom sys) ram fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1)
        (ST.F_RVC half) tlb1 fetched t_fetch ->
      scalar_exact_board_compressed_ram_load_policy sys h half tlb1 ic1 fetched) ->
  exists info half fetch_txns tlb1 ic1 tlb2 data_txns retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    let encoding := rvc_ordinary_load_encoding half in
    let decoded := I_Load (rvc_load_width encoding) true (rvc_load_destination encoding)
      (rvc_load_base encoding) (sext64 (rvc_load_offset encoding)) in
    typed info /\ ST.instr_info_compressed info = true /\
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some decoded) tlb1 ic1) /\
    hart_pc retired = bv_add_Z (hart_pc h) 2 /\
    hart_tlb retired = tlb2 /\ hart_icache retired = ic1 /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0)
      (clint_mtime (sys_clint sys)) bus h ram
      (mkHartMacroObservation HRetired (fetch_txns ++ data_txns)) retired ram /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys_final retired final /\
    waiting = false /\ final_mem = mem /\ scalar_board_controls_preserved s final /\
    (scalar_pmm_disabled s PrivM -> scalar_pmm_disabled final PrivM).
Proof.
  intros ram mem initial typed eff Hinvariant Hpmm_m Hmacro Hretired Hpolicy.
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s step_no waiting final final_mem trace Hinvariant Hmacro Hretired)
    as (_ & info & fetch_txns & tlb1 & ic1 & fetched & t_fetch & Htyped & _ & Hkind).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hroute).
  destruct Hkind as [(raw & Hbase & _ & _) | (half & _ & Hword & Hmatch)];
    [congruence|].
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _).
  destruct (Hroute half fetch_txns tlb1 ic1 fetched t_fetch Hword Hmatch)
    as ((w_source & signed & rd_source & rs_source & imm_source & Hdecode) & Hphysical).
  pose proof (rvc_ordinary_load_bits_from_source_decode half w_source signed rd_source rs_source
    imm_source Hdecode) as Hform.
  pose proof Hinvariant as (Hreach & Hcoherent & Hboundary).
  destruct (scalar_exact_board_reachable_data_profile
    initial_ram disk sectors sys h s Hreach Hboundary)
    as (Hpaging & Hsatp & Hstatus & Hlegal & _ & _ & _ & _ & _ & Hpmm).
  destruct (scalar_exact_board_compressed_load_ram_retirement_reflects
    initial_ram disk sectors sys h s step_no half tlb1 ic1 fetch_txns fetched t_fetch
    waiting final final_mem trace Hinvariant Hform Hmatch Hpaging Hsatp Hstatus
    (Hpmm eff Hpmm_m) Hlegal Hphysical Hmacro Hretired)
    as (bytes & data_txns & tlb2 & translated & t_active & Hsource & _ & Hlabel & Hwaiting &
      Hmemory & _ & Hclocked & Hexact & Hcontrols & Hfinal_pmm).
  set (encoding := rvc_ordinary_load_encoding half).
  set (w := rvc_load_width encoding).
  set (rd := rvc_load_destination encoding).
  set (value := le_bytes_to_sext64 w bytes).
  set (retired := retire_to (write_xreg (set_icache (set_tlb h tlb2) ic1) rd value)
    (bv_add_Z (hart_pc h) 2)).
  assert (Hpc : hart_pc retired = bv_add_Z (hart_pc h) 2).
  { unfold retired, retire_to. reflexivity. }
  assert (Hcache : hart_tlb retired = tlb2 /\ hart_icache retired = ic1).
  { unfold retired, retire_to, write_xreg.
    destruct (bool_decide (bv_unsigned rd = 0)); split; reflexivity. }
  destruct Hcache as [Htlb Hic].
  assert (Hsize : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (proj1 (scalar_exact_board_successful_fetch_preserves_cache 0x80000000 h ram
    fetch_txns 2 (zext32 half) (decode16 half) tlb1 ic1 ram
    Hsize Hcoherent Hsource_fetch Hfetch_bus)) as Hcoherent_fetch.
  exists info, half, fetch_txns, tlb1, ic1, tlb2, data_txns, retired.
  refine (conj Htyped (conj Hcompressed (conj Hword (conj Hsource (conj Hpc
    (conj Htlb (conj Hic (conj Hlabel (conj Hclocked _))))))))).
  split; [|exact (conj Hwaiting (conj Hmemory (conj Hcontrols Hfinal_pmm)))].
  split.
  - eapply rt_trans; [exact Hreach|].
    destruct Hclocked as [[Hschedule _ _] _].
    exact (scalar_exact_board_silent_steps_reachable _ _ Hschedule).
  - split; [|exact Hexact].
    change (icache_byte_matches_ram ram (hart_icache retired)).
    now rewrite Hic.
Qed.
