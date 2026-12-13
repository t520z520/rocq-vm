(** * Recover a compressed CLINT word load from the actual typed retirement *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode Hart FloatOps PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailMacroOutcome
  BoundaryOutcomeAgreement SeqMacroOutcome SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv MachineRegisterEquiv JumpAlignment ScalarAccessBoardControls BoardMmioTrace
  ScalarAccessSourceBoardMacro ScalarAccessBoardClockSchedule
  ScalarAccessRvcOrdinaryLoadDecode ScalarAccessRvcOrdinaryLoadDecodeInverse
  ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRetiredFetchWitness
  ScalarAccessBoardExactPmaCompressedClintWordLoadRetirement
  MacroSchedule ScalarAccessPointerMask.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardClintWordLoadRoute.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition bus := bus_route_step board (MasterHart 0).

Local Definition boundary `{FloatOps} initial_ram disk sectors sys h s :=
  scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s /\
  scalar_pmm_disabled s PrivM.

Definition scalar_exact_board_compressed_w4_clint_load_route target h (half : word16) : Prop :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let addr := scalar_clint_word_address target in
  (exists rd rs imm, decode16 half = Some (I_Load W4 true rd rs imm) /\
    bv_add (read_xreg h rs) imm = addr) /\
  eff = PrivM /\
  pmp_check (csr_pmp cs) eff addr W4 AccLoad = true.

Theorem scalar_exact_board_reachable_observed_compressed_w4_clint_load `{FloatOps}
    target initial_ram disk sectors sys h s step_no waiting final final_mem trace :
  let ram := sys_ram sys in
  let mem := mkSailPhysicalMemory (sys_rom sys) ram in
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  let typed := fun info : ST.instr_info =>
    sail_macro_observation handle step_no false initial s mem waiting trace
      (observe_sail_macro_outcome initial false waiting (ST.Step_Execute (ST.Retire_Success tt, info))) in
  let addr := scalar_clint_word_address target in
  let txn := scalar_clint_word_load_txn target (sys_clint sys) in
  boundary initial_ram disk sectors sys h s ->
  sail_macro_step handle step_no false (fun _ => true) s mem waiting final final_mem trace ->
  sail_macro_observes_hart_outcome handle step_no false s mem waiting trace HRetired ->
  (forall info, typed info ->
    ST.instr_info_compressed info = true /\
    forall half fetch_txns tlb ic,
      ST.instr_info_instbits info = bv_zero_extend 32 half ->
      fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
      bus_txns_step ram_bus fetch_txns ram ram ->
      scalar_exact_board_compressed_w4_clint_load_route target h half) ->
  exists info half fetch_txns tlb ic retired,
    let sys_final := scalar_source_board_tick (scalar_source_board retired sys ram) in
    let encoding := rvc_ordinary_load_encoding half in
    let rd := rvc_load_destination encoding in
    let rs := rvc_load_base encoding in
    let imm := sext64 (rvc_load_offset encoding) in
    typed info /\ ST.instr_info_compressed info = true /\
    ST.instr_info_instbits info = bv_zero_extend 32 half /\
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (Some (I_Load W4 true rd rs imm)) tlb ic) /\
    board_mmio_trace board (fetch_txns ++ [txn]) = [txn] /\
    hart_labeled_macro_step translate_addr_direct cfg (derive_irqs board sys 0) (clint_mtime (sys_clint sys))
      bus h sys (mkHartMacroObservation HRetired (fetch_txns ++ [txn])) retired sys /\
    hart_pc retired = bv_add_Z (hart_pc h) 2 /\ hart_tlb retired = tlb /\ hart_icache retired = ic /\
    waiting = false /\ final_mem = mem /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final retired final /\
    boundary initial_ram disk sectors sys_final retired final /\
    scalar_board_controls_preserved s final.
Proof.
  intros ram mem initial typed addr txn Hinvariant Hmacro Hretired Hpolicy.
  pose proof Hinvariant as ((Hreach & Hcoherent & Hboundary) & Hpm).
  destruct (scalar_exact_board_reachable_observed_retirement_fetch_bits
    initial_ram disk sectors sys h s step_no waiting final final_mem trace
    (conj Hreach (conj Hcoherent Hboundary)) Hmacro Hretired)
    as (_ & info & fetch_txns & tlb & ic & fetched & t_fetch & Htyped & _ & Horigin).
  destruct (Hpolicy info Htyped) as (Hcompressed & Hroute).
  destruct Horigin as [(raw & Hbase & _ & _) | (half & _ & Hbits & Hmatch)];
    [congruence|].
  pose proof Hmatch as (Hsource_fetch & Hfetch_bus & _ & _ & Hfetched & _).
  destruct (Hroute half fetch_txns tlb ic Hbits Hsource_fetch Hfetch_bus)
    as ((rd_source & rs_source & imm_source & Hdecode & Haddr) & Hmachine & Hallow).
  pose proof (rvc_ordinary_load_bits_from_source_decode half W4 true rd_source rs_source imm_source Hdecode)
    as Hform.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hhart.
  assert (HC : sail_misa_c_enabled fetched).
  { change (Sail._get_Misa_C (ST.register_lookup SailPostlude.sail_misa_reg fetched) =
      Z_to_bv 1 1).
    change (ST.register_lookup SailPostlude.sail_misa_reg s = rva20s64_misa) in Hmisa.
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hfetched)).
    rewrite (R_mc_misa _ _ (R_hart_machine_csrs _ _ Hhart)) in Hmisa.
    change (Sail._get_Misa_C (csr_misa (hart_csr h)) = Z_to_bv 1 1).
    rewrite Hmisa. apply bv_eq. reflexivity. }
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform HC)
    as (Hdecoded & _ & _).
  set (encoding := rvc_ordinary_load_encoding half).
  set (w := rvc_load_width encoding).
  set (rd := rvc_load_destination encoding).
  set (rs := rvc_load_base encoding).
  set (imm := sext64 (rvc_load_offset encoding)).
  assert (Hsame : I_Load w true rd rs imm = I_Load W4 true rd_source rs_source imm_source).
  { rewrite Hdecode in Hdecoded.
    change (Some (I_Load W4 true rd_source rs_source imm_source) =
      Some (I_Load w true rd rs imm)) in Hdecoded.
    exact (eq_sym (f_equal (fun result => match result with
      | Some decoded => decoded | None => I_Load w true rd rs imm
      end) Hdecoded)). }
  assert (Hwidth : w = W4).
  { exact (f_equal (fun decoded => match decoded with
      | I_Load width _ _ _ _ => width | _ => W1
      end) Hsame). }
  assert (Haddr' : bv_add (read_xreg h rs) imm = addr).
  { exact (eq_trans (f_equal (fun decoded => match decoded with
      | I_Load _ _ _ base offset => bv_add (read_xreg h base) offset | _ => addr
      end) Hsame) Haddr). }
  destruct (scalar_exact_board_compressed_w4_clint_load_retires_from_matched_fetch
    target initial_ram disk sectors sys h s step_no half tlb ic fetch_txns fetched t_fetch
    waiting final final_mem trace Hinvariant Hform Hwidth Hmatch Haddr' Hmachine Hallow Hmacro Hretired)
    as (Hfetch & Hprojection & Hsource & Hpc & Htlb & Hic & Hwaiting & Hmemory & Hclock & Hnext & Hcontrols).
  exists info, half, fetch_txns, tlb, ic.
  set (bytes := word_to_le_bytes W4 (zext64 (scalar_clint_word_value target (sys_clint sys)))).
  set (retired := retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (le_bytes_to_sext64 W4 bytes))
    (bv_add_Z (hart_pc h) 2)).
  exists retired.
  exact (conj Htyped (conj Hcompressed (conj Hbits (conj Hfetch (conj Hprojection (conj Hsource
    (conj Hpc (conj Htlb (conj Hic (conj Hwaiting (conj Hmemory (conj Hclock (conj Hnext Hcontrols))))))))))))).
Qed.

Definition scalar_exact_board_observed_compressed_w4_clint_load_input `{FloatOps}
    initial_ram disk sectors i s mem : Prop :=
  let initial := ST.register_lookup SailPostlude.sail_hart_state_reg s in
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h waiting final final_mem trace,
    mem = mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) ->
    boundary initial_ram disk sectors sys h s ->
    sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
      s mem waiting final final_mem trace ->
    exists target,
      sail_macro_observes_hart_outcome handle (input_step_no i) (input_exit_wait i)
        s mem waiting trace HRetired /\
      forall info,
        sail_macro_observation handle (input_step_no i) (input_exit_wait i) initial s mem waiting trace
          (observe_sail_macro_outcome initial (input_exit_wait i) waiting
            (ST.Step_Execute (ST.Retire_Success tt, info))) ->
        ST.instr_info_compressed info = true /\
        forall half fetch_txns tlb ic,
          ST.instr_info_instbits info = bv_zero_extend 32 half ->
          fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) ->
          bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) ->
          scalar_exact_board_compressed_w4_clint_load_route target h half.
