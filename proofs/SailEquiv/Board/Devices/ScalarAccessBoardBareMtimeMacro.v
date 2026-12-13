(** * Bare W8 mtime generated load macro over the concrete Sail board *)
From Stdlib Require Import List ZArith Relations Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart FloatOps Sv39 PMP Decode.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro SailPostlude PCBridge
  ClockBridge ClintEquiv_Profile
  SeqMacroOutcome ScalarAccessDeviceLoadMacro
  ScalarAccessBoardClintCheckedRead ScalarAccessBoardClintMacroSchedule
  ScalarAccessSourceBoardMacro ScalarAccessBoardBareMtimeLoadMacro SailScalarPhysicalBus
  SailPhysicalBus XRegBridge MemComposition TryStepSuccess HartStateEquiv BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Local Definition board_mtime_pa : paddr := Z_to_bv 64 0x0200BFF8.
Local Definition board_mtime_txn (sys : SysState) : BusTxn :=
  (BusLoad board_mtime_pa W8 RData, BusOk (clint_mtime (sys_clint sys))).

(** This is the generated load macro specialized to the Bare identity access
    at CLINT mtime. The source LOAD relation and the whole bus route are
    constructed here; generated register, trigger, translation and checked
    read runs remain explicit so the caller can discharge them from the
    concrete Sail state. *)
Theorem scalar_sail_board_bare_mtime_generated_load `{FloatOps}
    ram_size sys s s_irq fetched addressed read_regs h
    step_no exit_wait w (signed : bool) (imm : mword 12) (rs rd : reg_id)
    ai reentrant raw tlb1 ic1 bytes (fetch_bus : list BusTxn)
    irq_trace interrupt_trace reenter_trace fetch_trace info_trace address_trace read_trace
    pma_attrs :
  let bcfg := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg bcfg 0 in
  let translate := translate_addr_direct in
  let irqs := derive_irqs bcfg sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects bcfg in
  let mem := mkSailPhysicalMemory rom ram in
  let body_in := put_sail_nextpc fetched (@SailStdpp.Operators_mwords.add_vec_int 64
    (sail_pc fetched) 4) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let value := le_bytes_to_sext64 W8 bytes in
  let h_final := set_sbuf (retire_to (write_xreg h_read rd value)
    (bv_add_Z (hart_pc h) 4)) [] in
  let body_out := sail_xwrite read_regs rd value in
  w = W8 -> signed = true ->
  length bytes = 8%nat ->
  bytes = word_to_le_bytes W8 (clint_mtime (sys_clint sys)) ->
  hart_wait h = false ->
  hart_sbuf h = [] ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  sys_harts sys !! 0%nat = Some h ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) fetch_bus ->
  bus_txns_step (bus_route_step bcfg (MasterHart 0)) fetch_bus sys sys ->
  fetch_instr_using translate cfg h fetch_bus
    (FetchOk 4 raw (Some (I_Load W8 true rd rs (sext64 imm))) tlb1 ic1) ->
  bv_add (read_xreg h rs) (sext64 imm) = board_mtime_pa ->
  translate cfg (hart_csr h) tlb1 (hart_priv h) AccLoad board_mtime_pa []
    (TransOk board_mtime_pa tlb1) ->
  pmp_check (csr_pmp (hart_csr h)) (effective_priv (hart_csr h) (hart_priv h) AccLoad)
    board_mtime_pa W8 AccLoad = true ->
  pma_check_access cfg board_mtime_pa W8 AccLoad false false = Some pma_attrs ->
  pma_mem_type pma_attrs = IOMemory ->
  is_aligned board_mtime_pa W8 = true ->
  sail_run handle (Sail.update_mip tt) (s, mem) tt (s_irq, mem) irq_trace ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s_irq = ST.HART_ACTIVE tt ->
  sail_run handle (Sail.dispatchInterrupt
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) None (sample_retirement_state s_irq, mem) interrupt_trace ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint
      (ST.register_lookup sail_priv_reg (sample_retirement_state s_irq)))
    (sample_retirement_state s_irq, mem) reentrant (sample_retirement_state s_irq, mem) reenter_trace ->
  sail_run handle (Sail.fetch tt) (sample_retirement_state s_irq, mem)
    (ST.F_Base (encode_load W8 true imm rs rd)) (fetched, mem) fetch_trace ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) fetched = ('b"0") ->
  sail_run handle (Sail.default_access_info (ST.Load ST.Data))
    (body_in, mem) ai (body_in, mem) info_trace ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm)
      (ST.Load ST.Data) ai 8)
    (body_in, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr board_mtime_pa))
    (addressed, mem) address_trace ->
  sail_run handle (Sail.vmem_read_addr (ST.Virtaddr board_mtime_pa) 8
      (ST.Load ST.Data) ai false false false)
    (addressed, mem) (Values.Ok (Z_to_bv 64 (little_endian_to_bv 8 bytes)))
    (read_regs, mem) read_trace ->
  R_xregs h_read read_regs ->
  sail_nextpc read_regs = bv_add_Z (hart_pc h) 4 ->
  ST.register_lookup SailPostlude.sail_hart_state_reg body_out = ST.HART_ACTIVE tt ->
  ST.register_lookup SailPostlude.sail_written_trigger_index_reg body_out = None ->
  exists trace,
    hart_labeled_macro_step translate cfg irqs mtime
      (bus_route_step bcfg (MasterHart 0)) h sys
      (mkHartMacroObservation HRetired (fetch_bus ++ [board_mtime_txn sys])) h_final sys /\
    sail_macro_step handle step_no exit_wait (fun _ => true) s mem false
      (tick_clock_state (successful_try_step_state body_out)) mem trace /\
    board_hart_step bcfg 0%nat sys h
      (HBus (fetch_bus ++ [board_mtime_txn sys])) h_final /\
    clos_refl_trans SysState
      (fun before after => sys_step bcfg before EvSilent after)
      sys (scalar_source_board_tick (scalar_source_board h_final sys ram)) /\
    (R_hart h_read read_regs ->
      clock_gate body_out (ST.register_lookup sail_priv_reg body_out) =
        negb (bv_bit (csr_mcountinhibit (hart_csr (write_xreg h_read rd value))) 0) ->
      ST.register_lookup sail_minstret_increment_reg body_out =
        negb (bv_bit (csr_mcountinhibit (hart_csr (write_xreg h_read rd value))) 2) ->
      R_hart h_final (tick_clock_state (successful_try_step_state body_out))) /\
    (ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
      sail_macro_observes_hart_outcome handle step_no exit_wait s mem false trace HRetired).
Proof.
  intros bcfg cfg translate irqs mtime rom ram handle mem body_in h_read value h_final body_out
    Hw Hsigned Hbytes Hdata Hwait Hempty Hpending Hhart Hmhartid Hclint Hram Hroute
    Hfetch Hva Htrans Hpmp Hpma Hio Haligned Hirq Hactive Hinterrupt Hreenter Hsailfetch Hlanding
    Hinfo Haddr Hread Hx Hnext Hbodyactive Hnotrigger.
  subst w signed.
  subst bytes.
  set (txn := board_mtime_txn sys).
  assert (Hsource_mtime : load_scalar_using translate cfg (hart_csr h) (hart_priv h) []
      tlb1 board_mtime_pa W8 [txn]
      (LoadOk (word_to_le_bytes W8 (clint_mtime (sys_clint sys))) tlb1)).
  { unfold txn, board_mtime_txn, cfg, bcfg, translate.
    eapply scalar_bare_mtime_load_chunk
      with (translate := translate_addr_direct)
        (cfg := board_to_platform_cfg (sail_rva20s64_board_config ram_size) 0)
        (cs := hart_csr h) (priv := hart_priv h) (tlb := tlb1)
        (st := sys_clint sys) (walk := []) (attrs := pma_attrs).
    - exact Htrans.
    - exact Hpmp.
    - exact Hpma.
    - exact Hio.
    - exact Haligned. }
  assert (Hsource_load : load_scalar_using translate cfg (hart_csr h) (hart_priv h) []
      tlb1 (bv_add (read_xreg h rs) (sext64 imm)) W8 [txn]
      (LoadOk (word_to_le_bytes W8 (clint_mtime (sys_clint sys))) tlb1)).
  { rewrite Hva. exact Hsource_mtime. }
  assert (Hsource_load_sbuf : load_scalar_using translate cfg (hart_csr h) (hart_priv h)
      (hart_sbuf h) tlb1 (bv_add (read_xreg h rs) (sext64 imm)) W8 [txn]
      (LoadOk (word_to_le_bytes W8 (clint_mtime (sys_clint sys))) tlb1)).
  { rewrite Hempty. exact Hsource_load. }
  destruct (scalar_sail_board_mtime_route_append ram_size sys s fetch_bus
      Hmhartid Hclint Hram Hroute) as [Hbus _].
  assert (Hmacro := @scalar_device_load_macro_from_generated_access H
    SysState (bus_route_step bcfg (MasterHart 0)) bcfg cfg translate irqs mtime h
    s s_irq fetched addressed read_regs rom ram sys step_no exit_wait W8 true
    imm rs rd ai reentrant raw tlb1 ic1 tlb1
    (word_to_le_bytes W8 (clint_mtime (sys_clint sys)))
    fetch_bus [txn] irq_trace interrupt_trace reenter_trace fetch_trace info_trace
    address_trace read_trace
    ltac:(reflexivity) ltac:(reflexivity) Hwait
    Hpending Hempty Hfetch Hsource_load_sbuf Hbus Hirq Hactive Hinterrupt Hreenter
    Hsailfetch Hlanding Hinfo ltac:(rewrite Hva; exact Haddr) ltac:(rewrite Hva; exact Hread)
    Hx Hnext Hbodyactive Hnotrigger).
  destruct Hmacro as [trace [Hlabel [Hsail [Hpc [Hxframe [Hstate Hout]]]]]].
  assert (Hboard : board_hart_step bcfg 0%nat sys h
      (HBus (fetch_bus ++ [txn])) h_final).
  { change (hart_step_direct cfg irqs mtime h (HBus (fetch_bus ++ [txn])) h_final).
    set (h_ret := retire_to (write_xreg h_read rd value) (bv_add_Z (hart_pc h) 4)).
    assert (Hret_empty : hart_sbuf h_ret = []).
    { unfold h_ret, h_read, retire_to, set_csr, set_pc, write_xreg.
      destruct (decidable.bool_decide (bv_unsigned rd = 0)); exact Hempty. }
    replace h_final with h_ret by (unfold h_final; fold h_ret; now destruct h_ret; cbn in Hret_empty; subst).
    exact (@StepUsing_Load H translate HartEvent (fun _ ev => ev) cfg irqs mtime h
      fetch_bus [txn] 4 raw tlb1 ic1 W8 true rd rs (sext64 imm)
      (word_to_le_bytes W8 (clint_mtime (sys_clint sys))) tlb1 Hwait Hpending Hfetch Hsource_load_sbuf). }
  exists trace. split; [exact Hlabel|]. split; [exact Hsail|]. split; [exact Hboard|].
  split; [|now split].
  exact (scalar_sail_board_clint_load_macro_schedule ram_size sys h h_final
    (fetch_bus ++ [txn]) Hhart eq_refl Hboard Hbus).
Qed.
