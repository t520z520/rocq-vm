(** * Quiescent aligned Machine CSR phases from a small execute witness *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import CSR.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge MacroSchedule CsrComposition
  IrqEquivTimerProfile CsrEquiv_DecodeMscratch BareFetch SailIrqUpdate
  ScalarAccessExactBoardBareFetchSlot16Trace ScalarAccessExactBoardRamFetchRegisterFrame
  ScalarAccessExactBoardAlignedPhaseWitnesses ScalarAccessExactBoardPmpCsrCertifiedReplay
  ScalarAccessUpdateMipRegisterFrame.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_aligned_csr_phases cs i s rom ram addr operand rd immediate op :
  let board := sail_rva20s64_board_config 0x80000000 in
  let mem := mkSailPhysicalMemory rom ram in
  let effects := sail_scalar_physical_effects board in
  macro_ticks_once i ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s)) ('b"1") = true ->
  ST.register_lookup sail_priv_reg s = ST.Machine ->
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt ->
  ST.register_lookup r_mie s = sail_zero64 ->
  ST.register_lookup (ST.R_bitvector_1 ST.elp) s = ('b"0") ->
  Z.rem (bv_unsigned (sail_pc s)) 4 = 0 ->
  ram_word32 ram (sail_pc s) = encode_csr_raw addr operand rd immediate op ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivM s ram ->
  (forall s_irq ti,
    sail_run effects (Sail.update_mip tt) (s, mem) tt (s_irq, mem) ti ->
    let sampled := sample_retirement_state s_irq in
    let execution := put_sail_nextpc sampled (@add_vec_int 64 (sail_pc sampled) 4) in
    exists body t_exec,
      sail_run effects (Sail.execute (sail_csr_decoded addr operand rd immediate op))
        (execution, mem) Sail.RETIRE_SUCCESS (body, mem) t_exec /\
      ST.register_lookup SailPostlude.sail_hart_state_reg body = ST.HART_ACTIVE tt /\
      ST.register_lookup SailPostlude.sail_written_trigger_index_reg body = None) ->
  scalar_exact_board_csr_round_phases 0x80000000 i s mem addr operand rd immediate op.
Proof.
  cbn zeta.
  intros Htick Hmisa Hpriv Hactive Hmie Help Hpc Hram Hdomain Hexecute.
  set (board := sail_rva20s64_board_config 0x80000000).
  set (mem := mkSailPhysicalMemory rom ram) in *.
  destruct (scalar_exact_board_quiescent_aligned_base_phases cs PrivM s rom ram
    (encode_csr_raw addr operand rd immediate op)
    Hmisa Hpriv Hmie Hpc Hram Hdomain)
    as (s_irq & ti & td & reentrant & tf & Hupdate & Hdispatch & Hreenter & Hfetch).
  pose proof (sail_scalar_sample_after_update_mip_register_frame board s mem s_irq ti
    SailPostlude.sail_hart_state_reg Hmisa eq_refl eq_refl Hupdate) as Hactive_irq.
  rewrite sample_retirement_lookup_other in Hactive_irq by reflexivity.
  rewrite Hactive in Hactive_irq.
  destruct (Hexecute s_irq ti Hupdate) as (body & t_exec & Hexec & Hbody_active & Htrigger).
  assert (Hmachine_domain : scalar_exact_board_ram_fetch_domain 0x80000000 cs s ram).
  { destruct Hdomain as (Hsize & Hrel & Hlegal & _ & _ & Htable & Hhtif & Hpart).
    exact (conj Hsize (conj Hrel (conj Hlegal (conj Htable (conj Hhtif Hpart))))). }
  exists cs, s_irq, (sample_retirement_state s_irq), mem, body, mem, reentrant, ti, td, [], tf, t_exec.
  exact (conj Htick (conj Hmisa (conj Hupdate (conj Hactive_irq (conj Hpriv
    (conj Hdispatch (conj Hreenter (conj Hfetch (conj Hmachine_domain
    (conj Help (conj Hexec (conj Hbody_active Htrigger)))))))))))).
Qed.
