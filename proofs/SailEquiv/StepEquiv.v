(** * Top-level Bare-machine step equivalence assembly

    This file starts the assembly of the handwritten hart step relation with
    the completed Sail quiescent Bare-macro theorems.  The centrepieces are
    two boundary profiles:

    - [R_bare_core] contains the architectural relation [R_hart] together with
      the Bare-machine conditions that are common to fetch, load, store and
      timer-interrupt steps: machine privilege, PMP disabled, [mseccfg.PMM]
      off, raw [mstatus.MPRV] clear, no Sv39 translation, no HTIF, and a zero
      raw interrupt-pending word.

    - [R_bare_boundary] adds the quiescent interrupt conditions needed by the
      ALU/load/store macros: disabled machine interrupt enables, an unexpired
      timer, and unfiltered cycle/instret counters.

    Timer interrupts need the opposite timer polarity and the architectural
    trap-enable conditions, so [R_bare_mti_boundary] extends [R_bare_core]
    separately.

    The bridge lemmas below project these profiles onto
    [R_opimm_initial]/[sail_irqs_quiescent] and [mti_boundary_profile]. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts MachineWord.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR FloatOps Decode PMP Sv39.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailMacro SeqMacro StoreBuffer RamReadAdapter
  RamWriteAdapter PCBridge XRegBridge ClockBridge MachineRegisterEquiv
  SailPostlude SailIrqUpdate IrqEquivTimer MemComposition RamChunks Sv39Equiv
  TrapEquivEntry TrapEquivRegisters DecodeEquiv_OpImm DecodeEquiv_Op DecodeEquiv_OpW
  DecodeEquiv_ShiftImm DecodeEquiv_Upper DecodeEquiv_Branch DecodeEquiv_Jump
  ExecEquiv_Upper ExecEquiv_Branch ExecEquiv_Jump DecodedBaseALU BareFetch
  OpImmComposition HartStateEquiv ActiveOpImm RegALUComposition RegALUWComposition
  ShiftImmComposition UpperBranchComposition JumpComposition
  MemFetchComposition IrqEquivMtiComposition.

Open Scope Z_scope.

(** ** Common Bare-machine conditions *)

Record R_bare_core (h : HartState) (s : ST.regstate) : Prop := {
  rbc_hart : R_hart h s;
  rbc_machine : hart_priv h = PrivM;
  rbc_wait : hart_wait h = false;
  rbc_mip : ST.register_lookup SailIrqUpdate.r_mip s = SailIrqUpdate.sail_zero64;
  rbc_msip :
    access_vec_dec (ST.register_lookup SailIrqUpdate.r_msip s) 0 = ('b"0");
  rbc_sig_msip : ST.register_lookup SailIrqUpdate.r_sig_msip s = ('b"0");
  rbc_stce :
    Sail._get_MEnvcfg_STCE (ST.register_lookup SailIrqUpdate.r_menvcfg s) = ('b"0");
  rbc_mseccfg_pmm :
    Sail._get_Seccfg_PMM
      (ST.register_lookup (ST.R_bitvector_64 ST.mseccfg) s) = Z_to_bv 2 0;
  rbc_mprv :
    Sail._get_Mstatus_MPRV
      (ST.register_lookup (ST.R_bitvector_64 ST.mstatus) s) = ('b"0");
  rbc_fetch_bare :
    translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false;
  rbc_load_bare :
    translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false;
  rbc_store_bare :
    translation_active (hart_csr h)
      (effective_priv (hart_csr h) (hart_priv h) AccStore) = false;
  rbc_pmp_off : forall i, 0 <= i < 16 ->
    Sail._get_Pmpcfg_ent_A
      (Values.vec_access_dec
        (ST.register_lookup (ST.R_vector_64_bitvector_8 ST.pmpcfg_n) s) i) =
    Z_to_bv 2 0;
  rbc_no_htif :
    ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None
}.

(** ** Quiescent Bare profile used by ALU and memory macros *)

Record R_bare_boundary (h : HartState) (s : ST.regstate) : Prop := {
  rb_core : R_bare_core h s;
  rb_mie_zero : csr_mie (hart_csr h) = SailIrqUpdate.sail_zero64;
  rb_timer_not_expired :
    Sail.zopz0zIzJ_u (ST.register_lookup SailIrqUpdate.r_mtimecmp s)
      (ST.register_lookup SailIrqUpdate.r_mtime s) = false;
  rb_cy_unfiltered :
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.mcyclecfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0");
  rb_ir_unfiltered :
    Sail.counter_priv_filter_bit
      (ST.register_lookup (ST.R_bitvector_64 ST.minstretcfg) s)
      (ST.register_lookup sail_priv_reg s) = ('b"0")
}.

(** ** Bare profile for a pending machine timer interrupt *)

Record R_bare_mti_boundary (h : HartState) (s : ST.regstate)
    (irqs : IrqLines) : Prop := {
  rbm_core : R_bare_core h s;
  rbm_timer_expired :
    Sail.zopz0zIzJ_u (ST.register_lookup SailIrqUpdate.r_mtimecmp s)
      (ST.register_lookup SailIrqUpdate.r_mtime s) = true;
  rbm_s_enabled :
    @eq_vec 1 (Sail._get_Misa_S (csr_misa (hart_csr h))) ('b"1") = true;
  rbm_mie7 : bv_bit (csr_mie (hart_csr h)) 7 = true;
  rbm_global_mie :
    bv_bit (csr_mstatus (hart_csr h)) mstatus_MIE_bit = true;
  rbm_no_delegate : csr_mideleg (hart_csr h) = SailIrqUpdate.sail_zero64;
  rbm_sig_meip : ST.register_lookup r_sig_meip s = ('b"0");
  rbm_timer_pin :
    irq_mtip irqs =
    Sail.zopz0zIzJ_u (ST.register_lookup SailIrqUpdate.r_mtimecmp s)
      (ST.register_lookup SailIrqUpdate.r_mtime s);
  rbm_no_meip : irq_meip irqs = false;
  rbm_no_msip : irq_msip irqs = false
}.

(** ** Projections *)

Lemma R_bare_boundary_core h s :
  R_bare_boundary h s -> R_bare_core h s.
Proof. intros H. exact (rb_core h s H). Qed.

Lemma R_bare_boundary_hart h s :
  R_bare_boundary h s -> R_hart h s.
Proof. intros H. exact (rbc_hart h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_boundary_machine h s :
  R_bare_boundary h s -> hart_priv h = PrivM.
Proof. intros H. exact (rbc_machine h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_boundary_wait h s :
  R_bare_boundary h s -> hart_wait h = false.
Proof. intros H. exact (rbc_wait h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_boundary_fetch_bare h s :
  R_bare_boundary h s ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false.
Proof. intros H. exact (rbc_fetch_bare h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_boundary_load_bare h s :
  R_bare_boundary h s ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false.
Proof. intros H. exact (rbc_load_bare h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_boundary_store_bare h s :
  R_bare_boundary h s ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = false.
Proof. intros H. exact (rbc_store_bare h s (R_bare_boundary_core h s H)). Qed.

Lemma R_bare_mti_boundary_core h s irqs :
  R_bare_mti_boundary h s irqs -> R_bare_core h s.
Proof. intros H. exact (rbm_core h s irqs H). Qed.

Lemma R_bare_mti_boundary_hart h s irqs :
  R_bare_mti_boundary h s irqs -> R_hart h s.
Proof.
  intros H. exact (rbc_hart h s (R_bare_mti_boundary_core h s irqs H)).
Qed.

(** ** Bridge: the quiescent Bare profile gives the ALU initial profile *)

Lemma R_bare_boundary_opimm_initial h s :
  R_bare_boundary h s -> R_opimm_initial h s.
Proof.
  intros H. destruct H as [Hcore Hmie Htimer Hcy Hir].
  destruct Hcore as [Hrh Hmach Hwait Hmip Hmsip Hsig Hstce Hpmm Hmprv
    Hfetch Hload Hstore Hpmp Hhtif].
  constructor.
  - exact (R_hart_pc h s Hrh).
  - exact (R_hart_xregs h s Hrh).
  - exact (R_hart_counters h s Hrh).
  - exact (R_hart_counter_inhibit h s Hrh).
  - exact Hcy.
  - exact Hir.
  - exact (R_hart_active h s Hrh Hwait).
  - exact (R_hart_no_trigger_index h s Hrh).
  - exact (R_hart_no_landing_pad h s Hrh).
Qed.

(** ** Bridge: the quiescent Bare profile gives the interrupt quiescence facts *)

Lemma R_bare_boundary_irqs_quiescent h s :
  R_bare_boundary h s -> sail_irqs_quiescent s.
Proof.
  intros H. destruct H as [Hcore Hmie Htimer Hcy Hir].
  destruct Hcore as [Hrh Hmach Hwait Hmip Hmsip Hsig Hstce Hpmm Hmprv
    Hfetch Hload Hstore Hpmp Hhtif].
  constructor.
  - exact Hmip.
  - unfold SailIrqUpdate.r_mie.
    rewrite (R_mc_mie _ _ (R_hart_machine_csrs h s Hrh)).
    exact Hmie.
  - exact Hmsip.
  - exact Hsig.
  - exact Htimer.
  - exact Hstce.
Qed.

(** ** Bridge: the pending-timer Bare profile gives [mti_boundary_profile] *)

Lemma R_bare_mti_boundary_profile h s irqs :
  R_bare_mti_boundary h s irqs -> mti_boundary_profile h s irqs.
Proof.
  intros H. destruct H as [Hcore Htimer Hs_enabled Hmie7 HMIE Hdeleg Hmeip
    Hpin Hno_meip Hno_msip].
  destruct Hcore as [Hrh Hmach Hwait Hmip Hmsip Hsig Hstce Hpmm Hmprv
    Hfetch Hload Hstore Hpmp Hhtif].
  constructor.
  - exact (R_hart_machine_csrs h s Hrh).
  - exact (R_hart_privilege h s Hrh).
  - exact Hmach.
  - exact Hwait.
  - exact (R_hart_active h s Hrh Hwait).
  - exact (R_hart_sbuf_nil h s Hrh).
  - exact Hmip.
  - exact Hmsip.
  - exact Hsig.
  - exact Htimer.
  - exact Hstce.
  - exact Hs_enabled.
  - exact Hmie7.
  - exact HMIE.
  - exact Hdeleg.
  - exact Hmeip.
  - exact Hpin.
  - exact Hno_meip.
  - exact Hno_msip.
Qed.

(** ** Discharging the Bare fetch profile from the core conditions *)

Lemma R_bare_boundary_fetch_profile h s pc r :
  R_bare_boundary h s ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pc + 4 ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pc + 4 ->
  Sail.matching_pma_region
    (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
    (ST.Physaddr pc) 4 = Some r ->
  ST.PMA_executable (ST.PMA_Region_attributes r) = true ->
  sail_bare_fetch_profile s pc r.
Proof.
  intros H Hclint Hsig Hmatch Hexec.
  destruct H as [Hcore Hmie Htimer Hcy Hir].
  destruct Hcore as [Hrh Hmach Hwait Hmip Hmsip Hsig0 Hstce Hpmm Hmprv
    Hfetch Hload Hstore Hpmp Hhtif].
  constructor.
  - rewrite (R_hart_privilege h s Hrh), Hmach. reflexivity.
  - exact Hclint.
  - exact Hsig.
  - exact Hhtif.
  - exact Hmatch.
  - exact Hexec.
  - exact Hpmp.
Qed.

(** ** Discharging the Bare memory checks from the core conditions *)

Lemma R_bare_boundary_mem_ok h s (pa : paddr) (w : AccessWidth)
    (is_write : bool) :
  R_bare_boundary h s ->
  bv_unsigned Sail.plat_clint_base + bv_unsigned Sail.plat_clint_size <
    bv_unsigned pa + width_bytes_Z w ->
  bv_unsigned Sail.plat_sig_base + bv_unsigned Sail.plat_sig_size <
    bv_unsigned pa + width_bytes_Z w ->
  (exists r,
    Sail.matching_pma_region
      (ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s)
      (ST.Physaddr pa) (width_bytes_Z w) = Some r /\
    (if is_write then ST.PMA_writable (ST.PMA_Region_attributes r)
     else ST.PMA_readable (ST.PMA_Region_attributes r)) = true) ->
  sail_bare_machine_mem_ok s pa w is_write.
Proof.
  intros H Hclint Hsig [r [Hpma Hperm]].
  destruct H as [Hcore Hmie Htimer Hcy Hir].
  destruct Hcore as [Hrh Hmach Hwait Hmip Hmsip Hsig0 Hstce Hpmm Hmprv
    Hfetch Hload Hstore Hpmp Hhtif].
  constructor.
  - rewrite (R_hart_privilege h s Hrh), Hmach. reflexivity.
  - exact Hmprv.
  - exact Hpmm.
  - exact Hhtif.
  - exact Hclint.
  - exact Hsig.
  - exists r. split; assumption.
  - exact Hpmp.
Qed.

(** ** R_hart-based step corollaries *)

Corollary opimm_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op imm rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opimm op imm rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseImm op imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (opimm_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait op imm rs rd r Hinit Hirq Hempty Hwait Hsel).
  - exact Hword.
  - exact Hrem.
  - exact Hbaref.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact Hprof.
Qed.

Corollary op_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_op op rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseReg op rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (op_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait op rs1 rs2 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary opw_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op rs1 rs2 rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_opw op rs1 rs2 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseRegW op rs1 rs2) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (opw_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait op rs1 rs2 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary shiftimm_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm op shamt rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseShift op shamt rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (shiftimm_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait op shamt rs rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary shiftimm32_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait op shamt rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_shiftimm32 op shamt rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseShiftW op shamt rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (shiftimm32_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait op shamt rs rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary addiw_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait imm rs rd r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_addiw imm rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_base_alu h (BaseAddIW imm rs) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (addiw_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait imm rs rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary upper_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm : bv 20) (rd : reg_id) (op : ST.uop) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_upper op imm rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_upper h imm rd op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (upper_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait imm rd op r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary branch_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm12 : bv 12) (rs1 rs2 : reg_id) (op : ST.bop) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_branch op imm12 rs1 rs2 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  (branch_taken h op rs1 rs2 = true ->
    aligned_jump (branch_target h (bv_concat 13 imm12 (Z_to_bv 1 0)))) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_branch h (bv_concat 13 imm12 (Z_to_bv 1 0)) rs1 rs2 op (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Halign Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (branch_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait imm12 rs1 rs2 op r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary jal_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm20 : bv 20) (rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_jal imm20 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jump_target h (bv_concat 21 imm20 (Z_to_bv 1 0))) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_jal h (bv_concat 21 imm20 (Z_to_bv 1 0)) rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Halign Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (jump_bare_quiescent_macro_full_jal cfg irqs mtime h s base size ram
    step_no exit_wait imm20 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary jalr_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait (imm12 : bv 12) (rs1 rd : reg_id) r :
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_jalr imm12 rs1 rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  aligned_jump (jalr_target h rs1 imm12) ->
  sail_bare_fetch_profile s pc r ->
  exists ic s' tr,
    let h' := retire_jalr h imm12 rs1 rd (hart_tlb h) ic 4 in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc) h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi Halign Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (jump_bare_quiescent_macro_full_jalr cfg irqs mtime h s base size ram
    step_no exit_wait imm12 rs1 rd r Hinit Hirq Hempty Hwait Hsel);
    assumption.
Qed.

Corollary load_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w signed imm rs rd r :
  (w = W8 -> signed = true) ->
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_load w signed imm rs rd in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccLoad) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccLoad (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w false ->
  sail_bare_fetch_profile s pc r ->
  let bytes := mem_read_bytes ram va (width_bytes w) in
  let v := if signed then le_bytes_to_sext64 w bytes else le_bytes_to_word64 bytes in
  exists ic s' tr,
    let h' := retire_to (write_xreg (set_icache (set_tlb h (hart_tlb h)) ic) rd v)
      (bv_add_Z pc 4) in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ [ram_read_txn ram RData (va, w)]) h' ram /\
    sail_macro_step (registers_and_ram_reads base size)
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    bus_txns_step (ram_bus_step base size) (ram_reads base size tr) ram ram /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hw Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi
    va HbareL HpermL HrangeL HboundL HremL HmemL Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (load_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait w signed imm rs rd r Hw Hinit Hirq Hempty Hwait Hsel).
  - exact Hword.
  - exact Hrem.
  - exact Hbaref.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact HbareL.
  - exact HpermL.
  - exact HrangeL.
  - exact HboundL.
  - exact HremL.
  - exact HmemL.
  - exact Hprof.
Qed.

Corollary store_bare_step `{FloatOps} cfg irqs mtime h s
    base size ram step_no exit_wait w imm rs1 rs2 r :
  (base + size < bv_modulus 64)%Z ->
  R_bare_boundary h s ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  let pc := hart_pc h in
  let hi := bv_add_Z pc 2 in
  let word := encode_store w imm rs1 rs2 in
  ram_word32 ram pc = word ->
  Z.rem (bv_unsigned pc) 4 = 0 ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccFetch) = false ->
  fetch_permission cfg (hart_csr h) (hart_priv h) pc ->
  fetch_permission cfg (hart_csr h) (hart_priv h) hi ->
  range_contains base size pc W4 = true ->
  range_contains base size pc W2 = true ->
  range_contains base size hi W2 = true ->
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) (hart_priv h) AccStore) = false ->
  ram_permission cfg (hart_csr h) (hart_priv h) AccStore (va, w) ->
  range_contains base size va w = true ->
  (bv_unsigned va + width_bytes_Z w < bv_modulus 64)%Z ->
  Z.rem (bv_unsigned va) (width_bytes_Z w) = 0 ->
  sail_bare_machine_mem_ok s va w true ->
  sail_bare_fetch_profile s pc r ->
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let buffer := sbuf_enqueue_bytes_aux va bytes in
  let ram' := mem_write_bytes ram va bytes in
  exists ic s' tr,
    let h' := set_sbuf (retire_to (set_sbuf (set_icache (set_tlb h (hart_tlb h)) ic) buffer)
      (bv_add_Z pc 4)) [] in
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram
      (fetch32_txns ram pc ++ map drain_txn buffer) h' ram' /\
    sail_macro_step (registers_and_ram base size)
      step_no exit_wait (fun _ => true) s ram false s' ram' tr /\
    bus_txns_step (ram_bus_step base size)
      (flat_map write_drain_txns (ram_writes base size tr)) ram ram' /\
    R_pc h' s' /\ R_xregs h' s' /\ R_counters (hart_csr h') s' /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s) 1.
Proof.
  intros Hlimit Hbare Hsel pc hi word Hword Hrem Hbaref Hp0 Hp1 Hr4 Hr2 Hhi
    va HbareS HpermS HrangeS HboundS HremS HmemS Hprof.
  pose proof (R_bare_boundary_opimm_initial h s Hbare) as Hinit.
  pose proof (R_bare_boundary_irqs_quiescent h s Hbare) as Hirq.
  pose proof (R_hart_sbuf_nil h s (R_bare_boundary_hart h s Hbare)) as Hempty.
  pose proof (R_bare_boundary_wait h s Hbare) as Hwait.
  apply (store_bare_quiescent_macro_full cfg irqs mtime h s base size ram
    step_no exit_wait w imm rs1 rs2 r Hlimit Hinit Hirq Hempty Hwait Hsel).
  - exact Hword.
  - exact Hrem.
  - exact Hbaref.
  - exact Hp0.
  - exact Hp1.
  - exact Hr4.
  - exact Hr2.
  - exact Hhi.
  - exact HbareS.
  - exact HpermS.
  - exact HrangeS.
  - exact HboundS.
  - exact HremS.
  - exact HmemS.
  - exact Hprof.
Qed.

Corollary mti_bare_step `{FloatOps} cfg irqs mtime h s ram
    base size step_no exit_wait
    (Hp : R_bare_mti_boundary h s irqs)
    (Hmtvec : bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 0 \/
              bv_extract 0 2 (csr_mtvec (hart_csr h)) = Z_to_bv 2 1 \/
              tvec_addr (csr_mtvec (hart_csr h)) mcause_mti =
                Some (hart_pc (apply_trap h true (interrupt_code IrqMTimer)
                  (Z_to_bv 64 0))))
    (Hlegal : legalize_epc (hart_pc h) = hart_pc h) :
  let h' := apply_trap h true (interrupt_code IrqMTimer) (Z_to_bv 64 0) in
  exists s' s_trap tr,
    hart_seq_macro_step cfg irqs mtime (ram_bus_step base size) h ram nil h' ram /\
    sail_macro_step
      (with_registers_and_bus (with_plain_ram_reads base size reject_effects))
      step_no exit_wait (fun _ => true) s ram false s' ram tr /\
    R_pc h' s' /\
    ST.register_lookup sail_minstret_reg s' =
      ST.register_lookup sail_minstret_reg s_trap /\
    ST.register_lookup sail_mtime_reg s' =
      bv_add_Z (ST.register_lookup sail_mtime_reg s_trap) 1 /\
    ST.register_lookup mcause_mti_reg s_trap = csr_mcause (hart_csr h') /\
    ST.register_lookup mtval_reg s_trap = csr_mtval (hart_csr h') /\
    ST.register_lookup priv_reg s_trap = sail_privilege_of (hart_priv h') /\
    bv_extract 7 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 7 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 3 1 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 3 1 (csr_mstatus (hart_csr h')) /\
    bv_extract 11 2 (ST.register_lookup mstatus_reg s_trap) =
      bv_extract 11 2 (csr_mstatus (hart_csr h')) /\
    ST.register_lookup mepc_reg s_trap = csr_mepc (hart_csr h').
Proof.
  pose proof (R_bare_mti_boundary_profile h s irqs Hp) as Hmti.
  pose proof (R_hart_pc h s (R_bare_mti_boundary_hart h s irqs Hp)) as Hpc.
  pose proof (R_hart_no_trigger_index h s
    (R_bare_mti_boundary_hart h s irqs Hp)) as Hno_trigger.
  exact (paired_mti_macro cfg irqs mtime h s ram base size step_no exit_wait
    Hmti Hpc Hno_trigger Hmtvec Hlegal).
Qed.
