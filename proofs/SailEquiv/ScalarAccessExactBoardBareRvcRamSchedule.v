(** Lift a sequence of source-certified compressed ALU fetches to an exact
    Sail and source RAM outcome schedule. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro MacroSchedule
  SeqMacroOutcome ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardExactPmaRamOutcomeScheduleAppend
  ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  BareFetch RamChunks RvcAddiComposition RvcEquiv_AluMacro Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition one_tick_input sys (n : Z) : macro_input :=
  {| input_irqs := derive_irqs board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition scalar_bare_rvc_ram_next ram h body rd :=
  set_sbuf (retire_rvc_body h body rd (hart_tlb h)
    (icache_insert_half (hart_icache h) (hart_pc h) (ram_half ram (hart_pc h)))) [].

Definition scalar_bare_rvc_ram_fetch_ok pmp pc : Prop :=
  (Z.rem (bv_unsigned pc) 4 = 0 /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W4 = true /\
    pmp_check pmp PrivM pc W4 AccFetch = true) \/
  (Z.rem (bv_unsigned pc) 4 = 2 /\
    range_contains (vb_ram_base board) (vb_ram_size board) pc W2 = true /\
    pmp_check pmp PrivM pc W2 AccFetch = true).

Inductive scalar_bare_rvc_ram_path (ram : RamState) :
    HartState -> list HartMacroObservation -> HartState -> Prop :=
| ScalarBareRvcRamDone h : scalar_bare_rvc_ram_path ram h [] h
| ScalarBareRvcRamNext h insn body rd observations hf :
    hart_wait h = false ->
    (forall irqs mtime,
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None) ->
    hart_priv h = PrivM ->
    rvc_alu_encoding (ram_half ram (hart_pc h)) insn body rd ->
    translation_active (hart_csr h) (hart_priv h) = false ->
    sv39_pmp_addresses_legal (csr_pmp (hart_csr h)) ->
    scalar_bare_rvc_ram_fetch_ok (csr_pmp (hart_csr h)) (hart_pc h) ->
    scalar_bare_rvc_ram_path ram (scalar_bare_rvc_ram_next ram h body rd) observations hf ->
    scalar_bare_rvc_ram_path ram h
      (mkHartMacroObservation HRetired [ram_read_txn ram RFetch (hart_pc h, W2)] ::
        observations) hf.

Local Fixpoint step_numbers (count : nat) (start : Z) : list Z :=
  match count with
  | O => []
  | S remaining => start :: step_numbers remaining (start + 1)
  end.

Theorem scalar_exact_board_bare_rvc_ram_schedule
    `{FloatOps} initial_ram disk sectors ram h observations hf :
  scalar_bare_rvc_ram_path ram h observations hf ->
  forall sys s step_no,
    sys_ram sys = ram ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    exists inputs boundaries sysf sf,
      scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys h s
        inputs boundaries observations sysf hf /\
      map input_step_no inputs = step_numbers (length observations) step_no /\
      scalar_ram_outcome_last_state s boundaries = sf /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      memory sysf = memory sys.
Proof.
  intros Hpath.
  induction Hpath as
    [h | h insn body rd observations hf Hwait Hnone Hpriv Hencoding
          Hbare Hlegal Hchecks Hrest IH];
    intros sys s step_no Hram Hinv.
  - exists [], [], sys, s.
    split; [constructor|].
    exact (conj eq_refl (conj eq_refl (conj Hinv eq_refl))).
  - subst ram.
    set (h1 := scalar_bare_rvc_ram_next (sys_ram sys) h body rd).
    set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys (sys_ram sys))).
    unfold scalar_bare_rvc_ram_fetch_ok in Hchecks.
    rewrite <- Hpriv in Hchecks.
    destruct (scalar_exact_board_rvc_matched_round_from_either_bare_fetch
      initial_ram disk sectors sys h s step_no insn body rd Hinv Hwait
      (Hnone _ _) Hpriv Hencoding Hbare Hlegal Hchecks)
      as (s1 & trace & Hsource & Hrun & Hobs & Hclock & Hinv1 & Hram1 & Hcontrols & _).
    assert (Hmem1 : memory sys1 = memory sys) by reflexivity.
    destruct (IH sys1 s1 (step_no + 1) Hram1 Hinv1)
      as (inputs & boundaries & sysf & sf & Hsuffix & Hnumbers & Hlast & Hinvf & Hmemf).
    exists (one_tick_input sys step_no :: inputs),
      ((false, s1, memory sys1, trace) :: boundaries), sysf, sf.
    split.
    + eapply ScalarRamOutcomeScheduleNext.
      * change (sail_macro_step (sail_scalar_physical_effects board) step_no false
          (fun _ => true) s (memory sys) false s1 (memory sys1) trace).
        rewrite Hmem1. exact Hrun.
      * constructor; [exact Hsource|exact Hobs|exact Hclock|exact Hinv1|exact Hcontrols].
      * exact Hsuffix.
    + split.
      * simpl. now rewrite Hnumbers.
      * exact (conj Hlast (conj Hinvf (eq_trans Hmemf Hmem1))).
Qed.
