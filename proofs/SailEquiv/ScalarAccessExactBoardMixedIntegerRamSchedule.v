(** Mixed linear integer-program certificates and the one-tick schedule
    induction.  RVC steps use the existing matched provider; aligned LUI and
    AUIPC steps are supplied through the explicit upper-round interface below.
 *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailPhysicalBus SailScalarPhysicalBus SailMacro MacroSchedule
  SeqMacroOutcome ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule
  ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  ScalarAccessExactBoardBareRvcRamProgram ScalarAccessExactBoardBareRvcRamSchedule
  ScalarAccessExactBoardResetRegisterSuccessorFetch
  ScalarAccessBoardInitialBare RvcAddiComposition RvcEquiv_AluMacro
  Sv39EquivPmpScan DecodeEquiv_Upper ExecEquiv_Upper SailIrqUpdate BareFetch RamChunks
  ScalarAccessBoardExactPmaRamOutcomeScheduleAppend ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls ScalarAccessSourceBoardMacro BoundaryOutcomeAgreement.

Import ListNotations.
Open Scope Z_scope.

Local Definition mixed_board := sail_rva20s64_board_config 0x80000000.
Local Definition mixed_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition mixed_tick_input sys (n : Z) : macro_input :=
  {| input_irqs := derive_irqs mixed_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Inductive mixed_upper_kind := MixedLui | MixedAuipc.
Definition mixed_upper_opcode (k : mixed_upper_kind) :=
  match k with MixedLui => ST.LUI | MixedAuipc => ST.AUIPC end.
Definition mixed_upper_decode (k : mixed_upper_kind) (uimm : bv 20) (rd : reg_id) : Instr :=
  match k with
  | MixedLui => I_LUI rd (upper_imm uimm)
  | MixedAuipc => I_AUIPC rd (upper_imm uimm)
  end.

Inductive mixed_integer_step :=
| MixedRvcStep (insn : ST.instruction) (body : RvcIntegerBody) (rd : reg_id)
| MixedUpperStep (kind : mixed_upper_kind) (uimm : bv 20) (rd : reg_id).

(** The recursive source-data certificate.  RVC consumes two bytes and supports
    either instruction-halfword residue.  LUI/AUIPC consume four bytes and can
    occur only at a word-aligned PC. *)
Fixpoint mixed_integer_ram_certificate (ram : RamState) (pmp : PmpState)
    (pc : paddr) (steps : list mixed_integer_step) : Prop :=
  match steps with
  | [] => True
  | MixedRvcStep insn body rd :: rest =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_fetch_ok pmp pc /\
      mixed_integer_ram_certificate ram pmp (bv_add_Z pc 2) rest
  | MixedUpperStep kind uimm rd :: rest =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      range_contains (vb_ram_base mixed_board) (vb_ram_size mixed_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true /\
      mixed_integer_ram_certificate ram pmp (bv_add_Z pc 4) rest
  end.

Definition mixed_integer_source_ready (h : HartState) : Prop :=
  hart_wait h = false /\ hart_priv h = PrivM /\
  csr_mie (hart_csr h) = sail_zero64 /\
  sv39_pmp_addresses_legal (csr_pmp (hart_csr h)).

(** Provider expected from the general exact-boundary upper paired round.
    Its endpoint is the same shape as the RVC matched provider, with the
    concrete four-byte fetch transcript and PC+4 state frame. *)
Definition mixed_upper_round_provider `{FloatOps}
    (initial_ram : RamState) disk sectors : Prop :=
  forall sys h s step_no kind uimm rd,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    mixed_integer_source_ready h ->
    Z.rem (bv_unsigned (hart_pc h)) 4 = 0 ->
    ram_word32 (sys_ram sys) (hart_pc h) =
      encode_upper (mixed_upper_opcode kind) uimm rd ->
    range_contains (vb_ram_base mixed_board) (vb_ram_size mixed_board)
      (hart_pc h) W4 = true ->
    pmp_check (csr_pmp (hart_csr h)) PrivM (hart_pc h) W4 AccFetch = true ->
    exists h' sys' final trace,
      hart_pc h' = bv_add_Z (hart_pc h) 4 /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      mixed_integer_source_ready h' /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys' h' final /\
      sys_ram sys' = sys_ram sys /\
      mixed_memory sys' = mixed_memory sys /\
      hart_labeled_macro_step translate_addr_direct
        (board_to_platform_cfg mixed_board 0) (derive_irqs mixed_board sys 0)
        (clint_mtime (sys_clint sys))
        (ram_bus_step (vb_ram_base mixed_board) (vb_ram_size mixed_board))
        h (sys_ram sys) (mkHartMacroObservation HRetired
          (fetch32_txns (sys_ram sys) (hart_pc h))) h' (sys_ram sys') /\
      sail_macro_step (sail_scalar_physical_effects mixed_board) step_no false
        (fun _ => true) s (mixed_memory sys) false final (mixed_memory sys) trace /\
      sail_macro_observes_hart_outcome (sail_scalar_physical_effects mixed_board)
        step_no false s (mixed_memory sys) false trace HRetired /\
      scalar_board_clocked_macro_execution mixed_board step_no sys h s sys' h' final /\
      scalar_board_controls_preserved s final.

(** The induction below is intentionally presented over a provider interface.
    The RVC branch can instantiate the known matched theorem; the upper branch
    consumes [Hupper].  This keeps the recursive schedule independent of how
    the aligned LUI/AUIPC paired round is implemented. *)
Theorem scalar_exact_board_mixed_integer_ram_schedule
    `{FloatOps} initial_ram disk sectors ram steps
    (Hupper : mixed_upper_round_provider initial_ram disk sectors) :
  forall sys h s (step_no : Z),
    sys_ram sys = ram ->
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    mixed_integer_source_ready h ->
    mixed_integer_ram_certificate ram (csr_pmp (hart_csr h)) (hart_pc h) steps ->
    exists inputs boundaries observations sysf hf sf,
      scalar_exact_board_ram_outcome_schedule initial_ram disk sectors sys h s
        inputs boundaries observations sysf hf /\
      length observations = length steps /\
      scalar_ram_outcome_last_state s boundaries = sf /\
      scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sysf hf sf /\
      mixed_memory sysf = mixed_memory sys.
Proof.
  induction steps as [|step rest IH]; intros sys h s step_no Hram Hinv Hready Hcert.
  - exists [], [], [], sys, h, s. split; [constructor|].
    exact (conj eq_refl (conj eq_refl (conj Hinv eq_refl))).
  - destruct step as [insn body rd|kind uimm rd].
    + cbn [mixed_integer_ram_certificate] in Hcert.
      destruct Hcert as (Hencoding & Hchecks & Htail).
      destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
      assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
          (derive_irqs mixed_board sys 0) (clint_mtime (sys_clint sys)) = None).
      { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
      assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
      { rewrite Hpriv. reflexivity. }
      rewrite <- Hram in Hencoding.
      unfold scalar_bare_rvc_ram_fetch_ok in Hchecks.
      rewrite <- Hpriv in Hchecks.
      destruct (scalar_exact_board_rvc_matched_round_from_either_bare_fetch
        initial_ram disk sectors sys h s step_no insn body rd Hinv Hwait Hnone Hpriv
        Hencoding Hbare Hlegal Hchecks)
        as (s' & trace & Hsource & Hrun & Hobs & Hclock & Hinv' & Hram' & Hcontrols & _).
        set (h' := scalar_bare_rvc_ram_next (sys_ram sys) h body rd).
        assert (Hfields : hart_pc h' = bv_add_Z (hart_pc h) 2 /\
          hart_wait h' = hart_wait h /\ hart_priv h' = hart_priv h /\
          csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
          csr_mie (hart_csr h') = csr_mie (hart_csr h)).
        { pose proof (scalar_bare_rvc_ram_next_fields (sys_ram sys) h body rd) as Hstep_fields.
          cbv zeta in Hstep_fields. exact Hstep_fields. }
        destruct Hfields as (Hpc' & Hwait' & Hpriv' & Hpmp' & Hmie').
        assert (Hready' : mixed_integer_source_ready h').
        { unfold mixed_integer_source_ready.
          refine (conj _ (conj _ (conj _ _))).
          - rewrite Hwait'. exact Hwait.
          - rewrite Hpriv'. exact Hpriv.
          - rewrite Hmie'. exact Hmie.
          - rewrite Hpmp'. exact Hlegal. }
        assert (Htail' : mixed_integer_ram_certificate ram (csr_pmp (hart_csr h'))
            (hart_pc h') rest).
        { rewrite Hpmp', Hpc'. exact Htail. }
        assert (Hram_eq : sys_ram (scalar_source_board_tick
            (scalar_source_board h' sys (sys_ram sys))) = ram).
        { exact Hram. }
        destruct (IH (scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys)))
          h' s' (step_no + 1) Hram_eq Hinv' Hready' Htail')
          as (inputs & boundaries & observations & sysf & hf & sf & Hsuffix & Hlength & Hlast & Hinvf & Hmemf).
        set (txns := [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)]).
        exists (mixed_tick_input sys step_no :: inputs),
          ((false, s', mixed_memory (scalar_source_board_tick
            (scalar_source_board h' sys (sys_ram sys))), trace) :: boundaries),
          (mkHartMacroObservation HRetired txns :: observations), sysf, hf, sf.
        split.
        -- eapply ScalarRamOutcomeScheduleNext.
           ++ change (sail_macro_step (sail_scalar_physical_effects mixed_board) step_no false
                (fun _ => true) s (mixed_memory sys) false s' (mixed_memory sys) trace).
              exact Hrun.
           ++ constructor; [exact Hsource|exact Hobs|exact Hclock|exact Hinv'|exact Hcontrols].
           ++ exact Hsuffix.
        -- split; [now cbn; rewrite Hlength|]. split; [exact Hlast|]. split; [exact Hinvf|].
           rewrite Hmemf. reflexivity.
    + cbn [mixed_integer_ram_certificate] in Hcert.
      destruct Hcert as (Hrem & Hencoding & Hrange & Hpmp & Htail).
      rewrite <- Hram in Hencoding.
      destruct (Hupper sys h s step_no kind uimm rd Hinv Hready Hrem Hencoding Hrange Hpmp)
        as (h' & sys' & final & trace & Hpc' & Hpmp' & Hready' & Hinv' & Hram' & Hmemory' & Hsource
          & Hrun & Hobs & Hclock & Hcontrols).
      assert (Htail' : mixed_integer_ram_certificate ram (csr_pmp (hart_csr h'))
          (hart_pc h') rest).
      { rewrite Hpc', Hpmp'. exact Htail. }
      assert (Hram_next : sys_ram sys' = ram) by (rewrite Hram'; exact Hram).
      destruct (IH sys' h' final (step_no + 1) Hram_next Hinv' Hready' Htail')
        as (inputs & boundaries & observations & sysf & hf & sf & Hsuffix & Hlength & Hlast & Hinvf & Hmemf).
      exists (mixed_tick_input sys step_no :: inputs),
        ((false, final, mixed_memory sys', trace) :: boundaries),
        (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h)) :: observations),
        sysf, hf, sf.
      split.
      * eapply ScalarRamOutcomeScheduleNext.
        -- change (sail_macro_step (sail_scalar_physical_effects mixed_board) step_no false
              (fun _ => true) s (mixed_memory sys) false final (mixed_memory sys') trace).
           rewrite Hmemory'. exact Hrun.
        -- constructor; [exact Hsource|exact Hobs|exact Hclock|exact Hinv'|exact Hcontrols].
        -- exact Hsuffix.
      * split; [now cbn; rewrite Hlength|]. split; [exact Hlast|]. split; [exact Hinvf|].
        exact (eq_trans Hmemf Hmemory').
Qed.
