(** Typed per-round providers for the generic linear RAM schedule, with an
    RVC branch from the checked matched round and an upper branch delegated
    to the existing mixed upper provider. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Hart CSR PMP FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailMacro SailRun SailPhysicalBus SailScalarPhysicalBus MacroSchedule
  BareFetch RamChunks SeqMacroOutcome ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaRamOutcomeSchedule ScalarAccessBoardClockSchedule
  ScalarAccessBoardControls BoundaryOutcomeAgreement SailIrqUpdate
  Sv39EquivPmpScan ScalarAccessBoardInitialBare ScalarAccessSourceBoardMacro
  ScalarAccessExactBoardResetRegisterSuccessorFetch RvcAddiComposition RvcEquiv_AluMacro
  DecodeEquiv_Upper
  ScalarAccessExactBoardMixedIntegerRamSchedule
  ScalarAccessExactBoardBareColdAlignedRvcMatchedRound
  ScalarAccessExactBoardBareRvcRamSchedule ScalarAccessExactBoardBareRvcRamProgram
  ScalarAccessExactBoardLinearRamSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition mixed_linear_board := sail_rva20s64_board_config 0x80000000.
Local Definition mixed_linear_memory (sys : SysState) :=
  mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition mixed_linear_input (sys : SysState) (n : Z) : macro_input :=
  {| input_irqs := derive_irqs mixed_linear_board sys 0;
     input_mtime := clint_mtime (sys_clint sys); input_step_no := n;
     input_exit_wait := false; input_tick := fun _ => true |}.

Definition mixed_linear_advance (x : mixed_integer_step) : Z :=
  match x with MixedRvcStep _ _ _ => 2 | MixedUpperStep _ _ _ => 4 end.
Definition mixed_linear_ready := mixed_integer_source_ready.
Definition mixed_linear_head (ram : RamState) (pmp : PmpState)
    (pc : paddr) (x : mixed_integer_step) : Prop :=
  match x with
  | MixedRvcStep insn body rd =>
      rvc_alu_encoding (ram_half ram pc) insn body rd /\
      scalar_bare_rvc_ram_fetch_ok pmp pc
  | MixedUpperStep kind uimm rd =>
      Z.rem (bv_unsigned pc) 4 = 0 /\
      ram_word32 ram pc = encode_upper (mixed_upper_opcode kind) uimm rd /\
      range_contains (vb_ram_base mixed_linear_board) (vb_ram_size mixed_linear_board) pc W4 = true /\
      pmp_check pmp PrivM pc W4 AccFetch = true
  end.

Section MixedProviders.
Context `{FO : FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Definition scalar_exact_board_mixed_rvc_linear_provider : Prop :=
  forall sys h s n insn body rd,
    scalar_exact_board_fetch_fault_invariant initial_ram disk sectors sys h s ->
    mixed_integer_source_ready h ->
    rvc_alu_encoding (ram_half (sys_ram sys) (hart_pc h)) insn body rd ->
    scalar_bare_rvc_ram_fetch_ok (csr_pmp (hart_csr h)) (hart_pc h) ->
    exists h' sys' final trace,
      hart_pc h' = bv_add_Z (hart_pc h) 2 /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      mixed_integer_source_ready h' /\ sys_ram sys' = sys_ram sys /\
      mixed_linear_memory sys' = mixed_linear_memory sys /\
      scalar_exact_board_ram_outcome_round initial_ram disk sectors (mixed_linear_input sys n)
        sys h s false sys' h' final trace
        (mkHartMacroObservation HRetired
          [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)]) /\
      sail_macro_step (sail_scalar_physical_effects mixed_linear_board)
        n false (fun _ => true) s (mixed_linear_memory sys)
        false final (mixed_linear_memory sys') trace.

Theorem scalar_exact_board_mixed_rvc_linear_provider_proof :
  scalar_exact_board_mixed_rvc_linear_provider.
Proof.
  unfold scalar_exact_board_mixed_rvc_linear_provider.
  intros sys h s n insn body rd Hinv Hready Hencoding Hchecks.
  destruct Hready as (Hwait & Hpriv & Hmie & Hlegal).
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs mixed_linear_board sys 0) (clint_mtime (sys_clint sys)) = None).
  { rewrite Hpriv. apply scalar_source_select_pending_none_mie_zero. exact Hmie. }
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false).
  { rewrite Hpriv. reflexivity. }
  unfold scalar_bare_rvc_ram_fetch_ok in Hchecks.
  rewrite <- Hpriv in Hchecks.
  destruct (scalar_exact_board_rvc_matched_round_from_either_bare_fetch
      initial_ram disk sectors sys h s n insn body rd Hinv Hwait Hnone Hpriv
      Hencoding Hbare Hlegal Hchecks)
    as (final & trace & Hsource & Hrun & Hobserved & Hclock & Hinv'
      & Hram' & Hcontrols & _).
  set (h' := scalar_bare_rvc_ram_next (sys_ram sys) h body rd).
  set (sys' := scalar_source_board_tick (scalar_source_board h' sys (sys_ram sys))).
  assert (Hfields : hart_pc h' = bv_add_Z (hart_pc h) 2 /\
      hart_wait h' = hart_wait h /\ hart_priv h' = hart_priv h /\
      csr_pmp (hart_csr h') = csr_pmp (hart_csr h) /\
      csr_mie (hart_csr h') = csr_mie (hart_csr h)).
  { pose proof (scalar_bare_rvc_ram_next_fields (sys_ram sys) h body rd) as Hfields0.
    cbv zeta in Hfields0. exact Hfields0. }
  destruct Hfields as (Hpc & Hwait' & Hpriv' & Hpmp & Hmie').
  assert (Hready' : mixed_integer_source_ready h').
  { unfold mixed_integer_source_ready. refine (conj _ (conj _ (conj _ _))).
    - rewrite Hwait'. exact Hwait.
    - rewrite Hpriv'. exact Hpriv.
    - rewrite Hmie'. exact Hmie.
    - rewrite Hpmp. exact Hlegal. }
  assert (Hram_sys : sys_ram sys' = sys_ram sys) by reflexivity.
  assert (Hmem_sys : mixed_linear_memory sys' = mixed_linear_memory sys) by reflexivity.
  exists h', sys', final, trace.
  split; [exact Hpc|]. split; [exact Hpmp|]. split; [exact Hready'|].
  split; [exact Hram_sys|]. split; [exact Hmem_sys|]. split.
  - constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
  - change (sail_macro_step (sail_scalar_physical_effects mixed_linear_board)
      n false (fun _ => true) s (mixed_linear_memory sys)
      false final (mixed_linear_memory sys') trace).
    rewrite Hmem_sys. exact Hrun.
Qed.

Theorem scalar_exact_board_mixed_linear_round_dispatch
    (Hrvc : scalar_exact_board_mixed_rvc_linear_provider)
    (Hupper : mixed_upper_round_provider initial_ram disk sectors) :
  @linear_round_provider FO initial_ram disk sectors
    mixed_integer_step mixed_linear_advance mixed_linear_ready
    mixed_linear_head mixed_linear_input.
Proof.
  unfold linear_round_provider.
  intros sys h s n x Hinv Hready Hhead.
  destruct x as [insn body rd|kind uimm rd].
  - simpl in Hhead. destruct Hhead as [Hencoding Hchecks].
    destruct (Hrvc sys h s n insn body rd Hinv Hready Hencoding Hchecks)
      as (h' & sys' & final & trace & Hpc & Hpmp & Hready' & Hram'
        & Hmemory' & Htyped & Hrun).
    exists h', sys', final, trace,
      (mkHartMacroObservation HRetired
        [ram_read_txn (sys_ram sys) RFetch (hart_pc h, W2)]).
    split; [exact Hpc|]. split; [exact Hpmp|]. split; [exact Hready'|].
    split; [exact Hram'|]. split; [exact Hmemory'|]. split; [exact Htyped|].
    exact Hrun.
  - simpl in Hhead. destruct Hhead as (Halign & Hword & Hrange & Hpmp).
    destruct (Hupper sys h s n kind uimm rd Hinv Hready Halign Hword Hrange Hpmp)
      as (h' & sys' & final & trace & Hpc & Hpmp' & Hready' & Hinv'
        & Hram' & Hmemory' & Hsource & Hrun & Hobserved & Hclock & Hcontrols).
    exists h', sys', final, trace,
      (mkHartMacroObservation HRetired (fetch32_txns (sys_ram sys) (hart_pc h))).
    split; [exact Hpc|]. split; [exact Hpmp'|]. split; [exact Hready'|].
    split; [exact Hram'|]. split; [exact Hmemory'|]. split.
    + constructor; [exact Hsource|exact Hobserved|exact Hclock|exact Hinv'|exact Hcontrols].
    + change (sail_macro_step (sail_scalar_physical_effects mixed_linear_board)
        n false (fun _ => true) s (mixed_linear_memory sys)
        false final (mixed_linear_memory sys') trace).
      change (mixed_linear_memory sys' = mixed_linear_memory sys) in Hmemory'.
      rewrite Hmemory'. exact Hrun.
Qed.
End MixedProviders.
