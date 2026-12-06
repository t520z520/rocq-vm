(** * Bare translation-and-read composition for an LR.W/LR.D access *)
From Stdlib Require Import List ZArith Lia.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus PmpEquiv ScalarAccessBoardLrPma
  ScalarAccessBoardLrCheckedRead ScalarAccessPaging ScalarAccessBareTranslation.

Import ListNotations.
Open Scope Z_scope.

(** [checked_mem_read] returns a unit metadata component for the chunk loop,
    while [mem_read] exposes only the word.  This is the LR-specific adapter:
    the access kind and both ordering flags remain unchanged. *)
Lemma sail_mem_read_from_checked_lr_w8 {S} (handle : effect_handler_on S)
    aq rl pa priv pbmt state value trace :
  sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true false)
    state (Values.Ok (value, tt)) state trace ->
  sail_run handle
    (Sail.mem_read (ST.LoadReserved (aq, rl, ST.Data)) pbmt priv
      (ST.Physaddr pa) 8 aq (aq && rl) true)
    state (Values.Ok value) state trace.
Proof.
  intro Hread.
  destruct aq, rl; cbn [andb] in *.
  all: replace trace with ((trace ++ []) ++ []) by now rewrite !app_nil_r.
  all: unfold Sail.mem_read, Sail.mem_read_priv_meta.
  all: cbn beta iota zeta.
  all: (eapply sail_run_bind with (tr1 := trace ++ []) (tr2 := []);
    [eapply sail_run_bind with (tr1 := trace) (tr2 := []);
      [exact Hread | constructor] | constructor]).
Qed.

(** Concrete RAM setup for the aligned W8 loop: the actual physical handler
    supplies the PMA/PMP/aperture decisions, and the board RAM read theorem
    supplies the aq/rl-tagged data event. *)
Theorem sail_board_lr_checked_read_ram_w8_from_runs `{FloatOps}
    bcfg s mem pa priv aq rl tpma tpmp tmmio :
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.check_pma_with_pmp_priority (ST.LoadReserved (aq, rl, ST.Data))
      ST.PBMT_PMA (pmp_sail_priv priv) (ST.Physaddr pa) 8 true)
    (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0))
    (s, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8 0 ST.CannotSplit = ST.returnM (1, 8) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.pmpCheck (ST.Physaddr pa) 8 (ST.LoadReserved (aq, rl, ST.Data))
      (pmp_sail_priv priv)) (s, mem) None (s, mem) tpmp ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    (s, mem) false (s, mem) tmmio ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W8 = true ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) trace.
Proof.
  intros Hnoextra Haligned Hpma Hsplit Hpmp Hmmio Hrange.
  destruct (scalar_sail_board_lr_read_ram_w8 bcfg s mem aq rl pa Hrange)
    as [tread Hread].
  eapply sail_checked_mem_read_lr_w8_from_runs with
    (tpma := tpma) (tpmp := tpmp) (tmmio := tmmio) (tread := tread).
  - exact Hnoextra.
  - exact Haligned.
  - exact Hpma.
  - exact Hsplit.
  - exact Hpmp.
  - exact Hmmio.
  - exact Hread.
Qed.

(** Compose a Bare identity translation with the actual checked LR read.  The
    caller supplies the generated PMA/PMP/split/aperture runs through the
    checked-read hypothesis; the data response is the byte-derived RAM word
    established by [scalar_sail_board_lr_read_ram_w8]. *)
Theorem sail_board_bare_lr_translate_and_read_value_w8
    (handle : effect_handler_on (ST.regstate * SailPhysicalMemory))
    cs priv s mem pa aq rl
    ttranslate tread :
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  sail_run handle
    (Sail.translateAddr (ST.Virtaddr pa)
      (ST.LoadReserved (aq, rl, ST.Data)) (pmp_sail_priv priv))
    (s, mem) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (s, mem)
    ttranslate ->
  sail_run handle
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) tread ->
  exists trace, sail_run handle
    (Sail.translate_and_read_value (ST.Virtaddr pa) 8
      (ST.LoadReserved (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |}
      aq (aq && rl) true)
    (s, mem)
    (Values.Ok (ST.Physaddr pa,
      scalar_sail_lr_ram_read_value (sail_main_ram mem) pa))
    (s, mem) (ttranslate ++ trace).
Proof.
  intros Hprofile Hbare Htranslate Hchecked.
  pose proof (sail_mem_read_from_checked_lr_w8 handle aq rl pa
    (pmp_sail_priv priv) ST.PBMT_PMA (s, mem)
    (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa) tread Hchecked)
    as Hread.
  exists (tread ++ []). unfold Sail.translate_and_read_value.
  eapply sail_run_bind with (tr1 := ttranslate) (tr2 := tread ++ []).
  - exact Htranslate.
  - cbn beta iota zeta. cbn [ST.AccessInfo_eff_privilege].
    eapply sail_run_bind with (tr1 := tread) (tr2 := []);
      [exact Hread | constructor].
Qed.

(** The Bare translation premise is discharged by the common source-profile
    theorem.  This form is convenient when the checked read was obtained from
    explicit concrete Sail PMA/PMP and MMIO runs. *)
Corollary sail_board_bare_lr_translate_and_read_value_w8_from_profile
    `{FloatOps} cfg cs priv s mem pa aq rl
    tread :
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  sail_run (sail_scalar_physical_effects cfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) tread ->
  exists trace, sail_run (sail_scalar_physical_effects cfg)
    (Sail.translate_and_read_value (ST.Virtaddr pa) 8
      (ST.LoadReserved (aq, rl, ST.Data))
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
         ST.AccessInfo_pmlen := 0;
         ST.AccessInfo_as_guest := false |}
      aq (aq && rl) true)
    (s, mem)
    (Values.Ok (ST.Physaddr pa,
      scalar_sail_lr_ram_read_value (sail_main_ram mem) pa))
    (s, mem) trace.
Proof.
  intros Hprofile Hbare Hchecked.
  destruct (scalar_sail_bare_lr_translation cfg cs priv s mem pa aq rl
    Hprofile Hbare) as [ttranslate Htranslate].
  destruct (sail_board_bare_lr_translate_and_read_value_w8
    (sail_scalar_physical_effects cfg) cs priv s mem pa aq rl ttranslate tread
    Hprofile Hbare Htranslate Hchecked) as [trace Hrun].
  exists (ttranslate ++ trace). exact Hrun.
Qed.
