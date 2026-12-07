(** * Actual WFI entry and idle at the exact-PMA board reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv PCBridge WfiEquiv_ActiveBody
  IrqEquivTimerProfile IrqEquivSelect IrqEquivUpdateFull ScalarAccessUpdateMip MacroSchedule SailBoardInputs
  BareFetch ICacheBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaAlignedFetch
  ScalarAccessBoardExactPmaWfiEntry ScalarAccessBoardExactPmaWfiIdle
  ScalarAccessBoardExactPmaWfiIdleReplay ScalarAccessSourceBoardMacro
  ScalarAccessWfiWakeDecision IrqEquivSourceMipBridge SailIrqUpdate BoundaryOutcomeAgreement
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessSampledNoIrq
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation Sv39EquivPmpScan.

From RocqVMProofs.SailEquiv Require SailPostlude.

From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaMixedReplay.

Import ListNotations.
Open Scope Z_scope.

(** When the reset instruction is WFI, the actual two-round execution
    enters WFI and then idles with the same RAM image and saved successor. *)
Theorem scalar_exact_board_reset_wfi_entry_then_idle `{FloatOps} ram disk sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  ram_word32 ram (hart_pc h) = wfi_base_word ->
  exists tlb ic s1 t1 t2,
    let h1 := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4 in
    let sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram) in
    let h2 := tick_waiting_hart h1 in
    let sys2 := scalar_source_board_tick (scalar_source_board h2 sys1 ram) in
    let s2 := tick_clock_state (sample_retirement_state (sail_mip_before_callback s1)) in
    ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
    ST.register_lookup ClockBridge.sail_priv_reg s = ST.Machine /\
    (exists trace, sail_run handle
      (Sail.dispatchInterrupt (ST.register_lookup ClockBridge.sail_priv_reg sampled))
      (sampled, mem) None (sampled, mem) trace) /\
    (exists fetched trace, sail_run handle (Sail.fetch tt)
      (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) trace) /\
    scalar_exact_board_wfi_idle_admissible (sail_board_macro_input 0x80000000 sys1 1 false) s1 mem /\
    sail_macro_step handle 0 false (fun _ => true) s mem true s1 mem t1 /\
    sail_macro_step handle 1 false (fun _ => true) s1 mem true s2 mem t2 /\
    sail_macro_observes_hart_outcome handle 0 false s mem true t1 HWfiEntered /\
    sail_macro_observes_hart_outcome handle 1 false s1 mem true t2 HWfiIdle /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys sys1 /\
    clos_refl_trans SysState (fun before after => sys_step board before EvSilent after) sys1 sys2 /\
    R_scalar_exact_board_boundary 0x80000000 sys1 h1 s1 /\
    R_scalar_exact_board_boundary 0x80000000 sys2 h2 s2 /\
    icache_byte_matches_ram (sys_ram sys1) (hart_icache h1) /\
    icache_byte_matches_ram (sys_ram sys2) (hart_icache h2) /\
    sail_nextpc s2 = bv_add_Z (hart_pc h) 4.
Proof.
  intros board cfg sys h s mem handle sampled Hraw.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hsize' : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  set (irq := sail_mip_before_callback s).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys 0 false h s mem
    Hrel HS (scalar_exact_boundary_devices _ _ _ _ Hboundary)
    (scalar_exact_boundary_software_mip _ _ _ _ Hboundary))
    as (irq_trace & Hirq & Hirq_hart & Hmip & Hmask).
  assert (HS_irq : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa irq))
    (MachineWord.N_to_word 1 1) = true).
  { unfold irq. now rewrite ScalarAccessUpdateMip.scalar_mip_update_lookup by reflexivity. }
  assert (Hnone : select_pending_interrupt (hart_csr h) (hart_priv h)
    (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None).
  { exact (scalar_board_reset_pending_interrupt_none 0x80000000 ram disk sectors). }
  pose proof (scalar_sampled_dispatch_none board h irq mem (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) Hirq_hart HS_irq Hmip Hmask Hnone) as Hdispatch.
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s 0 false Hboundary)
    as (_ & _ & _ & Hsample & Hcache & Hcontrols & _ & _).
  assert (Hpaging : hart_scalar_paging_profile h) by apply reset_hart_scalar_paging_profile.
  assert (Hsatp : hart_satp_mode_legal h) by apply reset_hart_satp_mode_legal.
  assert (Hpmp : sv39_pmp_addresses_legal (csr_pmp (hart_csr h))) by apply reset_hart_pmp_addresses_legal.
  pose proof (scalar_paging_registers_from_hart h sampled (hart_priv h)
    Hsample Hpaging Hsatp) as Htranslation_profile.
  assert (Hbare : translation_active (hart_csr h) (hart_priv h) = false) by reflexivity.
  destruct (sail_scalar_translate_bare board (hart_csr h) (hart_priv h) (hart_pc h)
      (ST.InstructionFetch tt) sampled mem Htranslation_profile Hbare eq_refl)
    as (t_translate & Htranslate).
  assert (Hword : bv_extract 0 2 (ram_word32 ram (hart_pc h)) = Z_to_bv 2 3).
  { rewrite Hraw. apply bv_eq. vm_compute. reflexivity. }
  assert (Hsource_translation : translate_addr_direct (board_to_platform_cfg board 0)
    (hart_csr h) (hart_tlb h) (hart_priv h) AccFetch (hart_pc h) [] (TransOk (hart_pc h) (hart_tlb h))).
  { apply TransDirect_Bare. exact Hbare. }
  assert (Hcoherent : icache_byte_matches_ram ram (hart_icache h)) by apply icache_byte_matches_ram_empty.
  destruct (scalar_exact_board_coherent_aligned_fetch32 0x80000000 h sampled sampled
    (sys_rom sys) ram (hart_pc h) (hart_tlb h) [] false false t_translate
    Hsize' Hsample Hcache Hsample Hcache (fun _ _ => eq_refl)
    (scalar_exact_board_sv39_pma _ _ Hcontrols) (scalar_exact_board_sv39_htif _ _ Hcontrols)
    Hpmp scalar_board_reset_pc_aligned Hword Hsource_translation ltac:(constructor)
    Htranslate (scalar_board_reset_pc_in_ram 0x80000000 Hsize) eq_refl Hcoherent
    ltac:(discriminate) ltac:(discriminate))
    as (_ & _ & _ & t_fetch & Hfetch & _).
  rewrite Hraw in Hfetch.
  assert (Hhalf : is_aligned (hart_pc h) W2 = true) by reflexivity.
  assert (Hfetch_actual : exists fetched trace, sail_run handle (Sail.fetch tt)
    (sampled, mem) (ST.F_Base wfi_base_word) (fetched, mem) trace).
  { exists sampled, t_fetch. exact Hfetch. }
  destruct (scalar_exact_board_wfi_entry_actual_sampled_fetch sys h s 0 Hboundary eq_refl Hnone
    (or_introl eq_refl) Hpaging Hsatp Hpmp Hcoherent Hhalf Hfetch_actual)
    as (txns & tlb & ic & s1 & t1 & _ & Hentry & Hobserve1 & Hsource1 & Hboundary1 & Hcache1).
  set (h1 := enter_wfi cfg (set_icache (set_tlb h tlb) ic) 4) in *.
  set (sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram)) in *.
  assert (Hwaiting : hart_wait h1 = true) by reflexivity.
  assert (Hquiet : pending_interrupts (hart_csr h1) (derive_irqs board sys1 0)
    (clint_mtime (sys_clint sys1)) = Z_to_bv 64 0).
  { unfold pending_interrupts. apply bv_eq. rewrite bv_and_unsigned.
    change (Z.land (bv_unsigned (get_mip (hart_csr h1) (derive_irqs board sys1 0)
      (clint_mtime (sys_clint sys1)))) 0 = 0). apply Z.land_0_r. }
  destruct (scalar_exact_board_wfi_idle_macro 0x80000000 sys1 h1 s1 1 Hboundary1 Hwaiting Hquiet)
    as (t2 & _ & Hidle & Hobserve2 & Hsource2 & Hboundary2).
  set (s2 := tick_clock_state (sample_retirement_state (sail_mip_before_callback s1))) in *.
  set (h2 := tick_waiting_hart h1) in *.
  set (sys2 := scalar_source_board_tick (scalar_source_board h2 sys1 ram)) in *.
  assert (Hidle_admissible :
    scalar_exact_board_wfi_idle_admissible (sail_board_macro_input 0x80000000 sys1 1 false) s1 mem).
  { destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys1 h1 s1 1 false Hboundary1)
      as (_ & Hinputs & Hmask1 & Hsample1 & _ & _ & _ & Hmisa1).
    set (sampled1 := sample_retirement_state (sail_mip_before_callback s1)) in *.
    assert (HS1 : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa sampled1))
      (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa1; reflexivity).
    assert (Hsample_inputs : source_sail_mip_boundary (hart_csr h1) (derive_irqs board sys1 0)
      (clint_mtime (sys_clint sys1)) sampled1).
    { apply scalar_sample_retirement_mip_boundary. exact Hinputs. }
    assert (Hsample_mask : six_irq_mask (sail_mip_raw sampled1)).
    { unfold sail_mip_raw, sampled1. now rewrite sample_retirement_lookup_other by reflexivity. }
    destruct (sail_wfi_should_wake_matches_pending reject_effects h1 sampled1
      (derive_irqs board sys1 0) (clint_mtime (sys_clint sys1)) Hsample1 HS1 Hsample_inputs Hsample_mask)
      as (probe & Hprobe).
    destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary1 Hwaiting) as (info & Hstate & _ & _).
    split; [reflexivity|]. split.
    - apply sail_board_samples_current_time. exact (scalar_exact_boundary_devices _ _ _ _ Hboundary1).
    - split; [now exists info|]. exists probe. rewrite Hquiet in Hprobe. exact Hprobe. }
  assert (Hactive : ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt)
    by exact (R_hart_active h s Hrel eq_refl).
  assert (Hpriv : ST.register_lookup ClockBridge.sail_priv_reg s = ST.Machine)
    by exact (R_hart_privilege h s Hrel).
  assert (Hcache2 : icache_byte_matches_ram (sys_ram sys2) (hart_icache h2)) by exact Hcache1.
  assert (Hnext : sail_nextpc s2 = bv_add_Z (hart_pc h) 4).
  { destruct (scalar_exact_boundary_wait _ _ _ _ Hboundary2
      ltac:(reflexivity)) as (info & _ & _ & Hsaved). exact Hsaved. }
  exists tlb, ic, s1, t1, t2. split; [exact Hactive|]. split; [exact Hpriv|].
  split; [exact Hdispatch|]. split; [exact Hfetch_actual|]. split; [exact Hidle_admissible|].
  split; [exact Hentry|]. split; [exact Hidle|]. split; [exact Hobserve1|].
  split; [exact Hobserve2|]. split; [exact Hsource1|]. split; [exact Hsource2|].
  exact (conj Hboundary1 (conj Hboundary2 (conj Hcache1 (conj Hcache2 Hnext)))).
Qed.

Definition scalar_exact_board_reset_wfi_image : RamState :=
  <[Z_to_bv 64 0x80000003 := Z_to_bv 8 0x10]>
    (<[Z_to_bv 64 0x80000002 := Z_to_bv 8 0x50]>
      (<[Z_to_bv 64 0x80000000 := Z_to_bv 8 0x73]> ∅)).

Lemma scalar_exact_board_reset_wfi_image_word :
  ram_word32 scalar_exact_board_reset_wfi_image (hart_pc scalar_board_reset_hart) = wfi_base_word.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

(** The concrete reset image admits both rounds of the mixed schedule. *)
Corollary scalar_exact_board_reset_wfi_has_mixed_schedule `{FloatOps} :
  let ram := scalar_exact_board_reset_wfi_image in
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram ∅ 0 in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  exists tlb ic s1 s2 t1 t2,
    let h1 := enter_wfi (board_to_platform_cfg board 0) (set_icache (set_tlb h tlb) ic) 4 in
    let sys1 := scalar_source_board_tick (scalar_source_board h1 sys ram) in
    sail_macro_schedule handle (scalar_exact_board_mixed_admissible ram ∅ 0) s mem
      [sail_board_macro_input 0x80000000 sys 0 false; sail_board_macro_input 0x80000000 sys1 1 false]
      [(true, s1, mem, t1); (true, s2, mem, t2)] s2 mem.
Proof.
  intros ram board sys h s mem handle.
  destruct (scalar_exact_board_reset_wfi_entry_then_idle ram ∅ 0 scalar_exact_board_reset_wfi_image_word)
    as (tlb & ic & s1 & t1 & t2 & Hactive & Hpriv & Hdispatch & Hfetch & Hadmissible_idle & Hentry & Hidle & _).
  exists tlb, ic, s1, (tick_clock_state (sample_retirement_state (sail_mip_before_callback s1))), t1, t2.
  intros h1 sys1.
  assert (Hadmit_entry : scalar_exact_board_wfi_entry_admissible
    (sail_board_macro_input 0x80000000 sys 0 false) s mem).
  { split; [reflexivity|]. split; [intros []; reflexivity|].
    exact (conj Hactive (conj (or_introl Hpriv) (conj Hdispatch Hfetch))). }
  assert (Hadmit_wait : scalar_exact_board_waiting_admissible
    (sail_board_macro_input 0x80000000 sys1 1 false) s1 mem).
  { destruct Hadmissible_idle as (Hexit & [Htick _] & Hwaiting & probe & Hprobe).
    split; [exact Hexit|]. split; [exact Htick|]. split; [exact Hwaiting|].
    exists false, probe. exact Hprobe. }
  econstructor.
  - unfold scalar_exact_board_mixed_admissible. tauto.
  - exact Hentry.
  - econstructor.
    + unfold scalar_exact_board_mixed_admissible. tauto.
    + exact Hidle.
    + constructor.
Qed.
