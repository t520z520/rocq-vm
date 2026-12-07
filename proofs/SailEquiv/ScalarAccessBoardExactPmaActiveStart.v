(** * An admitted base ALU round at the exact board reset *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Sv39 PMP Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge HartStateEquiv
  IrqEquivTimerProfile IrqEquivUpdateFull ScalarAccessUpdateMip MacroSchedule SailBoardInputs
  BareFetch ICacheBoundary DecodedBaseALU RvcBaseHalfwordFamilies
  ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect ScalarAccessBoardExactPmaAlignedFetch
  ScalarAccessBoardExactPmaActiveReplay ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBareTranslation ScalarAccessPaging ScalarAccessSampledNoIrq
  ScalarPagingProfilePreservation SatpModePreservation PmpAddressPreservation Sv39EquivPmpScan.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_base_alu_schedule_starts_at_reset `{FloatOps}
    ram disk sectors step_no (c : BaseALU) (rd : reg_id) :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  let i := sail_board_macro_input 0x80000000 sys step_no false in
  ram_word32 ram (hart_pc h) = encode_base_alu c rd ->
  exists final mem' trace,
    sail_macro_schedule handle scalar_exact_board_active_admissible s mem
      [i] [(false, final, mem', trace)] final mem'.
Proof.
  intros board sys h s mem handle i Hraw.
  assert (Hsize : 4 <= 0x80000000 <= 0x80000000) by lia.
  assert (Hsize' : 0 < 0x80000000 <= 0x80000000) by lia.
  pose proof (scalar_exact_board_boundary_from_reset 0x80000000 ram disk sectors Hsize) as Hboundary.
  change (R_scalar_exact_board_boundary 0x80000000 sys h s) in Hboundary.
  pose proof (scalar_exact_board_boundary_misa sys h s 0x80000000 Hboundary) as Hmisa.
  assert (HS : @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true) by (rewrite Hmisa; reflexivity).
  pose proof (scalar_exact_boundary_hart _ _ _ _ Hboundary) as Hrel.
  set (irq := sail_mip_before_callback s).
  set (sampled := sample_retirement_state irq).
  destruct (sail_scalar_update_mip_with_board_inputs 0x80000000 sys step_no false h s mem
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
  destruct (scalar_exact_board_sampled_fetch_inputs 0x80000000 sys h s step_no false Hboundary)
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
  { rewrite Hraw. apply encode_base_alu_low_two. }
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
  assert (Hadmissible : scalar_exact_board_base_alu_admissible i s mem).
  { split; [reflexivity|]. split; [intros []; reflexivity|]. split.
    - exact (R_hart_active h s Hrel eq_refl).
    - split; [exact Hdispatch|].
      exists c, rd, sampled, t_fetch. exact Hfetch. }
  assert (Hinitial : scalar_exact_board_fetch_fault_invariant ram disk sectors sys h s).
  { split; [apply rt_refl|]. split; [exact Hcoherent|exact Hboundary]. }
  destruct (scalar_exact_board_base_alu_round ram disk sectors i sys h s Hinitial Hadmissible)
    as (sys' & h' & final & trace & _ & Hrun & _).
  exists final, (mkSailPhysicalMemory (sys_rom sys') (sys_ram sys')), trace.
  econstructor; [now right|exact Hrun|constructor].
Qed.

Corollary scalar_exact_board_reset_addi_has_active_schedule `{FloatOps} :
  let ram : RamState := <[Z_to_bv 64 0x80000000 := Z_to_bv 8 0x13]> ∅ in
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 ram ∅ 0 in
  let s := scalar_configure_exact_board_pma 0x80000000 (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let i := sail_board_macro_input 0x80000000 sys 0 false in
  exists final mem' trace,
    sail_macro_schedule (sail_scalar_physical_effects board) scalar_exact_board_active_admissible s mem
      [i] [(false, final, mem', trace)] final mem'.
Proof.
  intros ram board sys s mem i.
  apply (scalar_exact_board_base_alu_schedule_starts_at_reset ram ∅ 0 0
    (BaseImm ST.ADDI (Z_to_bv 12 0) (Z_to_bv 5 0)) (Z_to_bv 5 0)).
  vm_compute. reflexivity.
Qed.
