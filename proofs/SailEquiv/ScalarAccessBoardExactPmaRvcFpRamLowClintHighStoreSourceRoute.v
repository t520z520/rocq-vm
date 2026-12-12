(** * Source replay for a compressed store split between RAM and CLINT *)
From Stdlib Require Import FunctionalExtensionality List ZArith.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Platform Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ICacheBoundary SailScalarPhysicalBus ScalarAccessFpLoadExecution
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreFaultSchedule
  ScalarAccessBoardExactPmaObservedRvcFpRamLowClintHighStoreSuccessSchedule.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).

Definition scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_case sys h : Prop :=
  hart_wait h = false /\
  select_pending_interrupt (hart_csr h) (hart_priv h) (derive_irqs board sys 0)
    (clint_mtime (sys_clint sys)) = None /\
  fp_enabled (hart_csr h) = true /\
  exists half fetch_txns tlb ic rs src (imm : bv 12),
    fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
    bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
        decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
        let va := bv_add (read_xreg h rs) (sext64 imm) in
        let w := scalar_fp_access_width Fp64 in
        let cs := hart_csr h in
        let priv := hart_priv h in
        let eff := effective_priv cs priv AccStore in
        is_aligned va w = false /\
        translation_active cs eff = true /\
        exists second pa_low pa_high walk_low walk_high tlb_mid tlb_data,
          let ram_after := mem_write_bytes (sys_ram sys) pa_low
            (firstn 4 (word_to_le_bytes W8 (read_freg h src))) in
          scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
          translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
          scalar_first_denied (scalar_physical_checks cs eff AccStore pa_low 4 pma_ram_attrs) = None /\
          sail_physical_byte_range (vb_ram_base board) (vb_ram_size board) pa_low 4 = true /\
          translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high (TransOk pa_high tlb_data) /\
          scalar_clint_window pa_high 4 /\
          bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
          bus_txns_step ram_bus walk_high ram_after ram_after /\
          (icache_byte_matches_ram (sys_ram sys) ic -> icache_byte_matches_ram ram_after ic).

Definition scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_case sys h.

Theorem scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_rvc_fp_ram_low_clint_high_store_source_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  pose proof (proj2 (proj2 (proj1 Hmachine))) as Hboundary.
  destruct (Hadmit sys h Hboundary eq_refl)
    as (Hwait & Hnone & Hfp & half & fetch_txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Halign & Hactive & second & pa_low
      & pa_high & walk_low & walk_high & tlb_mid & tlb_data & Hplan & Hlow
      & Hallow_low & Hrange_low & Hhigh & Hwindow & Hwalk_low & Hwalk_high & Hpreserve).
  set (cs := hart_csr h) in *.
  set (eff := effective_priv cs (hart_priv h) AccStore) in *.
  assert (Hdecision : Decision (scalar_clint_native_register_rejected pa_high W4))
    by (unfold scalar_clint_native_register_rejected; apply _).
  assert (Hroute :
    (pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true /\
     ~ scalar_clint_native_register_rejected pa_high W4) \/
    (pmp_check (csr_pmp cs) eff pa_high W4 AccStore = true ->
     scalar_clint_native_register_rejected pa_high W4)).
  { destruct (pmp_check (csr_pmp cs) eff pa_high W4 AccStore).
    - destruct Hdecision; [right | left]; auto.
    - right. discriminate. }
  destruct Hroute as [(Hallow_high & Haccept_high) | Hfault].
  - eapply (@scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_success_step SailFloatOps);
      [exact Hmachine | exact Hexit | | | exact Hrun].
    { apply functional_extensionality. exact Htick. }
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm, second, pa_low, pa_high,
      walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
  - eapply scalar_exact_board_source_rvc_fp_ram_low_clint_high_store_fault_step;
      [exact Hmachine | exact Hexit | exact Htick | | exact Hrun].
    split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfp|].
    exists half, fetch_txns, tlb, ic, rs, src, imm.
    split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
    split; [exact Halign|]. split; [exact Hactive|].
    exists second, pa_low, pa_high, walk_low, walk_high, tlb_mid, tlb_data.
    repeat (first [assumption | progress split]).
Qed.
