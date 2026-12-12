(** * Compressed store replay from the source high-fragment fault classification *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailPhysicalBus MacroSchedule
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaSourceLabelledMatcherReplay
  ScalarAccessBoardExactPmaClintNarrowWindowSource ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaSourceRvcFpClintLowHighStoreFaultSchedule
  ScalarAccessBoardExactPmaRvcClintLowStoreHighClassification
  ScalarAccessBoardExactPmaRvcClintLowClassifiedHighStoreFaultFromWalk.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_case sys h : Prop :=
    hart_wait h = false /\
    select_pending_interrupt (hart_csr h) (hart_priv h)
      (derive_irqs board sys 0) (clint_mtime (sys_clint sys)) = None /\
    fp_enabled (hart_csr h) = true /\
    exists half fetch_txns tlb ic rs src (imm : bv 12),
      fetch_instr_direct cfg h fetch_txns (FetchOk 2 (zext32 half) (decode16 half) tlb ic) /\
      bus_txns_step ram_bus fetch_txns (sys_ram sys) (sys_ram sys) /\
      decode16 half = Some (I_FStore Fp64 rs src (sext64 imm)) /\
      let va := bv_add (read_xreg h rs) (sext64 imm) in
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      is_aligned va W8 = false /\
      translation_active cs eff = true /\
      exists second pa_low walk_low walk_high tlb_mid result,
        scalar_virtual_ranges true va W8 = [(va, 4%nat); second] /\
        translate_addr_direct cfg cs tlb priv AccStore va walk_low (TransOk pa_low tlb_mid) /\
        scalar_uniform_width pa_low 4%nat = W4 /\
        scalar_clint_window pa_low 4 /\
        ~ scalar_clint_native_register_rejected pa_low W4 /\
        pmp_check (csr_pmp cs) eff pa_low W4 AccStore = true /\
        translate_addr_direct cfg cs tlb_mid priv AccStore (fst second) walk_high result /\
        scalar_exact_board_high_store_word_fault cs eff result /\
        bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) /\
        bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys).

Definition scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_input i s mem : Prop :=
  input_exit_wait i = false /\ macro_ticks_once i /\
  forall sys h,
    R_scalar_exact_board_boundary 0x80000000 sys h s ->
    mem = board_memory sys ->
    scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_case sys h.

Lemma scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_addressed_case sys' h' s :
  R_scalar_exact_board_boundary 0x80000000 sys' h' s ->
  scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_case sys' h' ->
  scalar_exact_board_source_rvc_fp_clint_low_high_store_fault_case sys' h'.
Proof.
  intros Hboundary Hcase Hpaging Hsatp Hpmp.
  destruct Hcase
    as (Hwait & Hnone & Hfs & half & fetch_txns & tlb & ic & rs & src & imm
      & Hfetch & Hbus & Hdecode & Hmisaligned & Hactive & second & pa_low
      & walk_low & walk_high & tlb_mid & result & Hplan & Hlow & Hwidth
      & Hwindow & Haccept & Hallow_low & Hhigh & Hfault & Hwalk_low & Hwalk_high).
  split; [exact Hwait|]. split; [exact Hnone|]. split; [exact Hfs|].
  exists half, fetch_txns, tlb, ic, rs, src, imm,
    (match result with TransFault exc => exc | TransOk _ _ => ExcStoreAccessFault end),
    (fst second).
  split; [exact Hfetch|]. split; [exact Hbus|]. split; [exact Hdecode|].
  cbv zeta.
  intros entry Hentry Hcache Hcontrols Hclint Hmhartid.
  pose (postfetch := set_icache (set_tlb h' tlb) ic).
  pose proof (scalar_exact_boundary_single_hart _ _ _ _ Hboundary) as Hsingle.
  set (va := bv_add (read_xreg h' rs) (sext64 imm)) in *.
  set (value := read_freg h' src).
  destruct (scalar_exact_board_clint_low_classified_high_store_fault_from_walk
    postfetch sys' entry va pa_low second walk_low walk_high tlb_mid result value
    Hmisaligned Hactive Hplan Hlow Hwidth Hwindow Haccept Hallow_low Hhigh Hfault
    Hwalk_low Hwalk_high Hsingle Hentry Hclint Hcache Hpaging Hsatp Hcontrols Hmhartid Hpmp)
    as (fault_va & tlb_end & exception & body & tr & data_trace & Hkind
      & Haddr & Hwrite & Hstore & Hroute & Hrelated & Hbody_cache & Hbody_clint & Hframe).
  subst fault_va.
  exists body, tlb_end, exception, data_trace, tr.
  exact (conj Hkind (conj Hstore (conj Hroute
    (conj Hrelated (conj Hbody_cache (conj Hbody_clint (conj Hframe Hwrite))))))).
Qed.

Theorem scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_matcher initial_ram disk sectors :
  @scalar_exact_board_source_labelled_matcher SailFloatOps initial_ram disk sectors
    scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_input.
Proof.
  intros i sys h s waiting final final_mem trace Hmachine (Hexit & Htick & Hadmit) Hrun.
  pose proof (proj2 (proj2 (proj1 Hmachine))) as Hboundary.
  exact (scalar_exact_board_source_rvc_fp_clint_low_high_store_fault_step initial_ram disk sectors i sys h s waiting final final_mem trace
    Hmachine Hexit Htick
    (scalar_exact_board_classified_rvc_fp_clint_low_high_store_fault_addressed_case sys h s Hboundary (Hadmit sys h Hboundary eq_refl)) Hrun).
Qed.
