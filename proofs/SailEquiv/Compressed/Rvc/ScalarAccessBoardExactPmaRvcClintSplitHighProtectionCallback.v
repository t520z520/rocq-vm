(** Adapter from the exact-board split CLINT body to the generic observed RVC-FP load-fault callback. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaTranslatedW8LoadAccessFaultBody PCBridge ClockBridge FenceEquiv Sv39EquivTlbFill ClintEquiv_Profile HartStateEquiv ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPmaTranslationReflect PmpEquiv Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighAnyProtectionFaultBody.
Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Definition scalar_exact_board_clint_split_w8_load_fault_shape
    (walk_low walk_high : list BusTxn) (txns : list BusTxn) : Prop :=
  exists reads_low, txns = (walk_low ++ reads_low) ++ walk_high.

Theorem scalar_exact_board_clint_split_w8_high_protection_fault_callback
    h sys va pa_low pa_high second walk_low walk_high tlb1 ic1 tlb_mid tlb' :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := tlb1 in
  let eff := effective_priv cs priv AccLoad in
  let fault_va := fst second in
  is_aligned va W8 = false ->
  translation_active cs eff = true ->
  scalar_virtual_ranges true va W8 = [(va, 4%nat); second] ->
  translate_addr_direct cfg cs tlb priv AccLoad va walk_low (TransOk pa_low tlb_mid) ->
  scalar_uniform_width pa_low 4%nat = W4 ->
  scalar_clint_window pa_low 4 ->
  ~ scalar_clint_native_register_rejected pa_low W4 ->
  pmp_check (csr_pmp cs) eff pa_low W4 AccLoad = true ->
  translate_addr_direct cfg cs tlb_mid priv AccLoad fault_va walk_high (TransOk pa_high tlb') ->
  scalar_exact_board_translated_high_load_any_protection_denied cs priv pa_high ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board)) walk_high (sys_ram sys) (sys_ram sys) ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      scalar_exact_board_clint_split_w8_load_fault_shape walk_low walk_high data_txns /\
      scalar_address_exception ExcLoadAccessFault exception /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8 data_txns
        (LoadFault ExcLoadAccessFault fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run (sail_scalar_physical_effects board)
        (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) t_read.
Proof.
  intros cs priv tlb eff fault_va Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Hreject Haccept
    Hsrc_high Hdeny Hram_low Hram_high Hroute_low Hroute_high Hpaging Hsatp Hlegal entry
    postfetch ai Hentry Hcache Hcontrols Hclint Hmhartid.
  set (h_read := set_icache (set_tlb h tlb1) ic1).
  assert (Hbody : scalar_exact_board_translated_w8_load_access_fault_body
      sys h_read va fault_va tlb'
      (fun data devices => exists v,
        data = walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high /\
        devices = [(BusLoad pa_low W4 RData, BusOk v)] )).
  { eapply scalar_exact_board_clint_translated_first_load_high_any_protection_fault_body;
      eauto. }
  unfold scalar_exact_board_translated_w8_load_access_fault_body in Hbody.
  assert (Hentry_rel : R_hart h_read entry).
  { unfold h_read, postfetch in *. exact Hentry. }
  specialize (Hbody entry Hentry_rel Hcache Hmhartid Hclint Hcontrols).
  destruct Hbody as (body & data_txns & devices & t_read & Hmatchdata & Hrun & Hload
    & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  destruct Hmatchdata as (v & Hdata & Hdevices).
  exists body, tlb', (ST.E_Load_Access_Fault tt), data_txns, t_read.
  split.
  { unfold scalar_exact_board_clint_split_w8_load_fault_shape.
    exists [(BusLoad pa_low W4 RData, BusOk v)].
    rewrite Hdata. rewrite <- app_assoc. reflexivity. }
  split; [constructor|].
  split; [exact Hload|].
  split; [exact Hbus|].
  split.
  { change (R_hart (set_tlb h_read tlb') body). exact Hrelated. }
  split; [exact Hcache'|].
  split; [exact Hframe|].
  change (sail_run (sail_scalar_physical_effects board)
    (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
    (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
    (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault_va, sail_pc body)))
    (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) t_read).
  exact Hrun.
Qed.
