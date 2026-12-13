(** * Compressed-FP split load callback for a CLINT native-width rejection

This is the device-rejection specialization of the accepted-first W8 CLINT
walk theorem.  The first W4 access succeeds; the second W4 access raises a
native-register BusFault. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus FenceEquiv ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder
  ScalarAccessBoardExactPmaClintTranslatedAcceptedFirstLoadHighFaultFromWalk
  ScalarPagingProfilePreservation SatpModePreservation Sv39EquivPmpScan ClintEquiv_Profile
  ScalarAccessDirectTranslationCache ScalarAccessOrdinaryTrapHandler PmpEquiv HartStateEquiv ClockBridge PCBridge.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition ram_bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

(* The public adapter below keeps the faulting high access explicit in the
   trace; [pa_high] is substituted by callers through the supplied walk. *)
Definition scalar_exact_board_clint_split_w8_native_reject_data_shape
    (walk_low walk_high : list BusTxn) (pa_low pa_high : paddr)
    (txns : list BusTxn) : Prop :=
  exists v,
    txns = walk_low ++ (BusLoad pa_low W4 RData, BusOk v) ::
      walk_high ++ [scalar_clint_window_load_fault_txn pa_high W4].

Theorem scalar_exact_board_clint_split_w8_native_reject_fault_callback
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
  scalar_clint_window pa_high 4 ->
  scalar_clint_native_register_rejected pa_high W4 ->
  pmp_check (csr_pmp cs) eff pa_high W4 AccLoad = true ->
  bus_txns_step ram_bus walk_low (sys_ram sys) (sys_ram sys) ->
  bus_txns_step ram_bus walk_high (sys_ram sys) (sys_ram sys) ->
  bus_txns_step bus walk_low sys sys ->
  bus_txns_step bus walk_high sys sys ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    let postfetch := set_icache (set_tlb h tlb) ic1 in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns t_read,
      scalar_address_exception ExcLoadAccessFault exception /\
      scalar_exact_board_clint_split_w8_native_reject_data_shape
        walk_low walk_high pa_low pa_high data_txns /\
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
  intros cs priv tlb eff fault_va Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low
    Haccept Hallow_low Hsrc_high Hwindow_high Hreject Hallow_high Hram_low Hram_high
    Hroute_low Hroute_high Hpaging Hsatp Hlegal entry postfetch ai Hentry Hcache
    Hcontrols Hclint Hmhartid.
  destruct Hcontrols as [Hregions Hhtif Hukte Hsse Hpbmt].
  pose proof
    (scalar_exact_board_clint_translated_first_load_high_fault_from_walks
      postfetch sys entry va pa_low pa_high second walk_low walk_high tlb_mid tlb'
      Hmis Hactive Hplan Hsrc_low Hwidth_low Hwindow_low Haccept Hallow_low
      Hsrc_high Hwindow_high (fun _ => Hreject) Hram_low Hram_high Hroute_low Hroute_high
      Hentry Hcache Hpaging Hsatp Hmhartid Hclint Hregions Hhtif
      (fun _ => Hukte) Hsse Hpbmt Hlegal) as Hwalk_result.
  destruct Hwalk_result as
    (mid & high & ttrans_low & ttrans_high & trace & v & _ & _ & _ & _ &
      Hread & Hload & Hbus & Hhart & Hcache' & Hframe).
  exists high, tlb', (ST.E_Load_Access_Fault tt),
    (walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high ++
      [scalar_clint_window_load_fault_txn pa_high W4]), trace.
  split; [constructor|].
  assert (Hallow_high_post :
    pmp_check (csr_pmp (hart_csr postfetch))
      (effective_priv (hart_csr postfetch) (hart_priv postfetch) AccLoad)
      pa_high W4 AccLoad = true).
  { unfold postfetch. destruct h. exact Hallow_high. }
  rewrite Hallow_high_post in Hload, Hbus.
  change (load_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    (walk_low ++ (BusLoad pa_low W4 RData, BusOk v) :: walk_high ++
      [scalar_clint_window_load_fault_txn pa_high W4])
    (LoadFault ExcLoadAccessFault fault_va tlb')) in Hload.
  split.
  - exists v. reflexivity.
  - split; [exact Hload|].
    split; [exact Hbus|].
    split.
    + change (R_hart (set_tlb postfetch tlb') high). exact Hhart.
    + split; [exact Hcache'|].
      split; [exact Hframe|].
      change (sail_run (sail_scalar_physical_effects board)
        (Sail.vmem_read_addr (ST.Virtaddr va) 8 (ST.Load ST.Data) ai false false false)
        (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg high,
          scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault_va, sail_pc high)))
        (high, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace).
      exact Hread.
Qed.
