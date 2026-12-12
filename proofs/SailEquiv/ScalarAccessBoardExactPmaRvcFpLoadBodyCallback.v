(** Adapter from the generic translated-load fault body to the compressed FP
    load callback consumed by the source-driven FP trap replay. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessOrdinaryTrapHandler ScalarAccessBoardExactPmaTranslatedRangeLoadAccessFaultBody
  ScalarAccessDirectTranslationCache HartStateEquiv ClintEquiv_Profile PmpEquiv
  ScalarAccessBoardExactPmaTranslationReflect.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition handle := sail_scalar_physical_effects board.
Local Definition sail_tlb_reg := ST.R_vector_64_option_TLB_Entry ST.tlb.

Theorem scalar_exact_board_translated_fp_load_body_callback
    sys h va fault_va w tlb1 ic1 tlb_data (data_shape : list BusTxn -> Prop) :
  scalar_exact_board_translated_load_access_fault_body sys
    (set_icache (set_tlb h tlb1) ic1) va fault_va w tlb_data
    (fun data _ => data_shape data) ->
  forall entry,
    let postfetch := set_icache (set_tlb h tlb1) ic1 in
    let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
    let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
      ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
    R_hart postfetch entry ->
    R_scalar_direct_translation_cache tlb1 entry ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    R_clint_hart_zero (sys_clint sys) entry ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    exists body tlb2 exception data_txns devices t_read,
      data_shape data_txns /\
      board_mmio_trace board data_txns = devices /\
      scalar_address_exception ExcLoadAccessFault exception /\
      load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] tlb1 va w data_txns
        (LoadFault ExcLoadAccessFault fault_va tlb2) /\
      bus_txns_step bus data_txns sys sys /\
      R_hart (set_tlb postfetch tlb2) body /\
      R_scalar_direct_translation_cache tlb2 body /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r body = ST.register_lookup r entry) /\
      sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg body,
          scalar_address_exception_context exception fault_va, sail_pc body)))
        (body, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) t_read.
Proof.
  intros Hbody entry postfetch eff ai Hentry Hcache Hcontrols Hclint Hmhartid.
  assert (Hbody_entry : R_hart (set_icache (set_tlb h tlb1) ic1) entry).
  { exact Hentry. }
  specialize (Hbody entry Hbody_entry Hcache Hmhartid Hclint Hcontrols).
  destruct Hbody as (translated & data_txns & devices & tread & Hshape & Hread & Hload
    & Hbus & Hprojection & Hrelated & Hcache' & Hframe).
  exists translated, tlb_data, (ST.E_Load_Access_Fault tt), data_txns, devices, tread.
  split; [exact Hshape|].
  split; [exact Hprojection|].
  split; [constructor|].
  split; [exact Hload|].
  split; [exact Hbus|].
  split.
  - change (R_hart (set_tlb (set_icache (set_tlb h tlb1) ic1) tlb_data) translated).
    exact Hrelated.
  - split; [exact Hcache'|].
    split; [exact Hframe|].
    change (sail_run handle
        (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (entry, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
        (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
          scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault_va,
          sail_pc translated)))
        (translated, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) tread).
    (* The generic body records the same load-access-fault context, with a
       zero instruction offset. *)
    exact Hread.
Qed.
