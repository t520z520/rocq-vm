(** * Virtual-read fault constructor for translated misaligned CLINT loads *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PmpEquiv
  MemComposition SailPhysicalBus SailScalarPhysicalBus ScalarAccessFaultAddress
  ScalarAccessTrapHandler ScalarAccessVirtualRead ScalarAccessOrdinaryTrapHandler ClockBridge PCBridge
  ScalarAccessSourceGeometry
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTranslatedMmioProjection.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_translated_misaligned_clint_load_virtual_fault
    va pa fault fault_va (w : AccessWidth) ai pre translated mem tpage ttrans tfaultpage tread :
  let outcome := ST.Trap (ST.register_lookup sail_priv_reg translated,
    scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault_va, sail_pc translated) in
  scalar_fault_address va pa fault = fault_va ->
  Sail.access_is_gva ai = false ->
  scalar_virtual_ranges true va w = [(va, width_bytes w)] ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem) true (pre, mem) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Load ST.Data)
    (ST.AccessInfo_eff_privilege ai)) (pre, mem)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem) ttrans ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (translated, mem) true (translated, mem) tfaultpage ->
  sail_run handle
    (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai)
      (ST.Physaddr pa) (width_bytes_Z w) false false false)
    (translated, mem) (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
    (translated, mem) tread ->
  exists trace,
    sail_run handle
      (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
      (pre, mem) (Values.Err outcome) (translated, mem) trace.
Proof.
  intros outcome Hfault Hgva Hplan Hpage Htranslate Hfaultpage Hread.
  pose proof (sail_scalar_fault_address_paged handle ai va pa fault
    (translated, mem) tfaultpage Hfaultpage) as Haddress.
  rewrite Hfault in Haddress.
  assert (Hcontext : Sail.mem_exception_context (ST.E_Load_Access_Fault tt) fault_va ai =
      scalar_address_exception_context (ST.E_Load_Access_Fault tt) fault_va).
  { exact (scalar_fault_mem_context true false fault_va ai Hgva). }
  assert (Htrap : exists ttrap, sail_run handle
    (Sail.memory_exception (ST.E_Load_Access_Fault tt) fault_va ai)
    (translated, mem) outcome (translated, mem) ttrap).
  { unfold Sail.memory_exception, Sail.trap, outcome, sail_priv_reg, sail_pc.
    rewrite Hcontext. eexists. econstructor; [reflexivity|]. econstructor; [reflexivity|constructor]. }
  destruct Htrap as (ttrap & Htrap).
  pose proof (sail_translate_and_read_scalar_physical_fault handle va pa fault
    (width_bytes_Z w) ai ST.PBMT_PMA tt (ST.E_Load_Access_Fault tt) fault_va outcome
    (pre, mem) (translated, mem) (translated, mem) (translated, mem) (translated, mem)
    ttrans tread tfaultpage ttrap Htranslate Hread Haddress Htrap) as Htranslated_read.
  destruct (sail_scalar_virtual_ranges_agree va true w) as (first & second & Hsplit & Hpieces).
  assert (Hsingle : (true && (second >? 0))%bool = false).
  { rewrite Z.gtb_ltb. rewrite Hplan in Hpieces.
    destruct (true && (0 <? second))%bool; [discriminate Hpieces|reflexivity]. }
  set (reg := ST.R_Privilege ST.cur_privilege).
  set (current := ST.register_lookup reg pre).
  assert (Hpre : exists trace,
    sail_run handle (ST.Defs.read_reg reg) (pre, mem) current (pre, mem) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpre as (tpre & Hpre).
  exists (tpre ++ tpage ++ (ttrans ++ tread ++ tfaultpage ++ ttrap)).
  exact (sail_vmem_read_addr_single_fragment_fault handle
    ltac:(intros T e [regs ram']; reflexivity) (ST.Virtaddr va) w ai
    (pre, mem) (translated, mem) current true first second outcome tpre tpage
    (ttrans ++ tread ++ tfaultpage ++ ttrap)
    Hpre ltac:(apply MemComposition.memory_trigger_before_disabled) eq_refl
    Hsplit Hsingle Hpage Htranslated_read).
Qed.
