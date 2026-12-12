(** * Generated announcement of the first PMP denial in a misaligned SIG store *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  ClockBridge PCBridge
  ScalarAccessFaultAddress ScalarAccessOrdinaryTrapHandler
  ScalarAccessExecuteStore
  ScalarAccessBoardExactPmaTranslatedStoreFirstAnnounceFaultVirtual.

Import ListNotations.
Open Scope Z_scope.

(** This is the one-fragment virtual-write wrapper for a SIG PMP denial.
    The physical checker is supplied the concrete failed [mem_write_ea]
    announcement; the common checked helper assembles the actual generated
    [vmem_write_addr] run.  In particular, [fault] may be in either aligned
    W4 or byte-sized fragment of an unaligned W8 SIG access. *)
Theorem scalar_exact_board_sig_misaligned_store_pmp_fault_virtual
    (handle : effect_handler_on (ST.regstate * SailPhysicalMemory))
    (no_extra : forall T (e : ST.exception) st,
      handle T (SI.ExtraOutcome e) st = None)
    va pa fault (source : word64) ai pre translated memory paged first second
    tpriv tpaging ttranslate tannounce taddress ttrap :
  let width := width_bytes_Z W8 in
  let target := scalar_fault_address va pa fault in
  let context := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) target in
  Sail.match_memory_trigger_before (ST.register_lookup sail_priv_reg pre)
    (ST.TriggerStore (@existT Z
      (fun n => (mword 64 * mword (8 * n) * Z)%type) width
      (Sail.bits_of_virtaddr (ST.Virtaddr va), scalar_store_payload W8 source, width)))
      (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.plat_misaligned_exception (ST.Store ST.Data) false = None ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr va)) width =
    ST.returnM (first, second) ->
  (paged && (second >? 0))%bool = false ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (pre, memory) (ST.register_lookup sail_priv_reg pre) (pre, memory) tpriv ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, memory) paged (pre, memory) tpaging ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data)
    (ST.AccessInfo_eff_privilege ai)) (pre, memory)
    (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, memory) ttranslate ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) width
    (ST.AccessInfo_eff_privilege ai) (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, memory)
    (Values.Err (ST.Physaddr fault, ST.E_SAMO_Access_Fault tt)) (translated, memory) tannounce ->
  sail_run handle (Sail.exception_vaddr ai (ST.Virtaddr va)
    (ST.Physaddr pa) (ST.Physaddr fault)) (translated, memory) target (translated, memory) taddress ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) target ai)
    (translated, memory)
    (ST.Trap (ST.register_lookup sail_priv_reg translated, context, sail_pc translated))
    (translated, memory) ttrap ->
  exists trace,
    sail_run handle
      (Sail.vmem_write_addr (ST.Virtaddr va) width (scalar_store_payload W8 source)
        (ST.Store ST.Data) ai false false false)
      (pre, memory)
      (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
        context, sail_pc translated))) (translated, memory) trace.
Proof.
  intros width target context Hbefore Hmisaligned Hsplit Hsingle
    Hpriv Hpaging Htranslate Hannounce Haddress Htrap.
  eapply sail_vmem_write_addr_single_fragment_announce_fault with
      (first := first) (second := second)
      (tpriv := tpriv) (tpaging := tpaging) (ttranslate := ttranslate)
      (tannounce := tannounce) (taddress := taddress) (ttrap := ttrap);
    eassumption.
Qed.
