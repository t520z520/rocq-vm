(** * Thread an accepted first CLINT store through the next page's generated effects *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus ClockBridge MemComposition ScalarAccessExecuteStore
  ScalarAccessVirtualWrite ScalarAccessTranslateWrite.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem sail_clint_translated_native_first_store_two_pages
    va pa (source : word64) ai pre translated written mem_pre mem_post final result
    tpage ttrans tea twrite tlater :
  let payload := scalar_store_payload W8 source in
  let low := scalar_virtual_store_piece 8 payload 0 4 in
  let high := scalar_virtual_store_piece 8 payload 4 4 in
  @Sail.split_on_page_boundary 64 va 8 = ST.returnM (4, 4) ->
  sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) true (pre, mem_pre) tpage ->
  sail_run handle (Sail.translateAddr (ST.Virtaddr va) (ST.Store ST.Data) (ST.AccessInfo_eff_privilege ai))
    (pre, mem_pre) (Values.Ok (ST.Physaddr pa, ST.PBMT_PMA, tt)) (translated, mem_post) ttrans ->
  sail_run handle (Sail.mem_write_ea (ST.Physaddr pa) 4 (ST.AccessInfo_eff_privilege ai)
    (ST.Store ST.Data) ST.PBMT_PMA false false false)
    (translated, mem_post) (Values.Ok tt) (translated, mem_post) tea ->
  sail_run handle (Sail.checked_mem_write (ST.Physaddr pa) 4 low
    (ST.Store ST.Data) ST.PBMT_PMA (ST.AccessInfo_eff_privilege ai) tt false false false)
    (translated, mem_post) (Values.Ok true) (written, mem_post) twrite ->
  sail_run handle
    (Sail.translate_and_write_value (ST.Virtaddr (@add_vec_int 64 va 4)) 4 high
      (ST.Store ST.Data) ai false false false)
    (written, mem_post) result final tlater ->
  exists trace,
    sail_run handle (Sail.vmem_write_addr (ST.Virtaddr va) 8 payload
      (ST.Store ST.Data) ai false false false)
      (pre, mem_pre) result final trace.
Proof.
  intros payload low high Hsplit Hpage Htranslate Hea Hwrite Hlater.
  pose proof (sail_translate_and_write_scalar_ram handle va pa 4 low ai ST.PBMT_PMA tt
    (pre, mem_pre) (translated, mem_post) (written, mem_post) ttrans tea twrite
    Htranslate Hea Hwrite) as Hfirst.
  assert (Hpriv : exists trace,
      sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
        (pre, mem_pre) (ST.register_lookup sail_priv_reg pre) (pre, mem_pre) trace).
  { eexists. econstructor; [reflexivity|constructor]. }
  destruct Hpriv as [tpriv Hpriv].
  eexists.
  eapply (sail_vmem_write_addr_two_fragments handle ltac:(intros T e [regs memory]; reflexivity)
    (ST.Virtaddr va) W8 ai 4 payload (pre, mem_pre) (written, mem_post) final
    (ST.register_lookup sail_priv_reg pre) result tpriv tpage (ttrans ++ tea ++ twrite) tlater).
  - split; reflexivity.
  - exact Hpriv.
  - apply MemComposition.memory_trigger_before_disabled.
  - reflexivity.
  - exact Hsplit.
  - exact Hpage.
  - exact Hfirst.
  - exact Hlater.
Qed.
