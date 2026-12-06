(** * Successful generated AMO.W execution with concrete scalar board RAM *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus AmoEquivRam ScalarAccessAmoExecute
  AmoEquiv_Op ScalarAccessBoardAmoRamWord ScalarAccessBoardScWordPrepared.

Open Scope Z_scope.

(** The generated physical operations use the translated address. RAM
    after the walk supplies the old value and receives the source AMO
    result. The ordered trace passes through the actual generated body. *)
Theorem scalar_sail_execute_board_amo_w_from_runs
    bcfg op aq rl rs1 rs2 rd ai va pa pbmt info pre_priv post_priv
    (source : word64) s s_info s_address s_translated s_written mem_initial mem
    ti ta tp ttranslate trsrc trd tpost tpma tpmp twritable treadable :
  let handle := sail_scalar_physical_effects bcfg in
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  let eff_priv := ST.AccessInfo_eff_privilege ai in
  let old := sail_amo_old_word (sail_main_ram mem) pa W4 in
  let data := eval_amo AW4 op old source in
  let packed := bv_extract 0 32 data in
  let final_mem := mkSailPhysicalMemory (sail_boot_rom mem)
    (mem_write_bytes (sail_main_ram mem) pa (word_to_le_bytes W4 data)) in
  Sail.is_aligned_vaddr va 4 = true ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W4 = true ->
  sail_run handle (Sail.default_access_info access)
    (s, mem_initial) ai (s_info, mem_initial) ti ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai 4)
    (s_info, mem_initial) (ST.Ext_DataAddr_OK va) (s_address, mem_initial) ta ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s_address, mem_initial) pre_priv (s_address, mem_initial) tp ->
  sail_run handle (Sail.translateAddr va access eff_priv)
    (s_address, mem_initial) (Values.Ok (ST.Physaddr pa, pbmt, tt))
    (s_translated, mem) ttranslate ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access pbmt eff_priv (ST.Physaddr pa) 4 true)
    (s_translated, mem) (Values.Ok info) (s_translated, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 4
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 4) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 access eff_priv)
    (s_translated, mem) None (s_translated, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 4)
    (s_translated, mem) false (s_translated, mem) twritable ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 4)
    (s_translated, mem) false (s_translated, mem) treadable ->
  sail_run handle (Sail.rX_bits (ST.Regidx rs2))
    (s_translated, mem) source (s_translated, mem) trsrc ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) (vm_amo_return AW4 old))
    (s_translated, final_mem) tt (s_written, final_mem) trd ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s_written, final_mem) post_priv (s_written, final_mem) tpost ->
  exists tea tread twrite,
    sail_run handle
      (Sail.execute_AMO sop aq rl (ST.Regidx rs2) (ST.Regidx rs1) 4 (ST.Regidx rd))
      (s, mem_initial) Sail.RETIRE_SUCCESS (s_written, final_mem)
      (ti ++ ta ++ tp ++ ttranslate ++ tea ++ tread ++ trsrc ++ twrite ++ trd ++ tpost)%list.
Proof.
  intros handle sop access eff_priv old data packed final_mem Hv Halign Hrange Hinfo
    Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwriteable Hreadable Hsrc Hrd Hpost.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (sail_board_amo_announce_then_read_w4 bcfg s_translated mem sop aq rl pa
    eff_priv pbmt info tpma tpmp twritable treadable Hnoextra Halign Hrange
    Hpma Hsplit Hpmp Hwriteable Hreadable) as (tea & tread & Hea & Hread).
  destruct (sail_board_amo_ram_commit_w4 bcfg s_translated mem sop aq rl
    eff_priv pbmt pa info tpma tpmp twritable packed Hrange Hpma Hsplit Hpmp Hwriteable)
    as [twrite Hwrite].
  unfold packed in Hwrite.
  rewrite ScalarAccessBoardScWordPrepared.scalar_sc_word_source_bytes in Hwrite.
  exists tea, tread, twrite.
  refine (scalar_sail_execute_amo_success handle Hnoextra op aq rl rs1 rs2 rd
    4 ai va (ST.Physaddr pa) pbmt pre_priv post_priv (bv_extract 0 32 old) source
    (s, mem_initial) (s_info, mem_initial) (s_address, mem_initial)
    (s_translated, mem) (s_translated, mem) (s_translated, mem)
    (s_translated, final_mem) (s_written, final_mem)
    ti ta tp ttranslate tea tread trsrc twrite trd tpost
    (or_introl eq_refl) Hv Hinfo Haddr Hpriv Htranslate Hea Hread Hsrc _ _ Hpost).
  - change (sail_run handle
      (Sail.mem_write_value (ST.Physaddr pa) 4
        (@sail_amo_stored sop 32 (@Sail.trunc 64 32 old) (@Sail.trunc 64 32 source))
        eff_priv access pbmt (aq && rl) rl true)
      (s_translated, mem) (Values.Ok true) (s_translated, final_mem) twrite).
    unfold sop. rewrite scalar_sail_amo_store_aw4. exact Hwrite.
  - change (sail_run handle
      (Sail.wX_bits (ST.Regidx rd) (@Sail.sign_extend' 32 64 (@Sail.trunc 64 32 old)))
      (s_translated, final_mem) tt (s_written, final_mem) trd).
    rewrite scalar_sail_amo_return_aw4. exact Hrd.
Qed.
