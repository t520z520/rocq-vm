(** * Successful generated AMO.D execution with concrete scalar board RAM *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun
  SailPhysicalBus SailScalarPhysicalBus AmoEquivRam ScalarAccessAmoExecute
  ScalarAccessBoardAmoRamRead ScalarAccessBoardAmoRamCommit.

Open Scope Z_scope.

(** The generated physical operations use the translated address. RAM
    after the walk supplies the old value and receives the source AMO
    result. The ordered trace passes through the actual generated body. *)
Theorem scalar_sail_execute_board_amo_d_from_runs
    bcfg op aq rl rs1 rs2 rd ai va pa pbmt info pre_priv post_priv
    (source : word64) s s_info s_address s_translated s_written mem_initial mem
    ti ta tp ttranslate trsrc trd tpost tpma tpmp twritable treadable :
  let handle := sail_scalar_physical_effects bcfg in
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  let eff_priv := ST.AccessInfo_eff_privilege ai in
  let old := sail_amo_old_word (sail_main_ram mem) pa W8 in
  let data := eval_amo AW8 op old source in
  let final_mem := mkSailPhysicalMemory (sail_boot_rom mem)
    (mem_write_bytes (sail_main_ram mem) pa (word_to_le_bytes W8 data)) in
  Sail.is_aligned_vaddr va 8 = true ->
  Sail.is_aligned_paddr (ST.Physaddr pa) 8 = true ->
  range_contains (vb_ram_base bcfg) (vb_ram_size bcfg) pa W8 = true ->
  sail_run handle (Sail.default_access_info access)
    (s, mem_initial) ai (s_info, mem_initial) ti ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai 8)
    (s_info, mem_initial) (ST.Ext_DataAddr_OK va) (s_address, mem_initial) ta ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s_address, mem_initial) pre_priv (s_address, mem_initial) tp ->
  sail_run handle (Sail.translateAddr va access eff_priv)
    (s_address, mem_initial) (Values.Ok (ST.Physaddr pa, pbmt, tt))
    (s_translated, mem) ttranslate ->
  sail_run handle
    (Sail.check_pma_with_pmp_priority access pbmt eff_priv (ST.Physaddr pa) 8 true)
    (s_translated, mem) (Values.Ok info) (s_translated, mem) tpma ->
  Sail.split_misaligned (ST.Physaddr pa) 8
    (ST.Phys_Mem_Access_Info_granule_size_exp info)
    (ST.Phys_Mem_Access_Info_splittable info) = ST.returnM (1, 8) ->
  sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 8 access eff_priv)
    (s_translated, mem) None (s_translated, mem) tpmp ->
  sail_run handle (Sail.within_mmio_writable (ST.Physaddr pa) 8)
    (s_translated, mem) false (s_translated, mem) twritable ->
  sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) 8)
    (s_translated, mem) false (s_translated, mem) treadable ->
  sail_run handle (Sail.rX_bits (ST.Regidx rs2))
    (s_translated, mem) source (s_translated, mem) trsrc ->
  sail_run handle (Sail.wX_bits (ST.Regidx rd) old)
    (s_translated, final_mem) tt (s_written, final_mem) trd ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s_written, final_mem) post_priv (s_written, final_mem) tpost ->
  exists tea tread twrite,
    sail_run handle
      (Sail.execute_AMO sop aq rl (ST.Regidx rs2) (ST.Regidx rs1) 8 (ST.Regidx rd))
      (s, mem_initial) Sail.RETIRE_SUCCESS (s_written, final_mem)
      (ti ++ ta ++ tp ++ ttranslate ++ tea ++ tread ++ trsrc ++ twrite ++ trd ++ tpost)%list.
Proof.
  intros handle sop access eff_priv old data final_mem Hv Halign Hrange Hinfo
    Haddr Hpriv Htranslate Hpma Hsplit Hpmp Hwriteable Hreadable Hsrc Hrd Hpost.
  assert (Hnoextra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None).
  { intros T e [regs memory]. reflexivity. }
  destruct (sail_board_amo_announce_then_read_w8 bcfg s_translated mem sop aq rl pa
    eff_priv pbmt info tpma tpmp twritable treadable Hnoextra Halign Hrange
    Hpma Hsplit Hpmp Hwriteable Hreadable) as (tea & tread & Hea & Hread).
  destruct (sail_board_amo_ram_commit_w8 bcfg s_translated mem sop aq rl
    eff_priv pbmt pa info tpma tpmp twritable data Hrange Hpma Hsplit Hpmp Hwriteable)
    as [twrite Hwrite].
  exists tea, tread, twrite.
  refine (scalar_sail_execute_amo_success handle Hnoextra op aq rl rs1 rs2 rd
    8 ai va (ST.Physaddr pa) pbmt pre_priv post_priv old source
    (s, mem_initial) (s_info, mem_initial) (s_address, mem_initial)
    (s_translated, mem) (s_translated, mem) (s_translated, mem)
    (s_translated, final_mem) (s_written, final_mem)
    ti ta tp ttranslate tea tread trsrc twrite trd tpost
    (or_intror eq_refl) Hv Hinfo Haddr Hpriv Htranslate Hea Hread Hsrc _ _ Hpost).
  - rewrite scalar_sail_amo_store_aw8. exact Hwrite.
  - rewrite scalar_sail_amo_return_aw8. exact Hrd.
Qed.
