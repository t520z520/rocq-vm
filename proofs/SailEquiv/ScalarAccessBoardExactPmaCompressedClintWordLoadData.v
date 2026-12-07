(** * Bare aligned CLINT W4 load execution and source transaction *)
From Stdlib Require Import List ZArith Lia Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  SailBridge SailRun SailPostlude SailPhysicalBus SailScalarPhysicalBus
  HartStateEquiv IrqEquivTimerProfile XRegBridge BoardMmioTrace ClintEquiv_Profile
  ScalarMstatusModePreservation ScalarAccessPaging ScalarAccessPointerMask
  PmpEquiv Sv39EquivPmpScan ScalarAccessPmpScan SailScalarPhysicalBusEmbed
  ScalarAccessSetupPmm ScalarAccessBareTranslation ScalarAccessPmaRangeComposition
  ScalarAccessVirtualRead ScalarAccessVirtualEntry ScalarAccessExecuteLoad
  ScalarAccessLoadDestination ScalarAccessBoardExactPma ScalarAccessBoardExactPmaAddresses
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardClintWordCheckedRead.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Local Lemma scalar_exact_board_clint_word_pma target s mem :
  let pa := scalar_clint_word_address target in
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  forall priv, exists trace,
    sail_run handle
      (Sail.check_pma_with_pmp_priority (ST.Load ST.Data) ST.PBMT_PMA priv (ST.Physaddr pa) 4 false)
      (s, mem) (Values.Ok (ST.Build_Phys_Mem_Access_Info ST.CannotSplit 0)) (s, mem) trace.
Proof.
  intros pa Htable priv.
  assert (Hpma : pma_check_range cfg pa 4 AccLoad false false = Some pma_mmio_attrs).
  { destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  assert (Halign : Sail.is_aligned_paddr (ST.Physaddr pa) 4 = true).
  { destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  destruct (scalar_exact_board_data_pma_agrees_all_addresses 0x80000000 s false pa 4
    ltac:(lia) Htable ltac:(lia)) as (tpma & Hrun).
  change (pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config 0x80000000) 0)
    pa 4 AccLoad false false = Some pma_mmio_attrs) in Hpma.
  cbv beta iota zeta in Hrun. rewrite Hpma, Halign in Hrun.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hrun) as Hphysical.
  exists (tpma ++ []). unfold Sail.check_pma_with_pmp_priority.
  eapply sail_run_bind with (tr1 := tpma) (tr2 := []); [exact Hphysical|].
  constructor.
Qed.

Local Lemma scalar_exact_board_bare_clint_word_virtual_read `{FloatOps}
    target sys h s rs (imm : mword 12) :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
               ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  let pa := scalar_clint_word_address target in
  let value := scalar_clint_word_value target (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  bv_add (read_xreg h rs) (sext64 imm) = pa ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff pa W4 AccLoad = true ->
  exists info_trace address_trace read_trace,
    sail_run handle (Sail.default_access_info (ST.Load ST.Data))
      (s, mem) ai (s, mem) info_trace /\
    sail_run handle
      (Sail.get_transformed_data_addr (ST.Regidx rs) (Sail.sign_extend' 64 imm) (ST.Load ST.Data) ai 4)
      (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) address_trace /\
    sail_run handle (Sail.vmem_read_addr (ST.Virtaddr pa) 4 (ST.Load ST.Data) ai false false false)
      (s, mem) (Values.Ok value) (s, mem) read_trace.
Proof.
  intros cs eff ai pa value mem Hva Hmachine Hhart Hstatus Hpaging HS Hpmm Hhartid Hclint
    Htable Hlegal Hallow.
  destruct (sail_scalar_access_setup_from_pmm_profile board h s mem false W4 rs imm
    Hhart Hstatus Hpaging HS Hpmm) as (ti & ta & tactive & Hinfo & Haddress & Hactive).
  rewrite Hva in Haddress.
  assert (Hinact : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  change (sail_run handle (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) (translation_active cs eff) (s, mem) tactive) in Hactive.
  rewrite Hinact in Hactive.
  destruct (sail_scalar_translate_bare board cs eff pa (ST.Load ST.Data) s mem
    Hpaging Hinact eq_refl) as (ttranslation & Htranslate).
  destruct (scalar_exact_board_clint_word_pma target s mem Htable (pmp_sail_priv eff))
    as (tpma & Hpma).
  destruct (sail_scalar_pmp_scan_from_table_on_board board (sys_rom sys) cs s (sys_ram sys)
    pa 4 eff AccLoad (R_hart_pmp _ _ Hhart) Hlegal ltac:(unfold bv_modulus; lia))
    as (tpmp & Hpmp).
  change (sail_run handle (Sail.pmpCheck (ST.Physaddr pa) 4 (ST.Load ST.Data) (pmp_sail_priv eff))
    (s, mem) (scalar_pmp_result AccLoad (pmp_check (csr_pmp cs) eff pa W4 AccLoad))
    (s, mem) tpmp) in Hpmp.
  rewrite Hallow in Hpmp.
  destruct (sail_board_clint_word_translate_and_read_value 0x80000000 sys s target
    (pmp_sail_priv eff) ttranslation _ tpma tpmp Hhartid Hclint Htranslate Hpma Hpmp)
    as (tvalue & Hvalue).
  set (priv := ST.register_lookup (ST.R_Privilege ST.cur_privilege) s).
  assert (Hpriv : exists trace, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
      (s, mem) priv (s, mem) trace).
  { unfold priv. eexists. eapply SailRunNext; [reflexivity|constructor]. }
  destruct Hpriv as (tpriv & Hpriv).
  destruct (sail_vmem_read_addr_single_fragment handle
    ltac:(intros T e [regs physical]; reflexivity) (ST.Virtaddr pa) W4 ai (ST.Physaddr pa) value
    (s, mem) (s, mem) priv priv false 4 0 tpriv tactive (ttranslation ++ tvalue) tpriv Hpriv
    ltac:(unfold Sail.match_memory_trigger_before; rewrite sail_sdtrig_disabled; reflexivity)
    ltac:(reflexivity) ltac:(destruct target as [|compare high]; [|destruct compare, high]; reflexivity) ltac:(reflexivity) Hactive Hvalue Hpriv
    ltac:(unfold Sail.match_memory_trigger_after; rewrite sail_sdtrig_disabled; reflexivity))
    as (trace & Hread & _).
  exists ti, ta, trace. exact (conj Hinfo (conj Haddress Hread)).
Qed.

Theorem scalar_exact_board_w4_clint_execute_load `{FloatOps}
    target sys h s rs rd (imm : mword 12) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let addr := scalar_clint_word_address target in
  let data := scalar_clint_word_value target (sys_clint sys) in
  let device_value := zext64 data in
  let bytes := word_to_le_bytes W4 device_value in
  let value := le_bytes_to_sext64 W4 bytes in
  let txn := scalar_clint_word_load_txn target (sys_clint sys) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  va = addr ->
  eff = PrivM ->
  R_hart h s ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_paging_registers cs eff s ->
  @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa s))
    (MachineWord.N_to_word 1 1) = true ->
  scalar_pmm_disabled s eff ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  pmp_check (csr_pmp cs) eff addr W4 AccLoad = true ->
  exists execute_trace,
    sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false 4)
      (s, mem) (ST.Retire_Success tt) (sail_xwrite s rd value, mem) execute_trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va W4
      [txn] (LoadOk bytes (hart_tlb h)) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros cs priv eff va addr data device_value bytes value txn mem Haddr Hmachine Hhart Hstatus
    Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow.
  destruct (scalar_exact_board_bare_clint_word_virtual_read
    target sys h s rs imm Haddr Hmachine Hhart Hstatus Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow)
    as (t_info & t_addr & t_read & Hinfo & Haddress & Hread).
  assert (Hbytes : length bytes = width_bytes W4).
  { unfold bytes. apply length_word_to_le_bytes. }
  assert (Hpayload : Z_to_bv 32 (little_endian_to_bv 8 bytes) = data).
  { unfold bytes, word_to_le_bytes, device_value, zext64.
    rewrite bv_zero_extend_unsigned by lia.
    exact (Z_to_bv_little_endian_to_bv_to_little_endian 32 4 8 data ltac:(lia) eq_refl). }
  fold data in Hread. rewrite <- Hpayload in Hread.
  destruct (sail_scalar_load_write_destination board h s mem W4 true bytes rd Hbytes
    (fun _ => eq_refl) (R_hart_xregs _ _ Hhart)) as (t_write & Hwrite & _).
  assert (Hexpl : sail_run handle
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) 4 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (Z_to_bv 32 (little_endian_to_bv 8 bytes))) (s, mem) (t_addr ++ t_read)).
  { eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddress.
    - exact Hread. }
  destruct (sail_execute_load_from_access_info handle imm (ST.Regidx rs) (ST.Regidx rd) false W4
    (Z_to_bv 32 (little_endian_to_bv 8 bytes)) (s, mem) (s, mem) (sail_xwrite s rd value, mem)
    t_info (t_addr ++ t_read) t_write _ Hinfo Hexpl Hwrite) as (t_exec & Hexec & _).
  assert (Hbare : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  pose proof (TransDirect_Bare cfg cs (hart_tlb h) priv AccLoad addr Hbare) as Htranslate.
  assert (Hpma : pma_check_access cfg addr W4 AccLoad false false = Some pma_mmio_attrs).
  { destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  assert (Halign : is_aligned addr W4 = true).
  { unfold addr. destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  assert (Hsplit : split_access_chunks addr W4 = [(addr, W4)]).
  { unfold addr. destruct target as [|compare high]; [|destruct compare, high]; reflexivity. }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va W4
    [txn] (LoadOk bytes (hart_tlb h))).
  { rewrite Haddr. unfold load_scalar_using. rewrite Halign, andb_false_r, Hsplit.
    rewrite <- (app_nil_r [txn]), <- (app_nil_r bytes).
    eapply LoadChunks_Step with (txns1 := [txn]) (txns2 := [])
      (bs1 := bytes) (tlb1 := hart_tlb h) (res2 := LoadOk [] (hart_tlb h)).
    - eapply LoadChunk_IoOk with (txns := []) (pa := addr) (attrs := pma_mmio_attrs)
        (rdata := device_value).
      + exact Htranslate.
      + exact Hallow.
      + exact Hpma.
      + reflexivity.
      + reflexivity.
    - constructor. }
  destruct (scalar_sail_board_clint_word_read 0x80000000 sys s target Hhartid Hclint)
    as (_ & _ & Hroute & Hmmio).
  exists t_exec. split; [exact Hexec|]. split; [exact Hload|].
  split; [|exact Hmmio].
  econstructor; [exact Hroute|constructor].
Qed.
