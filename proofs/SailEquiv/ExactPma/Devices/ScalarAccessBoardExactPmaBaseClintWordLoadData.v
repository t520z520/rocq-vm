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
  ScalarAccessBoardClintWordLoadRoute ScalarAccessBoardClintWordCheckedRead
  ScalarAccessBoardExactPmaCompressedClintWordLoadData.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_base_w4_clint_execute_load `{FloatOps}
    target sys h s rs rd (imm : mword 12) (signed : bool) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let addr := scalar_clint_word_address target in
  let data := scalar_clint_word_value target (sys_clint sys) in
  let device_value := zext64 data in
  let bytes := word_to_le_bytes W4 device_value in
  let value := if signed then le_bytes_to_sext64 W4 bytes else le_bytes_to_word64 bytes in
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
    sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) 4)
      (s, mem) (ST.Retire_Success tt) (sail_xwrite s rd value, mem) execute_trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va W4
      [txn] (LoadOk bytes (hart_tlb h)) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros cs priv eff va addr data device_value bytes value txn mem Haddr Hmachine Hhart Hstatus
    Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow.
  destruct (ScalarAccessBoardExactPmaCompressedClintWordLoadData.scalar_exact_board_bare_clint_word_virtual_read
    target sys h s rs imm Haddr Hmachine Hhart Hstatus Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow)
    as (t_info & t_addr & t_read & Hinfo & Haddress & Hread).
  assert (Hbytes : length bytes = width_bytes W4).
  { unfold bytes. apply length_word_to_le_bytes. }
  assert (Hpayload : Z_to_bv 32 (little_endian_to_bv 8 bytes) = data).
  { unfold bytes, word_to_le_bytes, device_value, zext64.
    rewrite bv_zero_extend_unsigned by lia.
    exact (Z_to_bv_little_endian_to_bv_to_little_endian 32 4 8 data ltac:(lia) eq_refl). }
  fold data in Hread. rewrite <- Hpayload in Hread.
  destruct (sail_scalar_load_write_destination board h s mem W4 signed bytes rd Hbytes
    ltac:(discriminate) (R_hart_xregs _ _ Hhart)) as (t_write & Hwrite & _).
  assert (Hexpl : sail_run handle
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) 4 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (Z_to_bv 32 (little_endian_to_bv 8 bytes))) (s, mem) (t_addr ++ t_read)).
  { eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddress.
    - exact Hread. }
  destruct (sail_execute_load_from_access_info handle imm (ST.Regidx rs) (ST.Regidx rd) (negb signed) W4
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
