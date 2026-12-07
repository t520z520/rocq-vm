(** * Exact CLINT timer data and writeback for a generated W8 LOAD *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface CLINT RAM.
From RocqVM.ISA Require Import Ast CSR Hart Decode FloatOps Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailRunDeterminism
  SailScalarPhysicalBus SailPhysicalBus HartStateEquiv ClintEquiv_Profile PCBridge
  XRegBridge TryStepSuccess ScalarAccessUpdateMip IrqEquivTimerProfile
  ScalarMstatusModePreservation ScalarAccessPaging ScalarAccessPointerMask PmpEquiv Sv39EquivPmpScan
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaTimerLoad
  ScalarAccessBoardBareMtimeLoadMacro ScalarAccessBoardMtimecmpFromFetch
  ScalarAccessBoardMtimecmpRead ScalarAccessBoardClintCheckedRead BoardMmioTrace
  ScalarAccessVirtualEntry ScalarAccessExecuteLoad ScalarAccessLoadDestination.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_w8_clint_timer_execute_load `{FloatOps}
    timer sys h s rs rd (imm : mword 12) :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let addr := scalar_board_clint_timer_address timer in
  let device_value := scalar_board_clint_timer_value timer (sys_clint sys) in
  let bytes := word_to_le_bytes W8 device_value in
  let value := le_bytes_to_sext64 W8 bytes in
  let txn := (BusLoad addr W8 RData, BusOk device_value) in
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
  pmp_check (csr_pmp cs) eff addr W8 AccLoad = true ->
  exists execute_trace,
    sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false 8)
      (s, mem) (ST.Retire_Success tt) (sail_xwrite s rd value, mem) execute_trace /\
    load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va W8
      [txn] (LoadOk bytes (hart_tlb h)) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) [txn] sys sys /\
    board_mmio_trace board [txn] = [txn].
Proof.
  intros cs priv eff va addr device_value bytes value txn mem Haddr Hmachine Hhart Hstatus
    Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow.
  destruct (ScalarAccessBoardExactPmaTimerLoad.scalar_exact_board_bare_timer_virtual_read
    timer sys h s rs imm Haddr Hmachine Hhart Hstatus Hpaging Hs Hpmm Hhartid Hclint Htable Hlegal Hallow)
    as (t_info & t_addr & t_read & Hinfo & Haddress & Hread).
  assert (Hbytes : length bytes = width_bytes W8).
  { unfold bytes. apply length_word_to_le_bytes. }
  assert (Hpayload : Z_to_bv 64 (little_endian_to_bv 8 bytes) = device_value).
  { unfold bytes, word_to_le_bytes. exact (Z_to_bv_little_endian_to_bv_to_little_endian
      64 8 8 device_value ltac:(lia) eq_refl). }
  fold device_value in Hread. rewrite <- Hpayload in Hread.
  destruct (sail_scalar_load_write_destination board h s mem W8 true bytes rd Hbytes
    (fun _ => eq_refl) (R_hart_xregs _ _ Hhart)) as (t_write & Hwrite & _).
  assert (Hexpl : sail_run handle
    (Sail.vmem_read_explicit (ST.Regidx rs) (Sail.sign_extend' 64 imm) 8 (ST.Load ST.Data)
      {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
         ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} false false false)
    (s, mem) (Values.Ok (Z_to_bv 64 (little_endian_to_bv 8 bytes))) (s, mem) (t_addr ++ t_read)).
  { eapply sail_vmem_read_explicit_success.
    - intros T e [regs physical]. reflexivity.
    - exact Haddress.
    - exact Hread. }
  destruct (sail_execute_load_from_access_info handle imm (ST.Regidx rs) (ST.Regidx rd) false W8
    (Z_to_bv 64 (little_endian_to_bv 8 bytes)) (s, mem) (s, mem) (sail_xwrite s rd value, mem)
    t_info (t_addr ++ t_read) t_write _ Hinfo Hexpl Hwrite) as (t_exec & Hexec & _).
  assert (Hbare : translation_active cs eff = false) by (rewrite Hmachine; reflexivity).
  pose proof (TransDirect_Bare cfg cs (hart_tlb h) priv AccLoad addr Hbare) as Htranslate.
  assert (Hpma : pma_check_access cfg addr W8 AccLoad false false = Some pma_mmio_attrs).
  { destruct timer; reflexivity. }
  assert (Hload : load_scalar_using translate_addr_direct cfg cs priv [] (hart_tlb h) va W8
    [txn] (LoadOk bytes (hart_tlb h))).
  { rewrite Haddr. destruct timer.
    - exact (scalar_bare_mtime_load_chunk translate_addr_direct cfg cs priv (hart_tlb h)
        (sys_clint sys) [] pma_mmio_attrs Htranslate Hallow Hpma eq_refl eq_refl).
    - exact (scalar_bare_mtimecmp0_load_chunk translate_addr_direct cfg cs priv (hart_tlb h)
        (sys_clint sys) [] pma_mmio_attrs Htranslate Hallow Hpma eq_refl eq_refl). }
  exists t_exec. refine (conj Hexec (conj Hload _)).
  destruct timer.
  - exact (scalar_sail_board_mtime_route_append 0x80000000 sys s [] Hhartid Hclint
      ltac:(constructor) ltac:(constructor)).
  - exact (scalar_sail_board_mtimecmp0_route_append 0x80000000 sys s [] Hhartid Hclint
      ltac:(constructor) ltac:(constructor)).
Qed.
