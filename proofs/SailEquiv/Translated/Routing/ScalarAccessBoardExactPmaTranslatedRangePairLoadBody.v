(** * Data body of a successful exact-board translated scalar load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus SailPostlude RamChunks
  ScalarAccessSetupPmm ScalarAccessPointerMask ScalarAccessDirectTranslationCache
  ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaTranslationReflect IrqEquivTimerProfile
  ClintEquiv_Profile BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_translated_range_pair_body
    (sys : SysState) (h : HartState) (w : AccessWidth) (imm : mword 12) (rs : reg_id) (tlb_data : TlbState)
    (result : list byte -> list BusTxn -> list BusTxn -> Prop) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  forall body,
    R_hart h body ->
    R_scalar_direct_translation_cache tlb body ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa body))
      (MachineWord.N_to_word 1 1) = true ->
    scalar_pmm_disabled body eff ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    exists translated bytes data_trace devices tinfo taddr tread,
      result bytes data_trace devices /\
      length bytes = width_bytes w /\
      sail_run handle (Sail.default_access_info (ST.Load ST.Data))
        (body, mem) ai (body, mem) tinfo /\
      sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs)
        (Sail.sign_extend' 64 imm) (ST.Load ST.Data) ai (width_bytes_Z w))
        (body, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr va)) (body, mem) taddr /\
      sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (body, mem) (Values.Ok (Z_to_bv (Z.to_N (8 * width_bytes_Z w)) (little_endian_to_bv 8 bytes))) (translated, mem) tread /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace (LoadOk bytes tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
      board_mmio_trace board data_trace = devices /\
      R_hart (set_tlb h tlb_data) translated /\
      R_scalar_direct_translation_cache tlb_data translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).
