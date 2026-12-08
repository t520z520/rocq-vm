(** * Faulting data phase of an exact-board translated scalar load *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun PmpEquiv HartStateEquiv FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ClockBridge PCBridge ScalarAccessTrapHandler
  ScalarAccessDirectTranslationCache ScalarAccessBoardExactPmaTranslationReflect
  ClintEquiv_Profile BoardMmioTrace.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.

Definition scalar_exact_board_translated_load_access_fault_body
    (sys : SysState) (h : HartState) (va fault_va : vaddr) (w : AccessWidth) (tlb_data : TlbState)
    (matches : list BusTxn -> list BusTxn -> Prop) : Prop :=
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccLoad in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} in
  forall body,
    R_hart h body ->
    R_scalar_direct_translation_cache tlb body ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) body = Z_to_bv 64 0 ->
    R_clint_hart_zero (sys_clint sys) body ->
    scalar_exact_board_sv39_controls 0x80000000 body ->
    exists translated data_trace devices tread,
      matches data_trace devices /\
      sail_run handle (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
        (body, mem) (Values.Err (ST.Trap (ST.register_lookup sail_priv_reg translated,
          scalar_fault_context true false fault_va (Sail.zeros' 5), sail_pc translated)))
        (translated, mem) tread /\
      load_scalar_using translate_addr_direct cfg cs priv [] tlb va w data_trace
        (LoadFault ExcLoadAccessFault fault_va tlb_data) /\
      bus_txns_step (bus_route_step board (MasterHart 0)) data_trace sys sys /\
      board_mmio_trace board data_trace = devices /\
      R_hart (set_tlb h tlb_data) translated /\
      R_scalar_direct_translation_cache tlb_data translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).
