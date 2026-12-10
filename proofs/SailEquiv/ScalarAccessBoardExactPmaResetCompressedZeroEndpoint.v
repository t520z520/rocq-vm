(** * Cold-reset compressed zero trap fields in the source and Sail *)
From Stdlib Require Import ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR Hart FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus BoundaryOutcomeAgreement SeqMacroOutcome BoardMmioTrace ClockBridge PCBridge
  BareFetch ScalarAccessBoardInitialBare ScalarAccessBoardExactPma ScalarAccessBoardExactPmaBoundary
  ScalarAccessBoardExactPmaIllegal ScalarAccessBoardExactPmaResetIllegalEndpoint
  ScalarAccessBoardExactPmaResetCompressedZero.

Open Scope Z_scope.

Theorem scalar_exact_board_empty_ram_compressed_zero_trap_endpoint `{FloatOps}
    (disk : gmap Z byte) sectors :
  let board := sail_rva20s64_board_config 0x80000000 in
  let sys := scalar_board_reset_sys 0x80000000 empty_ram disk sectors in
  let h := scalar_board_reset_hart in
  let s := scalar_configure_exact_board_pma 0x80000000
    (scalar_board_reset_sail_state 0x80000000) in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  let handle := sail_scalar_physical_effects board in
  exists sys' hf final trace fetch_txns,
    sail_macro_step handle 0 false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle 0 false s mem false trace
      (HTrap false (exception_code ExcIllegalInstr) (Z_to_bv 64 0)) /\
    R_scalar_exact_board_boundary 0x80000000 sys' hf final /\
    sys_ram sys' = empty_ram /\ board_mmio_trace board fetch_txns = nil /\
    hart_priv hf = PrivM /\ ST.register_lookup (ST.R_Privilege ST.cur_privilege) final = ST.Machine /\
    hart_pc hf = Z_to_bv 64 0 /\ sail_pc final = Z_to_bv 64 0 /\
    csr_mepc (hart_csr hf) = Z_to_bv 64 0x80000000 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mepc) final = Z_to_bv 64 0x80000000 /\
    csr_mcause (hart_csr hf) = Z_to_bv 64 2 /\
    ST.register_lookup (ST.R_bitvector_64 ST.mcause) final = Z_to_bv 64 2 /\
    csr_mtval (hart_csr hf) = Z_to_bv 64 0 /\ ST.register_lookup (ST.R_bitvector_64 ST.mtval) final = Z_to_bv 64 0 /\
    csr_minstret (hart_csr hf) = csr_minstret (hart_csr h) /\
    ST.register_lookup sail_minstret_reg final = csr_minstret (hart_csr h).
Proof.
  intros board sys h s mem handle.
  assert (Hzero : ram_half empty_ram (hart_pc h) = scalar_exact_illegal_zero_half).
  { apply bv_eq. vm_compute. reflexivity. }
  destruct (scalar_exact_board_reset_compressed_zero_trap empty_ram disk sectors Hzero)
    as (sys' & hf & final & trace & txns & Hrun & _ & Hlabel & _ & (_ & _ & Hboundary)
      & Hempty & Hmemory & Hram & tlb & ic & Hstate).
  assert (Hstate' : hf = apply_trap (set_icache (set_tlb h tlb) ic) false
    (exception_code ExcIllegalInstr) (zext64 (BitOps.zext32 scalar_exact_illegal_zero_half))).
  { rewrite scalar_exact_illegal_zero_tval. exact Hstate. }
  pose proof (scalar_exact_board_reset_illegal_endpoint sys' hf final tlb ic
    (BitOps.zext32 scalar_exact_illegal_zero_half) Hstate' Hboundary) as Hfields.
  rewrite scalar_exact_illegal_zero_tval in Hfields.
  rewrite Hmemory in Hrun.
  exists sys', hf, final, trace, txns.
  exact (conj Hrun (conj Hlabel (conj Hboundary (conj Hram (conj Hempty Hfields))))).
Qed.
