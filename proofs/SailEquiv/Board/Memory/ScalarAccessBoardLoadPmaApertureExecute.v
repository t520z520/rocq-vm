(** * Concrete generated LW body at a prepared related aperture state *)
From Stdlib Require Import List String ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv XRegBridge FenceEquiv
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessBoardBoundary
  ScalarAccessBoardInitialBare ScalarAccessBoardLoadPmaAperture ScalarAccessLoadState MemComposition.

Import ListNotations.
Open Scope Z_scope.
Local Open Scope string_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition rs : reg_id := Z_to_bv 5 1.
Local Definition rd : reg_id := Z_to_bv 5 2.
Local Definition imm : bv 12 := Z_to_bv 12 0.
Local Definition addr := scalar_sail_unrouted_mmio_pa.

Definition scalar_sail_unrouted_mmio_source_fixture : HartState :=
  write_xreg scalar_board_reset_hart rs addr.

Definition scalar_sail_unrouted_mmio_generated_fixture : ST.regstate :=
  sail_xwrite (scalar_board_reset_sail_state 0x80000000) rs addr.

Lemma scalar_sail_unrouted_mmio_fixture_related :
  R_hart scalar_sail_unrouted_mmio_source_fixture scalar_sail_unrouted_mmio_generated_fixture.
Proof.
  unfold scalar_sail_unrouted_mmio_source_fixture, scalar_sail_unrouted_mmio_generated_fixture.
  apply R_hart_write_xreg.
  exact (scalar_boundary_hart_related _ _ _
    (proj1 (scalar_board_reset_starts_at_bare_boundary 0x80000000 ∅ ∅ 0 ltac:(lia)))).
Qed.

Lemma scalar_sail_unrouted_mmio_fixture_decodes :
  decode32 (encode_load W4 true imm rs rd) = Some (I_Load W4 true rd rs (sext64 imm)).
Proof. apply vm_decode_load; discriminate. Qed.

Theorem scalar_sail_unrouted_mmio_source_fixture_load_traps :
  let h := scalar_sail_unrouted_mmio_source_fixture in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  load_scalar_using translate_addr_direct (board_to_platform_cfg board 0)
    (hart_csr h) (hart_priv h) (hart_sbuf h) (hart_tlb h)
    va W4 [] (LoadFault ExcLoadAccessFault va (hart_tlb h)).
Proof.
  intros h va.
  replace va with addr by (vm_compute; reflexivity).
  change (load_scalar_using translate_addr_direct (board_to_platform_cfg board 0)
    (hart_csr h) (hart_priv h) [] (hart_tlb h)
    addr W4 [] (LoadFault ExcLoadAccessFault addr (hart_tlb h))).
  apply scalar_sail_unrouted_mmio_source_load_fault. vm_compute. reflexivity.
Qed.

(** Execution performs the actual operand read, PMA and PMP checks, and
    device selection before the generated RAM fallback exits. *)
Theorem scalar_sail_unrouted_mmio_generated_execute_load_exits rom ram :
  run_sail 256 (sail_scalar_physical_effects board)
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false 4)
    (scalar_sail_unrouted_mmio_generated_fixture, mkSailPhysicalMemory rom ram) =
    inr (SailFailure "exit").
Proof. vm_compute. reflexivity. Qed.
