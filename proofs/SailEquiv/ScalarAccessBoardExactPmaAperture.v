(** * The exact board PMA traps scalar accesses to the unrouted UART *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv PCBridge
  SailPhysicalBus SailScalarPhysicalBus BoundaryOutcomeAgreement
  ScalarAccessBoardExactPma ScalarAccessBoardLoadPmaAperture
  ScalarAccessBoardLoadPmaApertureExecute ScalarAccessAlignedSource MemComposition.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition fixture :=
  scalar_configure_exact_board_pma 0x80000000 scalar_sail_unrouted_mmio_generated_fixture.
Local Definition lw :=
  Sail.execute_LOAD (Z_to_bv 12 0) (ST.Regidx (Z_to_bv 5 1))
    (ST.Regidx (Z_to_bv 5 2)) false 4.
Local Definition sw :=
  Sail.execute_STORE (Z_to_bv 12 0) (ST.Regidx (Z_to_bv 5 2))
    (ST.Regidx (Z_to_bv 5 1)) 4.

Lemma scalar_exact_board_unrouted_lw_fixture_related :
  R_hart scalar_sail_unrouted_mmio_source_fixture fixture.
Proof.
  apply scalar_configure_exact_board_pma_preserves_architecture.
  exact scalar_sail_unrouted_mmio_fixture_related.
Qed.

Local Lemma scalar_exact_fixture_trap_run program mem outcome :
  let run := run_sail 256 (sail_scalar_physical_effects board) program (fixture, mem) in
  (match run with
   | inl (ST.Trap (ST.Machine, ctx, pc), _, _) => Some (pc, sail_exception_outcome ctx)
   | _ => None
   end) = Some (sail_pc fixture, outcome) ->
  (match run with
   | inl (_, final, _) => Some final
   | inr _ => None
   end) = Some (fixture, mem) ->
  exists ctx trace,
    sail_run (sail_scalar_physical_effects board) program
      (fixture, mem)
      (ST.Trap (ST.Machine, ctx, sail_pc fixture)) (fixture, mem) trace /\
    sail_exception_outcome ctx = outcome.
Proof.
  intros run Hobserved Hstate.
  destruct run as [[ [ result [final_regs final_mem]] trace] | error] eqn:Hrun;
    [|discriminate Hobserved].
  destruct result as [| | | | | [[priv ctx] pc] | | | | |]; try discriminate Hobserved.
  destruct priv; [discriminate Hobserved | discriminate Hobserved |
    discriminate Hobserved | discriminate Hobserved |].
  assert (Hpc : pc = sail_pc fixture).
  { exact (f_equal (fun v => match v with Some (p, _) => p | None => pc end) Hobserved). }
  assert (Houtcome : sail_exception_outcome ctx = outcome).
  { exact (f_equal (fun v => match v with Some (_, result) => result | None => outcome end)
      Hobserved). }
  unfold run in Hrun.
  assert (Hfinal : (final_regs, final_mem) = (fixture, mem)).
  { exact (f_equal (fun v => match v with Some final => final | None => (fixture, mem) end)
      Hstate). }
  exists ctx, trace. split; [|exact Houtcome].
  pose proof (run_sail_sound _ _ _ _ _ _ _ Hrun) as Hexec.
  now rewrite Hpc, Hfinal in Hexec.
Qed.

Theorem scalar_exact_board_unrouted_lw_traps rom ram :
  let mem := mkSailPhysicalMemory rom ram in
  exists ctx trace,
    sail_run (sail_scalar_physical_effects board) lw
      (fixture, mem)
      (ST.Trap (ST.Machine, ctx, sail_pc fixture)) (fixture, mem) trace /\
    sail_exception_outcome ctx =
      HTrap false (exception_code ExcLoadAccessFault) scalar_sail_unrouted_mmio_pa.
Proof.
  intro mem. apply scalar_exact_fixture_trap_run; subst mem; vm_compute; reflexivity.
Qed.

Theorem scalar_exact_board_unrouted_sw_traps rom ram :
  let mem := mkSailPhysicalMemory rom ram in
  exists ctx trace,
    sail_run (sail_scalar_physical_effects board) sw
      (fixture, mem)
      (ST.Trap (ST.Machine, ctx, sail_pc fixture)) (fixture, mem) trace /\
    sail_exception_outcome ctx =
      HTrap false (exception_code ExcStoreAccessFault) scalar_sail_unrouted_mmio_pa.
Proof.
  intro mem. apply scalar_exact_fixture_trap_run; subst mem; vm_compute; reflexivity.
Qed.

Theorem scalar_exact_board_unrouted_source_store_fault cs priv tlb sbuf bytes :
  let va := scalar_sail_unrouted_mmio_pa in
  translation_active cs (effective_priv cs priv AccStore) = false ->
  store_scalar_using translate_addr_direct (board_to_platform_cfg board 0)
    cs priv sbuf tlb va W4 bytes [] (StoreFault ExcStoreAccessFault va sbuf tlb).
Proof.
  intros va Hbare.
  assert (Halign : is_aligned va W4 = true) by reflexivity.
  unfold store_scalar_using. rewrite Halign, andb_false_r, split_access_chunks_aligned.
  - apply StoreChunks_Fault. eapply StoreChunk_PmpPmaFault.
    + exact (TransDirect_Bare _ _ _ _ _ _ Hbare).
    + right. vm_compute. reflexivity.
  - now apply ScalarAccessAlignedSource.scalar_aligned_remainder.
Qed.
