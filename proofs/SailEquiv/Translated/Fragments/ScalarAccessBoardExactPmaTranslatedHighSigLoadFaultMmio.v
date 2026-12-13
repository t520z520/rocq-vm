(** * Generated MMIO rejection at the SIG version register for a short non-word read *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus SailScalarPhysicalBus
  ScalarAccessBoardExactPmaTranslatedSigVersionLoadSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition pa : paddr := scalar_sig_version_load_pa.

Theorem scalar_exact_board_short_high_sig_load_fault_mmio len sys s :
  let n := Z.of_nat len in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  (1 <= len <= 7)%nat ->
  len <> 4%nat ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  exists tmmio tread,
    sail_run handle (Sail.within_mmio_readable (ST.Physaddr pa) n)
      (s, mem) true (s, mem) tmmio /\
    sail_run handle (Sail.mmio_read (ST.Load ST.Data) (ST.Physaddr pa) n)
      (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) tread.
Proof.
  intros n mem Hlen Hnot Hhart.
  assert (Hsig : Sail.within_sig (ST.Physaddr pa) n = ST.returnM true).
  { unfold n. clear - Hlen.
    destruct len as [|[|[|[|[|[|[|[|len]]]]]]]]; try lia; reflexivity. }
  assert (Hclint : exists trace, sail_run handle (Sail.within_clint (ST.Physaddr pa) n)
    (s, mem) false (s, mem) trace).
  { eexists. unfold Sail.within_clint.
    change (ST.not Sail.plat_have_clint) with false.
    eapply SailRunNext; [reflexivity|]. cbn beta iota zeta. rewrite Hhart.
    unfold n. clear - Hlen.
    destruct len as [|[|[|[|[|[|[|[|len]]]]]]]]; try lia; constructor. }
  assert (Hreject : sail_run handle (Sail.sig_load (ST.Load ST.Data) (ST.Physaddr pa) n)
    (s, mem) (Values.Err (ST.Physaddr pa, ST.E_Load_Access_Fault tt)) (s, mem) []).
  { unfold n. clear - Hlen Hnot.
    destruct len as [|[|[|[|[|[|[|[|len]]]]]]]]; try solve [lia]; constructor. }
  destruct Hclint as [tcl Hcl].
  exists (tcl ++ ([] ++ [])), (tcl ++ ([] ++ [])); split.
  - unfold Sail.within_mmio_readable, ST.Defs.or_boolM.
    change (Sail.get_config_rvfi tt) with false.
    eapply sail_run_bind with (v := false); [exact Hcl|].
    cbn beta iota zeta. rewrite Hsig.
    eapply sail_run_bind with (v := true); constructor.
  - unfold Sail.mmio_read.
    eapply sail_run_bind with (v := false); [exact Hcl|].
    cbn beta iota zeta. rewrite Hsig.
    eapply sail_run_bind with (v := true); [constructor|exact Hreject].
Qed.
