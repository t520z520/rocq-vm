(** * Aligned scalar loads at the exact upper SIG edge, all widths *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions decidable.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import MemComposition.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition sig_upper_edge : paddr := Z_to_bv 64 0x0C000020.

(** At the exact first physical byte past the SIG aperture, each aligned
    scalar load width is denied by PMA. *)
Theorem scalar_exact_board_translated_sig_upper_edge_aligned_load_fault_source
    h va walk tlb' w :
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h)
    AccLoad va walk (TransOk sig_upper_edge tlb') ->
  is_aligned va w = true ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) []
    (hart_tlb h) va w walk (LoadFault ExcLoadAccessFault va tlb').
Proof.
  intros Htranslate Halign.
  assert (Hpma :
      pma_check_access cfg sig_upper_edge w AccLoad false false = None).
  { destruct w; unfold pma_check_access, cfg, board, sig_upper_edge;
    vm_compute; reflexivity. }
  assert (Hrem : Z.rem (bv_unsigned va) (width_bytes_Z w) = 0).
  { unfold is_aligned in Halign. apply bool_decide_eq_true_1 in Halign.
    rewrite Z.rem_mod_nonneg.
    - exact Halign.
    - pose proof (bv_unsigned_in_range 64 va). lia.
    - destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  unfold load_scalar_using.
  rewrite Halign, andb_false_r, (split_access_chunks_aligned va w Hrem).
  apply LoadChunks_Fault with (exc := ExcLoadAccessFault) (fva := va).
  eapply LoadChunk_PmpPmaFault with (pa := sig_upper_edge) (tlb' := tlb').
  - exact Htranslate.
  - right. exact Hpma.
Qed.
