(** * Source W1 load fault at the exact upper SIG aperture address *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition sig_upper_edge : paddr := Z_to_bv 64 0x0C000020.

(** At the first physical byte past the SIG aperture, a one-byte load is
    denied by PMA. The one-byte source access follows the aligned chunk path,
    and faults on that chunk after its successful translation. *)
Theorem scalar_exact_board_translated_sig_upper_edge_w1_load_fault_source
    h va walk tlb' :
  translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h)
    AccLoad va walk (TransOk sig_upper_edge tlb') ->
  load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) []
    (hart_tlb h) va W1 walk (LoadFault ExcLoadAccessFault va tlb').
Proof.
  intro Htranslate.
  assert (Halign : is_aligned va W1 = true).
  { unfold is_aligned, width_bytes_Z, width_bytes. rewrite Z.mod_1_r. reflexivity. }
  assert (Hpma : pma_check_access cfg sig_upper_edge W1 AccLoad false false = None).
  { unfold pma_check_access, cfg, board, sig_upper_edge.
    vm_compute. reflexivity. }
  unfold load_scalar_using. rewrite Halign. cbn [split_access_chunks split_chunks_aux max_aligned_width width_bytes].
  apply LoadChunks_Fault with (exc := ExcLoadAccessFault) (fva := va).
  eapply LoadChunk_PmpPmaFault with (pa := sig_upper_edge) (tlb' := tlb').
  - exact Htranslate.
  - right. exact Hpma.
Qed.
