(** * A second-word SIG PMP denial reaches the exact source virtual byte fault *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedSigMisalignedStoreFaultSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).
Local Definition pa := scalar_board_sig_platform_write_pa_focused.
Local Definition high := bv_add_Z pa 4.

(** The PMP certificate is the two aligned W4 fragments of an unaligned W8
    platform write: the low word passes, and the high word is the first denial.
    The generic source replay then reports the matching virtual byte [va+4]. *)
Theorem scalar_exact_board_translated_sig_platform_split_store_second_pmp_source
    va (source : word64) cs priv tlb tlb' walk sys sys' :
  let eff := effective_priv cs priv AccStore in
  scalar_physical_checks cs eff AccStore pa (width_bytes W8) pma_mmio_attrs =
    [(pa, W4, true); (high, W4, false)] ->
  range_contains sail_sig_base sail_sig_size pa W8 = true ->
  is_aligned va W8 = false ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys' ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
    (word_to_le_bytes W8 source) walk
    (StoreFault ExcStoreAccessFault (bv_add_Z va 4) [] tlb') /\
  bus_txns_step bus walk sys sys' /\
  board_mmio_trace board [] = [].
Proof.
  intros eff Hchecks Hrange Hmisaligned Htranslation Hwalk.
  assert (Hdenied : scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (width_bytes W8) pma_mmio_attrs) = Some high).
  { rewrite Hchecks. reflexivity. }
  assert (Haddress : scalar_fault_address va pa high = bv_add_Z va 4).
  { assert (Hdelta : bv_unsigned (bv_add_Z pa 4) - bv_unsigned pa = 4).
    { unfold pa, scalar_board_sig_platform_write_pa_focused.
      vm_compute; lia. }
    unfold scalar_fault_address, high. now rewrite Hdelta. }
  assert (Hreject : scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa (width_bytes W8) pma_mmio_attrs) = None ->
      scalar_sig_native_store_target pa W4 = ScalarSigRejected).
  { intro Hnone. rewrite Hdenied in Hnone. discriminate. }
  pose proof (scalar_exact_board_translated_sig_misaligned_store_fault_source
    va pa W8 source cs priv tlb tlb' walk sys sys' Hmisaligned Hrange Hreject
    Htranslation Hwalk) as Hsource.
  destruct Hsource as (Hstore & Hroute & Hprojection).
  unfold eff in Hchecks.
  rewrite Hchecks in Hstore, Hprojection.
  cbn [scalar_first_denied] in Hstore, Hprojection.
  rewrite Haddress in Hstore.
  rewrite app_nil_r in Hstore.
  rewrite Hchecks in Hroute. cbn [scalar_first_denied] in Hroute.
  rewrite app_nil_r in Hroute.
  split; [exact Hstore|]. split; [exact Hroute|].
  exact Hprojection.
Qed.
