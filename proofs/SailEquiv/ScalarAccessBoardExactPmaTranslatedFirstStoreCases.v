(** * Select the first exact-board route of a translated two-fragment store *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry ScalarAccessAlignedVirtualLoad
  ScalarAccessBoardExactPmaTranslatedFirstStorePmaCases
  ScalarAccessBoardExactPmaClintTranslatedFirstStoreCases
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintAlignedRejectedDecoder.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition bus := bus_route_step board (MasterHart 0).

Theorem scalar_exact_board_translated_first_store_cases
    va pa w len second (source : word64) cs priv tlb tlb' walk sys sys_walk :
  let eff := effective_priv cs priv AccStore in
  let chunk := scalar_uniform_width pa len in
  let payload := le_bytes_to_word64 (firstn (width_bytes chunk) (firstn len (word_to_le_bytes w source))) in
  let rejected := (BusStore pa chunk payload, BusFault) in
  translation_active cs eff = true ->
  scalar_virtual_ranges true va w = [(va, len); second] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step bus walk sys sys_walk ->
  (exists fault suffix,
    (suffix = [] \/ (fault = va /\ suffix = [rejected])) /\
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step bus (walk ++ suffix) sys sys_walk) \/
  (pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some pma_ram_attrs /\
    (0x80000000 <= bv_unsigned pa /\ bv_unsigned pa + Z.of_nat len <= 0x100000000) /\
    scalar_first_denied (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs) = None) \/
  (w = W8 /\ len = 4%nat /\ bv_unsigned pa = 0x0200BFFC /\
    scalar_uniform_width pa len = W4 /\
    scalar_clint_window pa (Z.of_nat len) /\
    ~ scalar_clint_native_register_rejected pa W4 /\
    pmp_check (csr_pmp cs) eff pa W4 AccStore = true).
Proof.
  intros eff chunk payload rejected Hactive Hplan Htranslate Hwalk.
  assert (Hva : is_aligned va w = false).
  { destruct (is_aligned va w) eqn:Halign; [|reflexivity].
    rewrite (scalar_virtual_ranges_aligned va w true Halign) in Hplan. discriminate. }
  destruct (scalar_exact_board_translated_first_store_pma_cases
    cs priv tlb va w len second walk pa tlb' Hplan Htranslate)
    as [Hpma | [(_ & Hclint) | (Hpma & Hram)]].
  - left. exists va, []. rewrite app_nil_r. split; [now left|].
    split; [|exact Hwalk].
    unfold store_scalar_using. rewrite Hva.
    change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
      (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
      walk (StoreFault ExcStoreAccessFault va [] tlb')).
    rewrite Hactive, Hplan.
    eapply ScalarWriteRangesPmaFault; eassumption.
  - destruct (scalar_exact_board_clint_translated_first_store_cases
      va pa w len second source cs priv tlb tlb' walk sys sys_walk Hactive Hplan Htranslate Hclint Hwalk)
      as [Hfault | (Hw & Hlen & Hpa & Hwidth & Haccept & Hallow)].
    + now left.
    + right; right. exact (conj Hw (conj Hlen (conj Hpa (conj Hwidth (conj Hclint (conj Haccept Hallow)))))).
  - destruct (scalar_first_denied
      (scalar_physical_checks cs eff AccStore pa len pma_ram_attrs)) as [fault|] eqn:Hdeny.
    + left. exists (scalar_fault_address va pa fault), []. rewrite app_nil_r.
      split; [now left|]. split; [|exact Hwalk].
      unfold store_scalar_using. rewrite Hva.
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va w) (word_to_le_bytes w source)
        walk (StoreFault ExcStoreAccessFault (scalar_fault_address va pa fault) [] tlb')).
      rewrite Hactive, Hplan.
      eapply ScalarWriteRangesPmpFault with (pa := pa) (attrs := pma_ram_attrs).
      * exact Htranslate.
      * exact Hpma.
      * exact Hdeny.
    + right; left. exact (conj Hpma (conj Hram eq_refl)).
Qed.
