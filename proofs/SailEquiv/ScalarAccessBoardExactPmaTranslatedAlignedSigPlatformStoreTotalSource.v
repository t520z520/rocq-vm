(** * Source outcome for all translated aligned word writes to SIG +4 *)
From Stdlib Require Import List ZArith Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace RamChunks
  ScalarAccessExecuteStore ScalarAccessSourceBoardMacro ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaTranslatedAlignedSigPlatformStoreSource
  ScalarAccessBoardExactPmaTranslatedAlignedStorePmpDeniedSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition pa := scalar_board_sig_platform_write_pa_focused.

Theorem scalar_exact_board_translated_aligned_sig_platform_store_total_source
    va (source : word64) cs priv tlb tlb' walk sys :
  let payload := zext64 (scalar_store_payload W4 source) in
  let allowed := pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore in
  let update := if allowed then sail_sig_platform_write (sys_sig sys) payload else None in
  let outcome := match update with
    | Some _ => StoreOk [] tlb'
    | None => StoreFault ExcStoreAccessFault va [] tlb'
    end in
  let suffix := if allowed then
    [(BusStore pa W4 payload, match update with Some _ => BusOk (Z_to_bv 64 0) | None => BusFault end)]
    else [] in
  let post := match update with
    | Some sig => BuildSysState (sys_harts sys) (sys_rom sys) (sys_ram sys)
        (sys_clint sys) (sys_plic sys) (sys_uart sys) (sys_blk sys) sig
    | None => sys
    end in
  is_aligned va W4 = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  scalar_source_single_hart sys ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va W4
    (word_to_le_bytes W4 source) (walk ++ suffix) outcome /\
  bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys post /\
  board_mmio_trace board (walk ++ suffix) = suffix.
Proof.
  intros payload allowed update outcome suffix post Halign Htranslate Hwalk Hsingle.
  unfold outcome, suffix, post, update, allowed.
  destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccStore) pa W4 AccStore) eqn:Hallow.
  - exact (scalar_exact_board_translated_aligned_sig_platform_store_source
      va source cs priv tlb tlb' walk sys Halign Htranslate Hwalk Hsingle Hallow).
  - rewrite app_nil_r.
    exact (scalar_exact_board_translated_aligned_store_pmp_denied_source
      va pa W4 source cs priv tlb tlb' walk sys Halign Htranslate Hwalk Hsingle Hallow).
Qed.
