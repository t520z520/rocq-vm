(** * Ordered source transactions for a translated misaligned store hitting CLINT *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import BoardMmioTrace ScalarAccessSourceBoardMacro
  ScalarAccessBoardExactPmaTranslatedMmioProjection ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureEdges ScalarAccessBoardExactPmaClintWindowWidthCases
  ScalarAccessBoardExactPmaClintSplitWindowSource ScalarAccessBoardExactPmaClintNarrowSplitStoreClassify
  ScalarAccessBoardExactPmaClintTranslatedNarrowSplitStore ScalarAccessBoardExactPmaClintTranslatedW8SplitStore
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource ScalarAccessBoardExactPmaClintW8PlusFourStoreSource.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_clint_translated_misaligned_store_suffix
    (pa : paddr) (source : word64) (sys : SysState) : list BusTxn -> SysState -> Prop :=
| ScalarClintTranslatedMisalignedStoreNoDevice :
    scalar_clint_translated_misaligned_store_suffix pa source sys [] sys
| ScalarClintTranslatedMisalignedStoreRejected chunk :
    scalar_clint_window pa (width_bytes_Z chunk) ->
    scalar_clint_translated_misaligned_store_suffix pa source sys
      [scalar_clint_window_store_fault_txn pa chunk source] sys
| ScalarClintTranslatedMisalignedStoreTimerPrefix timer :
    pa = scalar_clint_w8_plus_four_load_addr (Some timer) ->
    scalar_clint_translated_misaligned_store_suffix pa source sys
      (scalar_clint_w8_plus_four_store_txns (Some timer) source)
      (scalar_clint_w8_plus_four_store_sys (Some timer) sys source).

Theorem scalar_exact_board_clint_translated_misaligned_store_from_ram_walk
    va pa w (source : word64) cs priv tlb tlb' walk sys :
  let eff := effective_priv cs priv AccStore in
  scalar_source_single_hart sys ->
  is_aligned va w = false ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)] ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  exists fault suffix sys',
    store_scalar_using translate_addr_direct cfg cs priv [] tlb va w (word_to_le_bytes w source)
      (walk ++ suffix) (StoreFault ExcStoreAccessFault fault [] tlb') /\
    bus_txns_step (bus_route_step board (MasterHart 0)) (walk ++ suffix) sys sys' /\
    scalar_clint_translated_misaligned_store_suffix pa source sys suffix sys' /\
    board_mmio_trace board (walk ++ suffix) = board_mmio_trace board suffix.
Proof.
  intros eff Hsingle Hva Hplan Htranslation Hwalk Hstart Hend.
  pose proof (scalar_exact_board_data_walk_routes cs priv tlb tlb' va pa AccStore walk sys
    Hsingle Htranslation Hwalk) as Hroute.
  pose proof (scalar_exact_board_translated_data_mmio_suffix cs priv tlb tlb' va pa AccStore
    walk) as Hprojection.
  assert (Hpa : is_aligned pa w = false).
  { rewrite (scalar_exact_board_translated_store_alignment_eq cs priv tlb va walk pa tlb' w Htranslation).
    exact Hva. }
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccStore Hstart Hend (or_intror eq_refl))
    as [[Hwindow _] | [Hedge Hpma]].
  - destruct (scalar_clint_window_misaligned_split_cases pa w Hwindow Hpa)
      as [[chunk Hchunk] | [-> [Hrange Hsplit]]].
    + destruct (scalar_clint_narrow_split_store_pmp_cases pa w chunk cs eff)
        as [Hallow | (denied & Hidx & Hdenied & Hbefore)].
      * destruct (scalar_exact_board_clint_translated_narrow_split_store_rejected
          va pa w chunk source cs priv tlb tlb' walk sys sys Hchunk Hva Hplan Htranslation Hroute Hallow)
          as [Hstore Hbus].
        exists va, [scalar_clint_window_store_fault_txn pa chunk source], sys.
        split; [exact Hstore|]. split; [exact Hbus|]. split.
        -- constructor. now apply (scalar_clint_window_split_first_range pa w).
        -- eapply Hprojection; eassumption.
      * exists (scalar_fault_address va pa (bv_add_Z pa (Z.of_nat denied * width_bytes_Z chunk))), [], sys.
        split.
        -- rewrite app_nil_r. exact (scalar_exact_board_clint_translated_narrow_split_store_pmp_denied
             va pa w chunk denied source cs priv tlb tlb' walk Hchunk Hidx Hva Hplan Htranslation Hbefore Hdenied).
        -- split; [now rewrite app_nil_r|]. split; [constructor|eapply Hprojection; eassumption].
    + destruct (pmp_check (csr_pmp cs) eff pa W4 AccStore) eqn:Hfirst.
      * destruct (pmp_check (csr_pmp cs) eff (bv_add_Z pa 4) W4 AccStore) eqn:Hsecond.
        -- destruct (scalar_clint_w8_word_split_route pa Hrange Hsplit)
             as (_ & [(timer & -> & _) | (Hreject & _)]).
           ++ set (target := Some timer).
              destruct (scalar_exact_board_clint_translated_w8_split_store_second_device_rejected
                target va source cs priv tlb tlb' walk sys sys Hva Hplan Htranslation Hroute Hfirst Hsecond)
                as [Hstore Hbus].
              eexists _, _, _. split; [exact Hstore|]. split; [exact Hbus|].
              split; [constructor; reflexivity|eapply Hprojection; eassumption].
           ++ destruct (scalar_exact_board_clint_translated_w8_split_store_first_device_rejected
                va pa source cs priv tlb tlb' walk sys sys Hreject Hva Hplan Htranslation Hroute Hfirst Hsecond)
                as [Hstore Hbus].
              eexists _, _, _. split; [exact Hstore|]. split; [exact Hbus|]. split.
              ** constructor. change (scalar_clint_window pa 4).
                 destruct Hrange; split; lia.
              ** eapply Hprojection; eassumption.
        -- exists (scalar_fault_address va pa (bv_add_Z pa 4)), [], sys.
           split.
           ++ rewrite app_nil_r.
              pose proof (scalar_exact_board_clint_translated_w8_split_store_pmp_denied
                va pa source cs priv tlb tlb' walk Hrange Hsplit Hva Hplan Htranslation (or_intror Hsecond)) as Hstore.
              cbv beta iota zeta in Hstore. fold eff in Hstore.
              now rewrite Hfirst in Hstore.
           ++ split; [now rewrite app_nil_r|]. split; [constructor|eapply Hprojection; eassumption].
      * exists (scalar_fault_address va pa pa), [], sys.
        split.
        -- rewrite app_nil_r.
           pose proof (scalar_exact_board_clint_translated_w8_split_store_pmp_denied
             va pa source cs priv tlb tlb' walk Hrange Hsplit Hva Hplan Htranslation (or_introl Hfirst)) as Hstore.
           cbv beta iota zeta in Hstore. fold eff in Hstore.
           now rewrite Hfirst in Hstore.
        -- split; [now rewrite app_nil_r|]. split; [constructor|eapply Hprojection; eassumption].
  - exists va, [], sys. split.
    + rewrite app_nil_r. unfold store_scalar_using. rewrite Hva.
      change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs eff) va w)
        (word_to_le_bytes w source) walk (StoreFault ExcStoreAccessFault va [] tlb')).
      rewrite Hplan.
      eapply ScalarWriteRangesPmaFault; [exact Htranslation|exact Hpma].
    + split; [now rewrite app_nil_r|]. split; [constructor|eapply Hprojection; eassumption].
Qed.

Theorem scalar_exact_board_clint_translated_misaligned_store_suffix_projects
    pa source sys suffix sys' :
  scalar_clint_translated_misaligned_store_suffix pa source sys suffix sys' ->
  board_mmio_trace board suffix = [] \/
  (exists chunk,
    board_mmio_trace board suffix =
      [(BusStore pa chunk (mmio_store_word chunk (le_bytes_to_word64 (word_to_le_bytes chunk source))),
        BusFault)]) \/
  (exists fault,
    board_mmio_trace board suffix =
      [(BusStore pa W4 (mmio_store_word W4 (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source)))),
        BusOk (Z_to_bv 64 0));
       (BusStore fault W4
        (mmio_store_word W4 (le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))))),
        BusFault)]).
Proof.
  destruct 1 as [|chunk Hrange|timer ->].
  - now left.
  - right; left. exists chunk. unfold scalar_clint_window_store_fault_txn.
    now apply scalar_exact_board_clint_singleton_store_projection.
  - right; right.
    exists (scalar_clint_w8_plus_four_fault_addr (Some timer)).
    unfold scalar_clint_w8_plus_four_store_txns, scalar_clint_w8_plus_four_store_prefix_txn,
      scalar_clint_w8_plus_four_store_fault_txn.
    set (first := (BusStore (scalar_clint_w8_plus_four_load_addr (Some timer)) W4
      (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source))), BusOk (Z_to_bv 64 0))).
    set (second := (BusStore (scalar_clint_w8_plus_four_fault_addr (Some timer)) W4
      (le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source)))), BusFault)).
    change (board_mmio_trace board ([first] ++ [second]) =
      [(BusStore (scalar_clint_w8_plus_four_load_addr (Some timer)) W4
        (mmio_store_word W4 (le_bytes_to_word64 (firstn 4 (word_to_le_bytes W8 source)))),
        BusOk (Z_to_bv 64 0));
       (BusStore (scalar_clint_w8_plus_four_fault_addr (Some timer)) W4
        (mmio_store_word W4 (le_bytes_to_word64 (firstn 4 (skipn 4 (word_to_le_bytes W8 source))))),
        BusFault)]).
    rewrite board_mmio_trace_app. unfold first, second.
    assert (Hfirst : scalar_clint_window
      (scalar_clint_w8_plus_four_load_addr (Some timer)) (width_bytes_Z W4)).
    { destruct timer; unfold scalar_clint_window; split; vm_compute; discriminate. }
    assert (Hsecond : scalar_clint_window
      (scalar_clint_w8_plus_four_fault_addr (Some timer)) (width_bytes_Z W4)).
    { destruct timer; unfold scalar_clint_window; split; vm_compute; discriminate. }
    rewrite !scalar_exact_board_clint_singleton_store_projection by assumption.
    reflexivity.
Qed.
