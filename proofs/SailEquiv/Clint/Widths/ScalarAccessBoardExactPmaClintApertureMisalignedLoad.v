(** * Source fault and ordered transactions for misaligned loads at CLINT *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessPaging
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintSplitWindowSource
  ScalarAccessBoardExactPmaClintWindowWidthCases
  ScalarAccessBoardExactPmaClintApertureEdges
  ScalarAccessBoardExactPmaClintNarrowSplitFirstPmpLoadSource
  ScalarAccessBoardExactPmaClintW8LoadCasesSource
  ScalarAccessBoardExactPmaClintW8WordSplitRoute
  ScalarAccessBoardExactPmaClintW8FirstWordFaultSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardClintWordLoadRoute.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.

Inductive scalar_clint_aperture_misaligned_load_trace pa w cs priv sys :
    paddr -> list BusTxn -> Prop :=
| ScalarClintApertureLoadEdge :
    scalar_clint_aperture_edge_crossing pa (width_bytes_Z w) ->
    scalar_clint_aperture_misaligned_load_trace pa w cs priv sys pa []
| ScalarClintApertureLoadNarrow chunk txns :
    scalar_clint_window_narrow_split pa w chunk ->
    txns =
      (if pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad
       then [scalar_clint_window_load_fault_txn pa chunk] else []) ->
    scalar_clint_aperture_misaligned_load_trace pa w cs priv sys pa txns
| ScalarClintApertureLoadWordSplit fault txns :
    let allowed addr := pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) addr W4 AccLoad in
    w = W8 ->
    scalar_clint_window pa 8 ->
    scalar_uniform_width pa 8%nat = W4 ->
    ((allowed pa = false /\ fault = pa /\ txns = []) \/
     (allowed pa = true /\ scalar_clint_w8_first_word_fault pa /\
       fault = pa /\ txns = [scalar_clint_window_load_fault_txn pa W4]) \/
     (exists timer, pa = scalar_clint_w8_plus_four_load_addr (Some timer) /\
       allowed pa = true /\ fault = bv_add_Z pa 4 /\
       ((allowed (bv_add_Z pa 4) = false /\ txns =
         [scalar_clint_word_load_txn (scalar_clint_w8_timer_high_word timer) (sys_clint sys)]) \/
        (allowed (bv_add_Z pa 4) = true /\ txns =
         scalar_clint_w8_plus_four_load_txns (Some timer) (sys_clint sys))))) ->
    scalar_clint_aperture_misaligned_load_trace pa w cs priv sys fault txns.

Theorem scalar_exact_board_clint_aperture_misaligned_load_fault_trace pa w cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned pa w = false ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  exists fault txns,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      txns (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys /\
    scalar_clint_aperture_misaligned_load_trace pa w cs priv sys fault txns.
Proof.
  intros Hstart Hend Halign Hbare.
  destruct (scalar_clint_aperture_intersecting_data_pma pa w AccLoad Hstart Hend (or_introl eq_refl))
    as [[Hwindow _] | [Hedge Hpma]].
  - destruct (scalar_clint_window_misaligned_split_cases pa w Hwindow Halign)
      as [[chunk Hchunk] | [Hw [Hrange Hsplit]]].
    + destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad)
        eqn:Hallow.
      * destruct (scalar_exact_board_clint_split_window_source_load_fault pa w chunk cs priv tlb sys
          Hchunk Hbare Hallow) as [Hload Hbus].
        exists pa, [scalar_clint_window_load_fault_txn pa chunk].
        split; [exact Hload|]. split; [exact Hbus|].
        apply ScalarClintApertureLoadNarrow with (chunk := chunk); [exact Hchunk|now rewrite Hallow].
      * exists pa, []. split.
        -- exact (scalar_exact_board_clint_narrow_split_source_load_first_pmp_fault
             pa w chunk cs priv tlb Hchunk Hbare Hallow).
        -- split; [constructor|].
           apply ScalarClintApertureLoadNarrow with (chunk := chunk); [exact Hchunk|now rewrite Hallow].
    + subst w.
      destruct (scalar_exact_board_clint_w8_source_load_cases pa cs priv tlb sys
        Hrange Hsplit Hbare) as (fault & txns & Hload & Hbus & Htrace).
      exists fault, txns. split; [exact Hload|]. split; [exact Hbus|].
      now apply ScalarClintApertureLoadWordSplit.
  - exists pa, []. split.
    + unfold load_scalar_using. rewrite Halign.
      change (scalar_read_ranges translate_addr_direct cfg cs priv [] tlb
        (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) pa w)
        [] (LoadFault ExcLoadAccessFault pa tlb)).
      rewrite Hbare.
      eapply ScalarReadRangesPmaFault.
      * now apply TransDirect_Bare.
      * exact Hpma.
    + split; [constructor|now apply ScalarClintApertureLoadEdge].
Qed.

Theorem scalar_exact_board_clint_aperture_misaligned_load_fault pa w cs priv tlb sys :
  bv_unsigned pa < 0x020C0000 ->
  0x02000000 < bv_unsigned pa + width_bytes_Z w ->
  is_aligned pa w = false ->
  translation_active cs (effective_priv cs priv AccLoad) = false ->
  exists fault txns,
    load_scalar_using translate_addr_direct cfg cs priv [] tlb pa w
      txns (LoadFault ExcLoadAccessFault fault tlb) /\
    bus_txns_step (bus_route_step board (MasterHart 0)) txns sys sys.
Proof.
  intros Hstart Hend Halign Hbare.
  destruct (scalar_exact_board_clint_aperture_misaligned_load_fault_trace pa w cs priv tlb sys
    Hstart Hend Halign Hbare) as (fault & txns & Hload & Hbus & _).
  exists fault, txns. exact (conj Hload Hbus).
Qed.
