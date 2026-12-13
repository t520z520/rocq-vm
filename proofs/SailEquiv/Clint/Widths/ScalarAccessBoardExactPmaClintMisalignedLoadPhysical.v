(** * Physical checked-read faults for the CLINT W8 misaligned split cases *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types Platform BitOps.
From RocqVM.Bus Require Import CLINT.
From RocqVM.ISA Require Import CSR Hart Sv39 PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardExactPmaClintApertureMisalignedLoad
  ScalarAccessBoardExactPma SailPhysicalBus SailScalarPhysicalBus ClintEquiv_Profile
  PmpEquiv Sv39EquivPmpScan HartStateEquiv SailRun
  ScalarAccessBoardExactPmaClintNarrowWindowSource
  ScalarAccessBoardExactPmaClintApertureEdges
  SailBridge ScalarAccessBoardExactPmaClintNarrowSplitFirstPmpLoadPhysical
  ScalarAccessBoardExactPmaClintSplitWindowPhysical
  ScalarAccessBoardExactPmaClintW8FirstPmpPhysical
  ScalarAccessBoardExactPmaClintW8FirstWordFaultPhysical
  ScalarAccessBoardExactPmaClintW8SecondPmpLoad
  ScalarAccessBoardExactPmaClintW8PlusFourLoadSource
  ScalarAccessBoardExactPmaClintW8PlusFourLoadFault PmpAddressPreservation.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Theorem scalar_exact_board_clint_misaligned_load_fault_physical
    pa cs priv (tlb : TlbState) sys s fault txns :
  scalar_clint_window pa 8 ->
  scalar_clint_aperture_misaligned_load_trace pa W8 cs priv sys fault txns ->
  ST.register_lookup (ST.R_bitvector_64 ST.mhartid) s = Z_to_bv 64 0 ->
  R_clint_hart_zero (sys_clint sys) s ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s =
    scalar_exact_board_pma_regions 0x80000000 ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  exists trace,
    sail_run handle
      (Sail.mem_read (ST.Load ST.Data) ST.PBMT_PMA
        (pmp_sail_priv (effective_priv cs priv AccLoad)) (ST.Physaddr pa) 8
        false false false)
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys))
      (Values.Err (ST.Physaddr fault, ST.E_Load_Access_Fault tt))
      (s, mkSailPhysicalMemory (sys_rom sys) (sys_ram sys)) trace.
Proof.
  intros Hwindow Htrace Hhart Hclint Hregions Hpmp Hlegal.
  (* The checked physical-read lemmas operate below address translation.
     Reuse them with a SATP-only Bare witness; the physical access privilege
     and PMP state are unaffected by writing SATP. *)
  set (bare := match csr_write cs PrivM (Z_to_bv 12 0x180) (Z_to_bv 64 0) with
    | Some cs' => cs'
    | None => cs
    end).
  assert (Hpmp_bare : R_pmp bare s).
  { destruct Hpmp. constructor; assumption. }
  assert (Hcsr_pmp_bare : csr_pmp bare = csr_pmp cs).
  { unfold bare. destruct (csr_write cs PrivM (Z_to_bv 12 0x180) (Z_to_bv 64 0))
      as [cs'|] eqn:Hwrite; [|reflexivity].
    unfold csr_write in Hwrite. cbn [Z_to_bv bv_unsigned] in Hwrite.
    inversion Hwrite. reflexivity. }
  assert (Hmstatus_bare : csr_mstatus bare = csr_mstatus cs).
  { unfold bare. destruct (csr_write cs PrivM (Z_to_bv 12 0x180) (Z_to_bv 64 0))
      as [cs'|] eqn:Hwrite; [|reflexivity].
    unfold csr_write in Hwrite. cbn [Z_to_bv bv_unsigned] in Hwrite.
    inversion Hwrite. reflexivity. }
  assert (Hlegal_bare : sv39_pmp_addresses_legal (csr_pmp bare)).
  { rewrite Hcsr_pmp_bare. exact Hlegal. }
  assert (Heff : effective_priv bare priv AccLoad = effective_priv cs priv AccLoad).
  { unfold effective_priv. rewrite Hmstatus_bare. reflexivity. }
  assert (Hbare : translation_active bare (effective_priv bare priv AccLoad) = false).
  { unfold translation_active. rewrite Heff. change (satp_mode (csr_satp bare)) with 0.
    rewrite andb_false_r. reflexivity. }
  assert (Hpmpcheck_bare : forall addr width,
      pmp_check (csr_pmp bare) (effective_priv bare priv AccLoad) addr width AccLoad =
      pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) addr width AccLoad).
  { intros. rewrite Hcsr_pmp_bare, Heff. reflexivity. }
  assert (Hwindow_bare : scalar_clint_window pa 8) by exact Hwindow.
  destruct Htrace as [Hedge | chunk source_txns Hnarrow Hsource_txns |
    fault' source_txns Hallowed Hword Hwindow8 Huniform Hcases].
  - exfalso. unfold scalar_clint_aperture_edge_crossing in Hedge.
    unfold scalar_clint_window in Hwindow.
    cbv [width_bytes_Z width_bytes] in Hedge. lia.
  - destruct (pmp_check (csr_pmp cs) (effective_priv cs priv AccLoad) pa chunk AccLoad)
      eqn:Hallow.
    + subst source_txns. rewrite <- (Hpmpcheck_bare pa chunk) in Hallow.
      destruct (scalar_exact_board_clint_split_window_checked_load_fault
        pa W8 chunk bare priv tlb sys s Hnarrow Hhart Hbare Hregions Hpmp_bare Hlegal_bare Hallow)
        as (tr & Hrun & _ & _).
      rewrite Heff in Hrun.
      simpl in Hrun. now exists tr.
    + subst source_txns. rewrite <- (Hpmpcheck_bare pa chunk) in Hallow.
      destruct (scalar_exact_board_clint_narrow_split_physical_load_first_pmp_fault
        pa W8 chunk bare priv tlb sys s Hnarrow Hbare Hregions Hpmp_bare Hlegal_bare Hallow)
        as (tr & Hrun & _). rewrite Heff in Hrun. simpl in Hrun. now exists tr.
  - cbn beta zeta in Hcases.
    destruct Hcases as [Hdeny_case | Hcases].
    + destruct Hdeny_case as [Hdeny [Hfault Htxns]].
      subst fault'. cbn beta in Hdeny. unfold Hallowed in Hdeny.
      rewrite <- (Hpmpcheck_bare pa W4) in Hdeny.
      destruct (scalar_exact_board_clint_w8_physical_load_first_pmp_fault
        pa bare priv tlb sys s Hwindow8 Huniform Hbare Hregions Hpmp_bare Hlegal_bare Hdeny)
        as (tr & Hrun & _). rewrite Heff in Hrun. now exists tr.
    + destruct Hcases as [Hfirst_case | Hcases].
      * destruct Hfirst_case as [Hallow [Hfirst_fault [Hfault Htxns]]].
        subst fault'.
        unfold Hallowed in Hallow.
        rewrite <- (Hpmpcheck_bare pa W4) in Hallow.
        destruct (scalar_exact_board_clint_w8_first_word_checked_load_fault
          pa bare priv tlb sys s Hfirst_fault Hhart Hbare Hregions Hpmp_bare Hlegal_bare Hallow)
          as (tr & Hrun & _). rewrite Heff in Hrun. now exists tr.
      * destruct Hcases as (timer & Hpa & Hallow & Hfault & Hremaining).
        destruct Hremaining as [[Hsecond_deny _] | [Hsecond_ok _]].
        -- subst fault'. subst pa.
           unfold Hallowed in Hallow, Hsecond_deny.
           rewrite <- (Hpmpcheck_bare (scalar_clint_w8_plus_four_load_addr (Some timer)) W4) in Hallow.
           rewrite <- (Hpmpcheck_bare (bv_add_Z (scalar_clint_w8_plus_four_load_addr (Some timer)) 4) W4) in Hsecond_deny.
           destruct (scalar_exact_board_clint_w8_plus_four_load_second_pmp_fault
             timer bare priv tlb sys s Hhart Hclint Hbare Hregions Hpmp_bare Hlegal_bare Hallow Hsecond_deny)
             as (tr & Hrun & _ & _). rewrite Heff in Hrun. now exists tr.
        -- subst fault'. subst pa.
           unfold Hallowed in Hallow, Hsecond_ok.
           rewrite <- (Hpmpcheck_bare (scalar_clint_w8_plus_four_load_addr (Some timer)) W4) in Hallow.
           rewrite <- (Hpmpcheck_bare (bv_add_Z (scalar_clint_w8_plus_four_load_addr (Some timer)) 4) W4) in Hsecond_ok.
           destruct (scalar_exact_board_clint_w8_plus_four_load_fault (Some timer)
             bare priv tlb sys s Hhart Hclint Hbare Hregions Hpmp_bare Hlegal_bare Hallow Hsecond_ok)
             as (tr & Hrun & _ & _). rewrite Heff in Hrun. now exists tr.
Qed.
