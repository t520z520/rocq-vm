(** * Transport the configured User fetch domain through actual MRET *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord TypeCasts.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailMacro SailPhysicalBus
  SailScalarPhysicalBus MacroSchedule PCBridge BareFetch IrqEquivTimerProfile
  HartStateEquiv PrivEquiv_MretSret TrapEquivProjection Sv39EquivPmpScan ScalarAccessPmpScan
  ScalarAccessPaging ScalarAccessBoardExactPma ScalarAccessExactBoardBareFetchSlot16Trace
  ScalarAccessExactBoardPmpCsrWithMretReplay ScalarAccessExactBoardMretEndpointFrame.

Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition handle := sail_scalar_physical_effects board.

Local Ltac solve_mret_fetch_register :=
  cbn [scalar_mret_preserved_user_fetch_registers
    scalar_mret_preserved_user_entry_registers List.app List.In]; tauto.

Lemma sail_mret_post_mstatus_preserves_sxl ms :
  Sail._get_Mstatus_SXL (mret_post_mstatus ms) = Sail._get_Mstatus_SXL ms.
Proof.
  assert (Hslice : forall w : word64, Sail._get_Mstatus_SXL w = bv_extract 34 2 w).
  { intro w. unfold Sail._get_Mstatus_SXL, subrange_vec_dec.
    rewrite autocast_refl. unfold to_word_idx.
    rewrite MachineWord.cast_idx_refl. reflexivity. }
  assert (Hfield : forall (w : word64) (lo k : N) (v : bv k),
      (lo + k <= 34)%N -> bv_extract 34 2 (bv_set_field w lo v) = bv_extract 34 2 w).
  { intros w lo k v H. rewrite <- update_slice_eq_bv_set_field by lia.
    apply extract_update_slice_other; lia. }
  assert (Hbit : forall w : word64, forall (i : N) b,
      (i < 34)%N -> bv_extract 34 2 (bv_set_bit w i b) = bv_extract 34 2 w).
  { intros w i b H. rewrite bv_set_bit_eq_bv_set_field by lia.
    apply Hfield. lia. }
  rewrite !Hslice. unfold mret_post_mstatus. cbn zeta.
  match goal with |- bv_extract _ _ (if ?cond then _ else _) = _ => destruct cond end.
  all: repeat first
    [rewrite Hbit by (cbv [mstatus_MPRV_bit mstatus_MPIE_bit mstatus_MIE_bit]; lia)
    | rewrite Hfield by (cbv [mstatus_MPP_lo]; lia)]; reflexivity.
Qed.

Theorem scalar_exact_board_mret_prepares_user_bare_fetch_domain i s rom ram cs user trace :
  let mem := mkSailPhysicalMemory rom ram in
  let epc := ST.register_lookup mepc_reg s in
  scalar_exact_board_mret_round_phases i s mem ->
  sail_macro_step handle (input_step_no i) (input_exit_wait i) (input_tick i)
    s mem false user mem trace ->
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  ST.register_lookup (ST.R_bitvector_64 ST.satp) s = csr_satp cs ->
  satp_mode (csr_satp cs) = 0 ->
  Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg s) =
    MachineWord.N_to_word 2 2 ->
  ST.register_lookup (ST.R_list_PMA_Region ST.pma_regions) s = scalar_exact_board_pma_regions 0x80000000 ->
  ST.register_lookup (ST.R_option_bitvector_64 ST.htif_tohost_base) s = None ->
  Z.rem (bv_unsigned epc) 4 = 0 ->
  Sail.isRVC (@subrange_vec_dec 32 (ram_word32 ram epc) 15 0) = ST.returnM false ->
  range_contains (vb_ram_base board) (vb_ram_size board) epc W4 = true ->
  pmp_check (csr_pmp cs) PrivU epc W4 AccFetch = true ->
  scalar_exact_board_bare_ram_fetch_domain 0x80000000 cs PrivU user ram.
Proof.
  intros mem epc Hphase Hrun [Hcfg Haddr] Hlegal Hsatp Hbare Hsxl Htable Hhtif Halign Hbase Hrange Hpmp.
  destruct (scalar_exact_board_mret_endpoint_frame_with_status i s mem false user mem trace Hphase Hrun)
    as (_ & _ & Hreturn & Hstatus & Hframe).
  destruct Hphase as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HS & _).
  assert (Huser_pmp : R_pmp cs user).
  { constructor; intro index.
    - unfold sail_pmpcfg_at. rewrite Hframe by solve_mret_fetch_register.
      exact (Hcfg index).
    - unfold sail_pmpaddr_at. rewrite Hframe by solve_mret_fetch_register.
      exact (Haddr index). }
  assert (Huser_profile : scalar_paging_registers cs PrivU user).
  { intros _. split.
    - rewrite Hframe by solve_mret_fetch_register. exact Hsatp.
    - split.
      + change (@eq_vec 1 (Sail._get_Misa_S (ST.register_lookup sail_r_misa user)) ('b"1") = true).
        rewrite Hframe by solve_mret_fetch_register. exact HS.
      + split.
        * change (Sail._get_Mstatus_SXL (ST.register_lookup mstatus_reg user) =
            MachineWord.N_to_word 2 2).
          rewrite Hstatus, sail_mret_post_mstatus_preserves_sxl. exact Hsxl.
        * now left. }
  unfold scalar_exact_board_bare_ram_fetch_domain. cbn zeta.
  refine (conj _ (conj Huser_pmp (conj Hlegal (conj Huser_profile (conj _ (conj _ (conj _ _))))))).
  - split; reflexivity.
  - unfold translation_active. rewrite Hbare. reflexivity.
  - rewrite Hframe by solve_mret_fetch_register. exact Htable.
  - rewrite Hframe by solve_mret_fetch_register. exact Hhtif.
  - left. rewrite Hreturn. exact (conj Halign (conj Hbase (conj Hrange Hpmp))).
Qed.
