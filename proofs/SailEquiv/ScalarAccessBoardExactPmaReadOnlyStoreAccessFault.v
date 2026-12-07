(** * A read-only served STORE access fault occurs in the initial fragment *)
From Stdlib Require Import List ZArith Lia Bool Relations.Relation_Operators.
From stdpp Require Import gmap decidable bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Decode FloatOps Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailMacro
  SailPhysicalBus SailScalarPhysicalBus ClockBridge IrqEquivUpdateFull
  MacroSchedule MemComposition SeqMacroOutcome BoundaryOutcomeAgreement
  ScalarAccessBoardExactPmaBoundary ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardClockSchedule
  ScalarAccessSourceBoardMacro ScalarAccessPointerMask ScalarAccessGeometry ScalarAccessSourceGeometry
  Sv39EquivPmpScan ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessMisalignedRam ScalarAccessSourceFetchReadPrefix ScalarAccessSourceRamTrace
  ScalarAccessWriteRangeAccessFaultTrace ScalarAccessWriteRangeServedAccessFault
  ScalarAccessBoardExactPmaFetchFaultSchedule
  ScalarAccessBoardExactPmaServedStoreInitialAccessFaultRound.
From RocqVMProofs.SailEquiv Require SailPostlude.

Import ListNotations.
Open Scope Z_scope.

Lemma scalar_read_only_ram_store_drain_empty pa bytes :
  Forall ram_load_transaction (scalar_drain_txns (sbuf_enqueue_bytes_aux pa bytes)) ->
  bytes = [].
Proof.
  destruct bytes as [|b bytes]; [reflexivity|].
  intro Hread.
  inversion Hread as [|txn tail Htxn Htail]; subst.
  exact (False_rect _ Htxn).
Qed.

Theorem scalar_exact_board_read_only_store_initial_access_fault
    ram_size cs priv tlb va w first bytes data_bus fault_va final_tlb ram :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let eff := effective_priv cs priv AccStore in
  let width := width_bytes_Z w in
  let second := width - first in
  let va_high := @add_vec_int 64 va first in
  let len_low := Z.to_nat first in
  let len_high := Z.to_nat second in
  0 < ram_size <= 0x80000000 ->
  is_aligned va w = false ->
  length bytes = width_bytes w ->
  ((translation_active cs eff = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
    (StoreFault ExcStoreAccessFault fault_va [] final_tlb) ->
  bus_txns_step bus data_bus ram ram ->
  Forall ram_load_transaction data_bus ->
  scalar_store_range_access_fault cfg cs priv [] tlb va len_low bytes data_bus fault_va [] final_tlb.
Proof.
  intros board cfg bus eff width second va_high len_low len_high Hsize Hmisalign Hbytes Hplan
    Hsource Hbus Hreads.
  pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct cfg cs priv []
    tlb va w bytes data_bus (StoreFault ExcStoreAccessFault fault_va [] final_tlb) eq_refl Hmisalign)
    Hsource) as Hranges.
  change (scalar_write_ranges translate_addr_direct cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs eff) va w) bytes data_bus
    (StoreFault ExcStoreAccessFault fault_va [] final_tlb)) in Hranges.
  destruct Hplan as [(Hactive & Hfirst & Hsplit) | (Hfirst & Hsingle)].
  - destruct (sail_scalar_virtual_ranges_agree va true w) as (a & b & Hcomputed & Hshape).
    fold width in Hcomputed. rewrite Hsplit in Hcomputed. injection Hcomputed as <- <-.
    assert (Hsecond : (0 <? second) = true) by (apply Z.ltb_lt; unfold second; lia).
    rewrite Hsecond in Hshape. cbn [andb] in Hshape.
    rewrite Hactive, Hshape in Hranges.
    assert (Hlen_int : Z.of_nat len_low = first) by (unfold len_low; apply Z2Nat.id; lia).
    assert (Hlen_pos : (0 < len_low)%nat).
    { apply Nat2Z.inj_lt. rewrite Hlen_int. lia. }
    destruct (scalar_exact_board_served_split_store_access_fault ram_size cs priv tlb
      va len_low va_high len_high bytes data_bus fault_va [] final_tlb ram ram
      Hsize Hlen_pos Hranges Hbus)
      as (_ & [Hinitial | (pa & tlb_mid & walk & tail & _ & _ & _ & _ & Htrace & _ & _ & _ & _)]).
    + exact Hinitial.
    + exfalso. rewrite Htrace in Hreads. repeat rewrite Forall_app in Hreads.
      assert (Hdrain : Forall ram_load_transaction
        (scalar_drain_txns (sbuf_enqueue_bytes_aux pa (firstn len_low bytes)))) by tauto.
      pose proof (scalar_read_only_ram_store_drain_empty pa (firstn len_low bytes) Hdrain) as Hnil.
      assert (Hlen_le : (len_low <= width_bytes w)%nat).
      { apply Nat2Z.inj_le. rewrite Hlen_int. change (first <= width). lia. }
      apply (f_equal (@length byte)) in Hnil. cbn [length] in Hnil.
      rewrite length_firstn, Hbytes, Nat.min_l in Hnil by exact Hlen_le.
      lia.
  - rewrite Hsingle in Hranges. unfold len_low.
    rewrite Hfirst. unfold width, width_bytes_Z. rewrite Nat2Z.id.
    exact (scalar_single_write_range_access_fault_trace _ _ _ _ _ _ _ _ _ _ _ _ Hranges).
Qed.

Theorem scalar_exact_board_read_only_store_initial_access_fault_from_fetch `{FloatOps}
    sys h s step_no w (imm : bv 12) (rs1 rs2 : reg_id)
    tlb ic fault_va final_tlb first fetch_bus data_bus fetched t_fetch :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  let rom := sys_rom sys in
  let ram := sys_ram sys in
  let handle := sail_scalar_physical_effects board in
  let mem := mkSailPhysicalMemory rom ram in
  let bus := ram_bus_step (vb_ram_base board) (vb_ram_size board) in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let raw := encode_store w imm rs1 rs2 in
  let width := width_bytes_Z w in
  let second := width - first in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let exc := ExcStoreAccessFault in
  let code := exception_code exc in
  let delegated := (negb (bool_decide (priv = PrivM)) && bv_bit (csr_medeleg cs) (Z.to_N code))%bool in
  let vec := if delegated then csr_stvec cs else csr_mtvec cs in
  let h_data := set_icache (set_tlb h final_tlb) ic in
  let htrap := apply_trap h_data false code fault_va in
  let sys_final := scalar_source_board_tick (scalar_source_board htrap sys ram) in
  R_scalar_exact_board_boundary 0x80000000 sys h s ->
  hart_wait h = false ->
  select_pending_interrupt cs priv irqs mtime = None ->
  Forall scalar_ram_load_store_success fetch_bus ->
  scalar_exact_board_fetch_match h (sample_retirement_state (sail_mip_before_callback s))
    rom ram fetch_bus (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb fetched t_fetch ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_pmm_disabled s eff ->
  is_aligned va w = false ->
  ((translation_active cs eff = true /\ 0 < first < width /\
      @Sail.split_on_page_boundary 64 va width = ST.returnM (first, second)) \/
   (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) ->
  store_scalar_using translate_addr_direct cfg cs priv [] tlb va w bytes data_bus
    (StoreFault ExcStoreAccessFault fault_va [] final_tlb) ->
  Forall ram_load_transaction data_bus ->
  bus_txns_step bus data_bus ram ram ->
  Forall scalar_ram_load_store_success data_bus ->
  scalar_store_initial_access_fault_main_memory cfg cs priv tlb va (Z.to_nat first) data_bus final_tlb ->
  legalize_epc (hart_pc h) = hart_pc h ->
  mstatus_sync_sd (csr_mstatus cs) = csr_mstatus cs ->
  (delegated = false -> bv_bit (csr_mstatus cs) 39 = false /\ bv_bit (csr_mstatus cs) 38 = false) ->
  (bv_extract 0 2 vec = Z_to_bv 2 0 \/ bv_extract 0 2 vec = Z_to_bv 2 1) ->
  exists final trace,
    Forall scalar_ram_load_store_success data_bus /\
    hart_labeled_macro_step translate_addr_direct cfg irqs mtime bus h ram
      (mkHartMacroObservation (HTrap false code fault_va) (fetch_bus ++ data_bus)) htrap ram /\
    sail_macro_step handle step_no false (fun _ => true) s mem false final mem trace /\
    sail_macro_observes_hart_outcome handle step_no false s mem false trace (HTrap false code fault_va) /\
    scalar_board_clocked_macro_execution board step_no sys h s sys_final htrap final /\
    R_scalar_exact_board_boundary 0x80000000 sys_final htrap final.
Proof.
  intros board cfg irqs mtime rom ram handle mem bus cs priv eff va raw width second bytes exc code
    delegated vec h_data htrap sys_final Hboundary Hwait Hnone Hfetch_ok Hreplay
    Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan Hsource Hreads Hbus Hdata_ok Hmain_policy Hepc Hsd Hmachine Hvec.
  pose proof (scalar_exact_board_read_only_store_initial_access_fault 0x80000000
    cs priv tlb va w first bytes data_bus fault_va final_tlb ram ltac:(lia)
    Hmisalign (length_word_to_le_bytes w (read_xreg h rs2)) Hplan Hsource Hbus Hreads) as Hfault.
  exact (scalar_exact_board_served_store_initial_access_fault_from_fetch sys h s step_no w imm rs1 rs2
    tlb ic fault_va final_tlb first fetch_bus data_bus fetched t_fetch
    Hboundary Hwait Hnone Hfetch_ok Hreplay Hpaging Hsatp Hstatus Hlegal Hpmm Hmisalign Hplan
    Hfault Hbus Hdata_ok Hmain_policy Hepc Hsd Hmachine Hvec).
Qed.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition board_memory sys := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys).
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Section Replay.
Context `{FloatOps}.
Context (initial_ram : RamState) (disk : gmap Z byte) (sectors : Z).

Local Definition related := scalar_exact_board_fetch_fault_invariant initial_ram disk sectors.

Definition scalar_exact_board_read_only_store_initial_access_fault_admissible i s mem : Prop :=
  let sampled := sample_retirement_state (sail_mip_before_callback s) in
  input_exit_wait i = false /\
  macro_ticks_once i /\
  ST.register_lookup SailPostlude.sail_hart_state_reg s = ST.HART_ACTIVE tt /\
  (exists trace, sail_run handle
    (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) trace) /\
  exists raw w rs1 rs2 delta fetched trace,
    sail_run handle (Sail.fetch tt) (sampled, mem) (ST.F_Base raw) (fetched, mem) trace /\
    decode32 raw = Some (I_Store w rs1 rs2 delta) /\
    forall sys h txns tlb ic,
      related sys h s ->
      mem = board_memory sys ->
      fetch_instr_direct cfg h txns (FetchOk 4 raw (decode32 raw) tlb ic) ->
      bus_txns_step bus txns (sys_ram sys) (sys_ram sys) ->
      let cs := hart_csr h in
      let priv := hart_priv h in
      let eff := effective_priv cs priv AccStore in
      let va := bv_add (read_xreg h rs1) delta in
      let width := width_bytes_Z w in
      let room := 4096 - bv_unsigned va mod 4096 in
      (eff = PrivM -> scalar_pmm_disabled s PrivM) /\
      is_aligned va w = false /\
      exists first data_bus fault_va final_tlb,
        ((translation_active cs eff = true /\ first = room /\ room < width) \/
         (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)])) /\
        store_scalar_using translate_addr_direct cfg cs priv [] tlb va w
          (word_to_le_bytes w (read_xreg h rs2)) data_bus (StoreFault ExcStoreAccessFault fault_va [] final_tlb) /\
        Forall ram_load_transaction data_bus /\
        bus_txns_step bus data_bus (sys_ram sys) (sys_ram sys) /\
        Forall scalar_ram_load_store_success data_bus /\
        scalar_store_initial_access_fault_main_memory cfg cs priv tlb va
          (Z.to_nat first) data_bus final_tlb.

Lemma scalar_exact_board_read_only_store_initial_access_fault_has_route i s mem :
  scalar_exact_board_read_only_store_initial_access_fault_admissible i s mem ->
  scalar_exact_board_served_store_initial_access_fault_admissible initial_ram disk sectors i s mem.
Proof.
  intros (Hexit & Htick & Hactive & Hdispatch & raw & w & rs1 & rs2 & delta &
    fetched & trace & Hfetch & Hdecode & Hpolicy).
  refine (conj Hexit (conj Htick (conj Hactive (conj Hdispatch _)))).
  exists raw, w, rs1, rs2, delta, fetched, trace.
  split; [exact Hfetch|]. split; [exact Hdecode|].
  intros sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus cs priv eff va width room.
  destruct (Hpolicy sys h txns tlb ic Hrelated Hmem Hsource Hfetch_bus)
    as (Hpmm & Hodd & first & data_bus & fault_va & final_tlb & Hplan & Hstore & Hreads &
      Hbus & Hsuccess & Hmain).
  refine (conj Hpmm (conj Hodd _)).
  exists first, data_bus, fault_va, final_tlb. split; [exact Hplan|].
  split; [|exact (conj Hbus (conj Hsuccess Hmain))].
  assert (Hgeometry :
    ((translation_active cs eff = true /\ 0 < first < width /\
        @Sail.split_on_page_boundary 64 va width = ST.returnM (first, width - first)) \/
     (first = width /\ scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)]))).
  { destruct Hplan as [(Hactive_data & Heq_first & Hcross) | Hsingle]; [left|now right].
    change (first = room) in Heq_first. subst first.
    change (room < width) in Hcross.
    assert (Hroom : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    split; [exact Hactive_data|]. split; [lia|].
    assert (Hwidth : 1 <= width <= 8).
    { destruct w; cbv [width width_bytes_Z width_bytes]; lia. }
    pose proof (sail_scalar_page_split va width Hwidth) as Hsplit.
    unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
    now rewrite Z.min_r in Hsplit by lia. }
  exact (scalar_exact_board_read_only_store_initial_access_fault 0x80000000
    cs priv tlb va w first (word_to_le_bytes w (read_xreg h rs2)) data_bus fault_va final_tlb (sys_ram sys)
    ltac:(lia) Hodd (length_word_to_le_bytes w (read_xreg h rs2)) Hgeometry Hstore Hbus Hreads).
Qed.

Theorem scalar_exact_board_read_only_store_initial_access_fault_round i sys h s :
  related sys h s ->
  scalar_exact_board_read_only_store_initial_access_fault_admissible i s (board_memory sys) ->
  exists sys' h' final trace,
    Relation_Operators.clos_refl_trans SysState
      (fun before after => sys_step board before EvSilent after) sys sys' /\
    sail_macro_step handle (input_step_no i) false (fun _ => true)
      s (board_memory sys) false final (board_memory sys') trace /\
    related sys' h' final.
Proof.
  intros Hrelated Hpolicy.
  apply (scalar_exact_board_served_store_initial_access_fault_round initial_ram disk sectors
    i sys h s Hrelated).
  now apply scalar_exact_board_read_only_store_initial_access_fault_has_route.
Qed.

End Replay.
