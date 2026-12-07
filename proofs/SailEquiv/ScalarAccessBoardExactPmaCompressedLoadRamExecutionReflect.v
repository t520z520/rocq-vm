(** * Reflect actual compressed RAM LOADs under their computed access geometry *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast CSR Decode Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv PCBridge ClockBridge JumpAlignment RvcAddiComposition
  ScalarAccessGeometry ScalarAccessDirectTranslationCache ScalarAccessBoardCachePostlude
  ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation
  ScalarAccessPointerMask Sv39EquivPmpScan ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessSourceRamTrace ScalarAccessBoardExactPmaFetchTotal ScalarAccessBoardExactPmaFetchReplay
  ScalarAccessBoardExactPmaAlignedLoadExecutionReflect ScalarAccessBoardExactPmaLoadExecutionReflect
  ScalarAccessBoardExactPmaSplitLoadExecutionReflect ScalarAccessActiveRvcInversion
  ScalarAccessAlignedVirtualLoad ScalarAccessBoardExactPmaLoadErrorOrigin
  ScalarAccessBoardExactPmaSplitLoadErrorOrigin RamChunks XRegBridge FenceEquiv
  ScalarAccessBoardExactPmaCompressedLoadReflect ScalarAccessRvcOrdinaryLoadDecode.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0.
Local Definition handle := sail_scalar_physical_effects board.
Local Definition bus := ram_bus_step (vb_ram_base board) (vb_ram_size board).

Definition scalar_compressed_load_split_start h va w : option Z :=
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let room := 4096 - bv_unsigned va mod 4096 in
  if is_aligned va w then None
  else if translation_active cs eff && (room <? width_bytes_Z w) then Some room else None.

Lemma scalar_compressed_load_split_geometry h va w first :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  scalar_compressed_load_split_start h va w = Some first ->
  translation_active cs eff = true /\
  0 < first < width_bytes_Z w /\
  @Sail.split_on_page_boundary 64 va (width_bytes_Z w) =
    ST.returnM (first, width_bytes_Z w - first).
Proof.
  intros cs eff.
  unfold scalar_compressed_load_split_start.
  cbn beta zeta. fold cs eff.
  set (room := 4096 - bv_unsigned va mod 4096).
  destruct (is_aligned va w); [discriminate |].
  destruct (translation_active cs eff && (room <? width_bytes_Z w))%bool eqn:Hparts;
    [|discriminate].
  intro Hfirst. injection Hfirst as <-.
  apply Bool.andb_true_iff in Hparts as [Hpaged Hlt].
  apply Z.ltb_lt in Hlt.
  assert (Hpos : 0 < room).
  { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
  assert (Hwidth : 1 <= width_bytes_Z w <= 8).
  { destruct w; cbv [width_bytes_Z width_bytes]; lia. }
  split; [exact Hpaged |]. split; [lia |].
  pose proof (sail_scalar_page_split va (width_bytes_Z w) Hwidth) as Hsplit.
  unfold scalar_first_page_bytes in Hsplit. fold room in Hsplit.
  now rewrite Z.min_r in Hsplit by lia.
Qed.

Lemma scalar_compressed_load_singleton_ranges h va w :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  scalar_compressed_load_split_start h va w = None ->
  scalar_virtual_ranges (translation_active cs eff) va w = [(va, width_bytes w)].
Proof.
  intros cs eff.
  unfold scalar_compressed_load_split_start.
  cbn beta zeta. fold cs eff.
  destruct (is_aligned va w) eqn:Halign.
  - intros _. now apply scalar_virtual_ranges_aligned.
  - set (room := 4096 - bv_unsigned va mod 4096).
    destruct (translation_active cs eff && (room <? width_bytes_Z w))%bool eqn:Hparts;
      [discriminate |].
    intros _. unfold scalar_virtual_ranges. cbn beta zeta.
    fold room. unfold width_bytes_Z in Hparts. now rewrite Hparts.
Qed.

Definition scalar_exact_board_compressed_load_ram_route h body rom ram va w : Prop :=
  match scalar_compressed_load_split_start h va w with
  | Some first => scalar_exact_board_split_load_ram_permissions h body rom ram va w first
  | None =>
      forall walk pa tlb',
        translate_addr_direct cfg (hart_csr h) (hart_tlb h) (hart_priv h) AccLoad
          va walk (TransOk pa tlb') ->
        bus_txns_step bus walk ram ram -> 0x80000000 <= bv_unsigned pa
  end.

Definition scalar_exact_board_reflected_compressed_ram_load
    h body rom ram rs rd (imm : mword 12) w final : Prop :=
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  match scalar_compressed_load_split_start h va w with
  | Some first =>
      scalar_exact_board_reflected_split_load h body rom ram rs rd imm w true first final
  | None =>
      if is_aligned va w then
        scalar_exact_board_reflected_aligned_load h body rom ram rs rd imm w true final
      else scalar_exact_board_reflected_single_fragment_load h body rom ram rs rd imm w true final
  end.

Lemma scalar_exact_board_compressed_load_execute_ram_reflects
    h body rom ram rs rd (imm : mword 12) w outcome final trace :
  let cs := hart_csr h in
  let priv := hart_priv h in
  let eff := effective_priv cs priv AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let mem := mkSailPhysicalMemory rom ram in
  R_hart h body ->
  R_scalar_direct_translation_cache (hart_tlb h) body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  scalar_exact_board_sv39_controls 0x80000000 body ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_compressed_load_ram_route h body rom ram va w ->
  sail_run handle (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (body, mem) outcome final trace ->
  (outcome = Sail.RETIRE_SUCCESS /\
    scalar_exact_board_reflected_compressed_ram_load h body rom ram rs rd imm w final) \/
  (exists error,
    sail_run handle
      (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
        (ST.Load ST.Data) false false false)
      (body, mem) (Values.Err error) final trace /\ outcome = error).
Proof.
  intros cs priv eff va mem Hhart Hcache Hpaging Hsatp Hstatus Hpmm
    Hcontrols Hlegal Hroute Hrun.
  unfold scalar_exact_board_compressed_load_ram_route,
    scalar_exact_board_reflected_compressed_ram_load in Hroute |- *.
  cbn beta zeta in Hroute |- *. fold va.
  destruct (scalar_compressed_load_split_start h va w) as [first|] eqn:Hgeometry.
  - destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
      as (Hpaged & Hbounds & Hsplit).
    exact (scalar_exact_board_split_execute_load_reflects h body rom ram w true rs rd imm
      first outcome final trace (fun _ => eq_refl) Hhart Hcache Hpaging Hsatp Hstatus Hpmm
      Hcontrols Hlegal Hbounds Hsplit Hpaged Hroute Hrun).
  - destruct (is_aligned va w) eqn:Halign.
    + exact (scalar_exact_board_aligned_execute_load_reflects h body rom ram w true rs rd imm
        outcome final trace (fun _ => eq_refl) Hhart Hcache Hpaging Hsatp Hstatus Hpmm
        Hcontrols Hlegal Halign Hroute Hrun).
    + pose proof (scalar_compressed_load_singleton_ranges h va w Hgeometry) as Hranges.
      exact (scalar_exact_board_single_fragment_execute_load_reflects h body rom ram w true rs rd
        imm outcome final trace (fun _ => eq_refl) Hhart Hcache Hpaging Hsatp Hstatus Hpmm
        Hcontrols Hlegal Halign Hranges Hroute Hrun).
Qed.

Theorem scalar_exact_board_compressed_load_active_ram_reflects
    h sampled fetched rom ram step_no half tlb1 ic1 fetch_txns reentrant
    t_dispatch t_reenter t_fetch observed final trace :
  let mem := mkSailPhysicalMemory rom ram in
  let entry := put_sail_nextpc fetched (@add_vec_int 64 (sail_pc fetched) 2) in
  let h_read := set_icache (set_tlb h tlb1) ic1 in
  let encoding := rvc_ordinary_load_encoding half in
  let instruction := rvc_load_instruction encoding in
  let w := rvc_load_width encoding in
  let rs := rvc_load_base encoding in
  let rd := rvc_load_destination encoding in
  let imm := rvc_load_offset encoding in
  let redirected := ST.LOAD (imm, ST.Regidx rs, ST.Regidx rd, false, width_bytes_Z w) in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  rvc_ordinary_load_bits half ->
  sail_misa_c_enabled fetched ->
  scalar_exact_board_fetch_match h sampled rom ram fetch_txns
    (FetchOk 2 (zext32 half) (decode16 half) tlb1 ic1) (ST.F_RVC half)
    tlb1 fetched t_fetch ->
  sail_run handle (Sail.dispatchInterrupt (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) None (sampled, mem) t_dispatch ->
  sail_run handle (Sail.prevent_reentrance ST.TA_Breakpoint (ST.register_lookup sail_priv_reg sampled))
    (sampled, mem) reentrant (sampled, mem) t_reenter ->
  hart_scalar_paging_profile h_read ->
  hart_satp_mode_legal h_read ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled entry eff ->
  scalar_exact_board_sv39_controls 0x80000000 entry ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  scalar_exact_board_compressed_load_ram_route h_read entry rom ram va w ->
  sail_run handle (Sail.run_hart_active step_no) (sampled, mem) observed final trace ->
  fetch_instr_direct cfg h fetch_txns
    (FetchOk 2 (zext32 half) (Some (I_Load w true rd rs (sext64 imm))) tlb1 ic1) /\
  bus_txns_step bus fetch_txns ram ram /\
  Forall scalar_ram_load_store_success fetch_txns /\
  R_hart h_read entry /\ R_scalar_direct_translation_cache tlb1 entry /\
  sail_nextpc entry = bv_add_Z (hart_pc h) 2 /\
  exists result t_exec,
    sail_run handle (Sail.execute redirected) (entry, mem) result final t_exec /\
    observed = ST.Step_Execute
      (result, active_rvc_redirect_info half sampled instruction redirected reentrant) /\
    ((result = Sail.RETIRE_SUCCESS /\
      scalar_exact_board_reflected_compressed_ram_load h_read entry rom ram rs rd imm w final) \/
     (exists error, sail_run handle
        (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
          (ST.Load ST.Data) false false false)
        (entry, mem) (Values.Err error) final t_exec /\ result = error)).
Proof.
  intros mem entry h_read encoding instruction w rs rd imm redirected va cs eff Hform Hc
    Hmatch Hdispatch Hreenter Hpaging Hsatp Hstatus Hpmm Hcontrols Hlegal Hroute Hactive.
  destruct Hmatch as (Hsource & Hfetch_bus & _ & Hfetch & Hfetched & Hfetch_cache & _).
  destruct (scalar_exact_board_compressed_data_entry h fetched tlb1 ic1 Hfetched Hfetch_cache)
    as (Hentry & Hcache & Hnext & Hlanding).
  destruct (rvc_ordinary_load_decode_execute_agrees reject_effects fetched half Hform Hc)
    as (Hdecode & Hdecode_run & Hredirect).
  rewrite Hdecode in Hsource.
  pose proof (scalar_exact_board_fetch_trace_success h ram fetch_txns _ Hsource Hfetch_bus)
    as Hfetch_safe.
  destruct (sail_run_hart_active_matched_rvc_redirect_execution_inversion board step_no
    sampled mem fetched half instruction redirected reentrant t_dispatch t_reenter t_fetch
    observed final trace Hc Hdecode_run Hredirect Hdispatch
    Hreenter Hfetch Hlanding Hactive) as (result & t_exec & Hexec & Hobs).
  assert (Hbody : sail_run handle
    (Sail.execute_LOAD imm (ST.Regidx rs) (ST.Regidx rd) false (width_bytes_Z w))
    (entry, mem) result final t_exec) by exact Hexec.
  pose proof (scalar_exact_board_compressed_load_execute_ram_reflects
    h_read entry rom ram rs rd imm w result final t_exec Hentry Hcache Hpaging Hsatp Hstatus
    Hpmm Hcontrols Hlegal Hroute Hbody) as Hdata.
  refine (conj Hsource (conj Hfetch_bus (conj Hfetch_safe
    (conj Hentry (conj Hcache (conj Hnext _)))))).
  exists result, t_exec. exact (conj Hexec (conj Hobs Hdata)).
Qed.


Lemma scalar_exact_board_compressed_load_virtual_error_is_trap
    h body rom ram rs (imm : mword 12) w outcome final trace :
  let cs := hart_csr h in
  let eff := effective_priv cs (hart_priv h) AccLoad in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  R_hart h body ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  scalar_pmm_disabled body eff ->
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) (width_bytes_Z w)
      (ST.Load ST.Data) false false false)
    (body, mkSailPhysicalMemory rom ram) (Values.Err outcome) final trace ->
  exists privilege context pc, outcome = ST.Trap (privilege, context, pc).
Proof.
  intros cs eff va Hhart Hpaging Hsatp Hstatus Hpmm Hrun.
  destruct (scalar_compressed_load_split_start h va w) as [first|] eqn:Hgeometry.
  - destruct (scalar_compressed_load_split_geometry h va w first Hgeometry)
      as (Hpaged & Hbounds & Hsplit).
    exact (scalar_exact_board_split_load_error_is_trap h body rom ram rs imm w first
      outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hpaged Hbounds Hsplit Hrun).
  - pose proof (scalar_compressed_load_singleton_ranges h va w Hgeometry) as Hranges.
    exact (scalar_exact_board_single_fragment_load_error_is_trap h body rom ram rs imm w
      outcome final trace Hhart Hpaging Hsatp Hstatus Hpmm Hranges Hrun).
Qed.

Lemma scalar_exact_board_reflected_compressed_load_endpoint
    h body rom ram rs rd (imm : mword 12) w final :
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  scalar_exact_board_reflected_compressed_ram_load h body rom ram rs rd imm w final ->
  exists tlb translated bytes txns,
    let value := le_bytes_to_sext64 w bytes in
    load_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) [] (hart_tlb h)
      va w txns (LoadOk bytes tlb) /\
    bus_txns_step bus txns ram ram /\
    Forall scalar_ram_load_store_success txns /\
    final = (sail_xwrite translated rd value, mkSailPhysicalMemory rom ram) /\
    R_hart (write_xreg (set_tlb h tlb) rd value) (fst final) /\
    R_scalar_direct_translation_cache tlb (fst final) /\
    (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r body).
Proof.
  intros va Hdata.
  unfold scalar_exact_board_reflected_compressed_ram_load in Hdata.
  cbn beta zeta in Hdata. fold va in Hdata.
  destruct (scalar_compressed_load_split_start h va w) as [first|].
  - destruct Hdata as (pa_low & pa_high & mid_tlb & tlb & walk_low & reads_low & walk_high &
      reads_high & mid_regs & translated & _ & _ & Hload & Hbus & Hsafe & _ & _ & Hend & Hrelated &
      Hcache & Hframe).
    exists tlb, translated, (mem_read_bytes ram pa_low (Z.to_nat first) ++
      mem_read_bytes ram pa_high (Z.to_nat (width_bytes_Z w - first))),
      ((walk_low ++ reads_low) ++ (walk_high ++ reads_high)).
    exact (conj Hload (conj Hbus (conj Hsafe (conj Hend (conj Hrelated (conj Hcache Hframe)))))).
  - destruct (is_aligned va w).
    + destruct Hdata as (pa & tlb & walk & translated & _ & Hload & Hbus & Hsafe & Hend &
        Hrelated & Hcache & Hframe).
      exists tlb, translated, (mem_read_bytes ram pa (width_bytes w)),
        (walk ++ [ram_read_txn ram RData (pa, w)]).
      exact (conj Hload (conj Hbus (conj Hsafe (conj Hend (conj Hrelated (conj Hcache Hframe)))))).
    + destruct Hdata as (pa & tlb & walk & reads & translated & _ & Hload & Hbus & Hsafe & Hend &
        Hrelated & Hcache & Hframe).
      exists tlb, translated, (mem_read_bytes ram pa (width_bytes w)), (walk ++ reads).
      exact (conj Hload (conj Hbus (conj Hsafe (conj Hend (conj Hrelated (conj Hcache Hframe)))))).
Qed.
