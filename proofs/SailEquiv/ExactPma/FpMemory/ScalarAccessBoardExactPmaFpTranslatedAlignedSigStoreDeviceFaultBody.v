(** * Generated FSD rejection at a translated aligned SIG register *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 PMP FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus HartStateEquiv ScalarAccessSetupPmm
  PmpEquiv PCBridge ClockBridge FenceEquiv
  ScalarAccessDirectTranslationCache ScalarPagingProfilePreservation SatpModePreservation ScalarMstatusModePreservation Sv39EquivPmpScan
  ScalarAccessBoardExactPma
  ScalarAccessBoardExactPmaTranslationReflect
  ScalarAccessPointerMask
  ScalarAccessFpStoreExecution ScalarAccessFpStoreInversion ScalarAccessFpLoadExecution FloatEquiv_Freg
  ScalarAccessSourceBoardMacro ScalarAccessOrdinaryTrapHandler
  ScalarAccessPmaRangeComposition ScalarAccessBoardSigStoreRouteFocused
  ScalarAccessBoardExactPmaSigStoreDecode
  ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.
From RocqVMProofs.SailEquiv Require Import ScalarAccessVirtualEntry ScalarAccessExecuteStore SailEarlyReturn IrqEquivTimerProfile.
From RocqVMProofs.SailEquiv Require Import SailPostlude ScalarAccessBoardMisaProfile.

Import ListNotations.
Open Scope Z_scope.

Theorem scalar_exact_board_translated_aligned_sig_fsd_device_fault_body `{FloatOps}
    h sys (pa_in : paddr) imm rs src walk tlb' :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let handle := sail_scalar_physical_effects board in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let tlb := hart_tlb h in
  let eff := effective_priv cs priv AccStore in
  let va := bv_add (read_xreg h rs) (sext64 imm) in
  let pa := pa_in in
  let value := read_freg h src in
  let mem := mkSailPhysicalMemory (sys_rom sys) (sys_ram sys) in
  is_aligned va W8 = true ->
  range_contains sail_sig_base sail_sig_size pa W8 = true ->
  translation_active cs eff = true ->
  translate_addr_direct cfg cs tlb priv AccStore va walk (TransOk pa tlb') ->
  pmp_check (csr_pmp cs) eff pa W8 AccStore = true ->
  scalar_sig_native_store_target pa W8 = ScalarSigRejected ->
  scalar_source_single_hart sys ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    walk (sys_ram sys) (sys_ram sys) ->
  hart_scalar_paging_profile h ->
  hart_satp_mode_legal h ->
  scalar_mstatus_mode_legal (csr_mstatus cs) ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  forall entry,
    R_hart h entry ->
    R_scalar_direct_translation_cache tlb entry ->
    @eq_vec 1 (Sail._get_Misa_S (ST.register_lookup SailPostlude.sail_misa_reg entry)) ('b"1") = true ->
    scalar_pmm_disabled entry eff ->
    ST.register_lookup (ST.R_bitvector_64 ST.mhartid) entry = Z_to_bv 64 0 ->
    scalar_exact_board_sv39_controls 0x80000000 entry ->
    exists translated trace,
      sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
        (entry, mem)
        (Sail.with_excinst_offset
          (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
            scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
            sail_pc translated)) (ST.Virtaddr va))
        (translated, mem) trace /\
      R_hart (set_tlb h tlb') translated /\
      R_scalar_direct_translation_cache tlb' translated /\
      (forall r, r <> sail_tlb_reg -> ST.register_lookup r translated = ST.register_lookup r entry) /\
      store_scalar_using translate_addr_direct cfg cs priv [] tlb va W8
        (word_to_le_bytes W8 value)
        (walk ++ (if pmp_check (csr_pmp cs) eff pa W8 AccStore
          then [(BusStore pa W8 (le_bytes_to_word64 (word_to_le_bytes W8 value)), BusFault)]
          else [])) (StoreFault ExcStoreAccessFault va [] tlb') /\
      bus_txns_step (bus_route_step board (MasterHart 0))
        (walk ++ (if pmp_check (csr_pmp cs) eff pa W8 AccStore
          then [(BusStore pa W8 (le_bytes_to_word64 (word_to_le_bytes W8 value)), BusFault)]
          else [])) sys sys /\
      exists ti ta tw,
        sail_run handle
          (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
            (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
          (entry, mem)
          (Values.Err (Sail.with_excinst_offset
            (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
              scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
              sail_pc translated)) (ST.Virtaddr va)))
          (translated, mem) (ti ++ ta ++ tw).
Proof.
  intros board cfg handle cs priv tlb eff va pa value mem Halign Hrange Hactive Htranslate
    Hallow Hreject Hsingle Hram Hpaging Hsatp Hstatus Hlegal entry Hhart Hcache HS Hpmm Hhartid Hcontrols.
  pose proof (scalar_exact_board_translated_aligned_sig_store_device_fault_from_walk
    va pa W8 value h entry tlb' walk sys) as Hprovider.
  specialize (Hprovider Halign Hrange Hactive Htranslate Hram Hsingle Hallow Hreject
    Hhart Hcache Hpaging Hsatp Hcontrols Hhartid Hlegal).
  destruct Hprovider as (translated & ttrans & twrite & _ & Hrelated & Hcache' & Hframe & Hwrite & Hstore & Hroute & _).
  pose proof (scalar_paging_registers_from_hart h entry eff Hhart Hpaging Hsatp) as Hregisters.
  destruct (sail_scalar_access_setup_from_pmm_profile board h entry mem true W8 rs imm
    Hhart Hstatus Hregisters HS Hpmm) as (t_info & t_addr & _ & Hinfo & Haddr & _).
  set (ai := {| ST.AccessInfo_eff_privilege := pmp_sail_priv eff;
    ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |}).
  assert (Hno_extra : forall T (error : ST.exception) st, handle T (SI.ExtraOutcome error) st = None).
  { intros T error [regs memory]. reflexivity. }
  pose proof (sail_vmem_write_explicit_fault handle Hno_extra (ST.Regidx rs)
    (@Sail.sign_extend' 12 64 imm) 8 ai (ST.Virtaddr va)
    (scalar_store_payload W8 value) (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
      scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va, sail_pc translated))
    (entry, mem) (entry, mem) (translated, mem) t_addr twrite Haddr Hwrite) as Hexplicit.
  assert (Hvirtual : sail_run handle
    (Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm) 8
      (scalar_store_payload W8 value) (ST.Store ST.Data) false false false)
    (entry, mem)
    (Values.Err (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
        sail_pc translated)) (ST.Virtaddr va)))
    (translated, mem) (t_info ++ t_addr ++ twrite)).
  { unfold Sail.vmem_write. eapply sail_run_bind; [exact Hinfo|].
    cbn beta. exact Hexplicit. }
  destruct (fp_rF_bits_runs reject_effects entry src) as (t_read & Hread).
  unfold eff in Hallow.
  unfold ScalarAccessBoardExactPmaTranslatedAlignedSigStoreDeviceFaultFromWalk.bus in Hroute.
  pose proof (R_hart_freg _ _ src Hhart) as Hfreg.
  change (value = sail_fread2 entry src) in Hfreg.
  rewrite <- Hfreg in Hread.
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    board mem _ _ _ _ _ _ Hread) as Hfread.
  assert (Hexec : sail_run handle (Sail.execute (scalar_sail_fp_store Fp64 imm rs src))
    (entry, mem)
    (Sail.with_excinst_offset
      (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg translated,
        scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) va,
        sail_pc translated)) (ST.Virtaddr va))
    (translated, mem) (t_read ++ t_info ++ t_addr ++ twrite)).
  { remember Fp64 as fmt eqn:Hfmt. destruct fmt; [discriminate|].
    cbn [scalar_sail_fp_store Sail.execute Sail.execute_STORE_FP
      scalar_fp_mem_width scalar_fp_access_width width_bytes_Z Sail.flen_bytes Z.leb].
    eapply sail_run_bind with (tr1 := []).
    - cbv [Sail.flen_bytes scalar_fp_mem_width scalar_fp_access_width width_bytes
        width_bytes_Z Z.of_nat Z.compare Nat.compare Z.leb Pos.compare
        Pos.compare_cont Pos.succ Pos.of_succ_nat ST.Defs.assert_exp'].
      constructor.
    -
    cbn beta. eapply sail_run_bind with (tr1 := t_read); [exact Hfread|].
    cbn beta zeta.
    rewrite <- (app_nil_r (t_info ++ t_addr ++ twrite)).
    eapply sail_run_bind with
      (m := Sail.vmem_write (ST.Regidx rs) (@Sail.sign_extend' 12 64 imm)
        (scalar_fp_mem_width Fp64)
        (TypeCasts.autocast (T := mword)
          (@subrange_vec_dec 64 value (scalar_fp_mem_width Fp64 * 8 - 1) 0))
        (ST.Store ST.Data) false false false)
      (k := fun outcome : result bool ST.ExecutionResult =>
        match outcome with
        | Values.Ok true => ST.returnM Sail.RETIRE_SUCCESS
        | Values.Ok false => Sail.internal_error "extensions/FD/fext_insts.sail" 324
            "store got false from vmem_write"
        | Values.Err error => ST.returnM error
        end)
      (tr1 := t_info ++ t_addr ++ twrite) (tr2 := []); [exact Hvirtual|constructor]. }
  exists translated, (t_read ++ t_info ++ t_addr ++ twrite).
  split; [exact Hexec|].
  split; [exact Hrelated|].
  split; [exact Hcache'|].
  split; [exact Hframe|].
  split.
  - unfold eff. rewrite Hallow. exact Hstore.
  - split.
    + unfold eff. rewrite Hallow. exact Hroute.
    + exists t_info, t_addr, twrite. exact Hvirtual.
Qed.
