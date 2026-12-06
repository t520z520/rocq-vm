(** * Bare W8 LR from the generated checked read to the public virtual read *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast Hart FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailScalarPhysicalBus ScalarAccessBoardLrTranslateRead
  ScalarAccessBoardLrVirtual ScalarAccessBoardLrVmemRead ScalarAccessPaging.
From RocqVMProofs.SailEquiv Require Import SailPhysicalBus PmpEquiv
  ScalarAccessBoardLrCheckedRead HartStateEquiv ScalarAccessPmaRangeComposition
  LrScEquiv ScalarAccessBoardLrReservationState.
From RocqVMProofs.SailEquiv Require Import XRegBridge ScalarAccessLoadState AmoEquiv_Op.

Import ListNotations.
Open Scope Z_scope.

(** A Bare LR.W/LR.D access with equal virtual and physical addresses. The
    caller supplies the concrete policy/setup runs and the reservation event;
    this theorem composes them into actual generated [Sail.vmem_read]. *)
Theorem scalar_sail_board_bare_lr_vmem_read_w8 `{FloatOps}
    bcfg h cs priv s mem pa aq rl ai rs1 current_priv post_priv
    tread tinfo taddr tpriv tpaging tpost :
  R_hart h s ->
  scalar_paging_registers cs priv s ->
  translation_active cs priv = false ->
  ai = {| ST.AccessInfo_eff_privilege := pmp_sail_priv priv;
          ST.AccessInfo_pmlen := 0; ST.AccessInfo_as_guest := false |} ->
  paddr_valid pa = true ->
  is_aligned pa W8 = true ->
  (forall T (e : ST.exception) st,
    sail_scalar_physical_effects bcfg T (SI.ExtraOutcome e) st = None) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.checked_mem_read (ST.LoadReserved (aq, rl, ST.Data)) ST.PBMT_PMA
      (pmp_sail_priv priv) (ST.Physaddr pa) 8 aq (aq && rl) true false)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, tt))
    (s, mem) tread ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.default_access_info (ST.LoadReserved (aq, rl, ST.Data)))
    (s, mem) ai (s, mem) tinfo ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64)
      (ST.LoadReserved (aq, rl, ST.Data)) ai 8)
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr pa)) (s, mem) taddr ->
  sail_run (sail_scalar_physical_effects bcfg)
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) current_priv (s, mem) tpriv ->
  Sail.match_memory_trigger_before current_priv
    (ST.TriggerAddress (ST.TriggerAddress_Load, Sail.bits_of_virtaddr (ST.Virtaddr pa), 8))
    (Sail.access_is_gva ai) = ST.returnM None ->
  Sail.is_aligned_vaddr (ST.Virtaddr pa) 8 = true ->
  Sail.split_on_page_boundary (Sail.bits_of_virtaddr (ST.Virtaddr pa)) 8 = ST.returnM (8, 0) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.is_vmem_active (ST.AccessInfo_eff_privilege ai))
    (s, mem) false (s, mem) tpaging ->
  sail_run (sail_scalar_physical_effects bcfg)
    (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (scalar_sail_set_reservation s (Some pa), mem)
    post_priv (scalar_sail_set_reservation s (Some pa), mem) tpost ->
  Sail.match_memory_trigger_after post_priv
    (ST.TriggerLoadData (@existT Z
      (fun width => (mword 64 * mword (8 * width) * Z)%type) 8
      (Sail.bits_of_virtaddr (ST.Virtaddr pa),
       scalar_sail_lr_ram_read_value (sail_main_ram mem) pa, 8)))
    (Sail.access_is_gva ai) = ST.returnM tt ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.vmem_read (ST.Regidx rs1) (Sail.zeros' 64) 8
      (ST.LoadReserved (aq, rl, ST.Data)) aq (aq && rl) true)
    (s, mem)
    (Values.Ok (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa))
    (scalar_sail_set_reservation s (Some pa), mem) trace /\
  R_hart (set_reservation h (Some pa)) (scalar_sail_set_reservation s (Some pa)) /\
  R_sail_reservation (hart_reservation (set_reservation h (Some pa)))
    (scalar_sail_set_reservation s (Some pa)).
Proof.
  intros Hrelated Hprofile Hbare Hai Hvalid Haligned_source Hnoextra Hchecked
    Hinfo Haddr Hpriv Hbefore Halign Hsplit Hpaging Hpost Hafter.
  destruct (sail_aligned_lr_installs_related_reservation h s pa AW8
    Hrelated Hvalid Haligned_source) as [treserve [Hreserve [Hrelated_res Hsail_res]]].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hreserve) as Hreserve_board.
  destruct (sail_board_bare_lr_translate_and_read_value_w8_from_profile
    bcfg cs priv s mem pa aq rl tread Hprofile Hbare Hchecked)
    as [ttranslate Htranslate].
  rewrite <- Hai in Htranslate.
  destruct (sail_vmem_read_addr_reserved_single_fragment
    (sail_scalar_physical_effects bcfg) Hnoextra (ST.Virtaddr pa) W8 ai aq rl
    (ST.Physaddr pa) (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa)
    (s, mem) (s, mem) (scalar_sail_set_reservation s (Some pa), mem)
    current_priv post_priv false
    8 0 tpriv tpaging ttranslate treserve tpost
    Hpriv Hbefore Halign Hsplit Hpaging Htranslate Hreserve_board Hpost Hafter)
    as [tread_addr [Haddr_read Htrace]].
  pose proof (sail_vmem_read_lr_success (sail_scalar_physical_effects bcfg)
    Hnoextra (ST.Regidx rs1) (Sail.zeros' 64) 8 aq rl (ST.Virtaddr pa)
    (scalar_sail_lr_ram_read_value (sail_main_ram mem) pa)
    (s, mem) ai (s, mem) (scalar_sail_set_reservation s (Some pa), mem)
    tinfo taddr tread_addr
    Hinfo Haddr Haddr_read) as Hrun.
  exists (tinfo ++ taddr ++ tread_addr). split; [exact Hrun |].
  split; assumption.
Qed.

(** Generated LOADRES retirement from the prepared Bare LR read. The result
    register run is the concrete Sail write; R_hart then relates it to the
    source register write, using identity of W8 sign extension. *)
Theorem scalar_sail_board_lr_execute_loadres_w8_from_vmem
    `{FloatOps} bcfg h s mem pa aq rl rs1 rd (data : mword 64) tread :
  R_hart (set_reservation h (Some pa))
    (scalar_sail_set_reservation s (Some pa)) ->
  sail_run (sail_scalar_physical_effects bcfg)
    (Sail.vmem_read (ST.Regidx rs1) (Sail.zeros' 64) 8
      (ST.LoadReserved (aq, rl, ST.Data)) aq (aq && rl) true)
    (s, mem) (Values.Ok data)
    (scalar_sail_set_reservation s (Some pa), mem) tread ->
  exists trace, sail_run (sail_scalar_physical_effects bcfg)
    (Sail.execute_LOADRES aq rl (ST.Regidx rs1) 8 (ST.Regidx rd))
    (s, mem) Sail.RETIRE_SUCCESS
    (sail_xwrite (scalar_sail_set_reservation s (Some pa)) rd data, mem) trace /\
  R_hart (write_xreg (set_reservation h (Some pa)) rd data)
    (sail_xwrite (scalar_sail_set_reservation s (Some pa)) rd data).
Proof.
  intros Hprepared Hvmem.
  set (prepared := scalar_sail_set_reservation s (Some pa)).
  destruct (sail_wX_bits_runs reject_effects prepared rd
    (Sail.sign_extend' 64 data)) as [tw Hwrite_small].
  pose proof (ScalarAccessPmaRangeComposition.scalar_register_run_embeds_into_physical
    bcfg mem _ _ _ _ _ _ Hwrite_small) as Hwrite.
  destruct (sail_execute_LOADRES_from_mem
    (sail_scalar_physical_effects bcfg) (s, mem) (prepared, mem)
    (sail_xwrite prepared rd (Sail.sign_extend' 64 data), mem)
    aq rl rs1 8 rd data tread tw
    ltac:(reflexivity) Hvmem Hwrite) as [trace Hexecute].
  assert (Hsign : Sail.sign_extend' 64 data = data) by apply sail_sext64_identity.
  pose proof (R_hart_write_xreg (set_reservation h (Some pa)) prepared rd
    data Hprepared) as Hrelated_write.
  unfold prepared in *. rewrite Hsign in Hexecute.
  exists trace. split; [exact Hexecute | exact Hrelated_write].
Qed.
