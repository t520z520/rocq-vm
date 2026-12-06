(** * Raw clocked board dispatch for the 7 Zba register instructions *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Decode IntArith Sv39 FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary FenceEquiv IrqEquivTimerProfile Bitfield MemComposition BExtEquiv_Zba
  ScalarAccessBaseRegisterDecodeComplete ScalarAccessZbaDecode ScalarAccessZbaDecodeUw
  ScalarAccessBoardZba ScalarAccessBoardClockSchedule ScalarAccessBoardReservationProfile
  ScalarAccessBoardFetchReplay ScalarAccessBoardTranslationProfile
  ScalarAccessBoardClockedIntWrite ScalarAccessDirectTranslationCache
  SailPhysicalBus SailScalarPhysicalBus.

Import ListNotations.
Open Scope Z_scope.

Definition scalar_zba_register_op (op : BitmanipBinOp) : Prop :=
  op = BmSH1ADD \/ op = BmSH2ADD \/ op = BmSH3ADD \/
  op = BmADDUW \/ op = BmSH1ADDUW \/ op = BmSH2ADDUW \/ op = BmSH3ADDUW.

Local Lemma scalar_zba_raw_encode uw shift raw :
  bv_extract 0 7 raw = zba_register_opcode uw ->
  bv_extract 25 7 raw = zba_register_funct7 uw shift ->
  bv_extract 12 3 raw = zba_register_funct3 shift ->
  encode_zba_register uw shift (bv_extract 15 5 raw) (bv_extract 20 5 raw) (bv_extract 7 5 raw) = raw.
Proof.
  intros Hop Hf7 Hf3. unfold encode_zba_register.
  rewrite <- Hop, <- Hf7, <- Hf3.
  apply ScalarAccessBaseRegisterDecodeComplete.scalar_base_reg_word_fields.
Qed.

Lemma scalar_zba_raw_decode raw op rd rs1 rs2 :
  (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/ bv_extract 0 7 raw = Z_to_bv 7 0x3b) ->
  decode32 raw = Some (I_Bitmanip op rd rs1 rs2) ->
  scalar_zba_register_op op ->
  exists (uw : bool) shift,
    (if uw then vm_brop_zba_rtypeuw shift op else vm_brop_zba_rtype shift op) /\
    raw = encode_zba_register uw shift rs1 rs2 rd.
Proof.
  intros Hop Hdecode Hkind.
  set (funct7 := bv_unsigned (bv_extract 25 7 raw)).
  set (funct3 := bv_unsigned (bv_extract 12 3 raw)).
  assert (Hf3_bound : 0 <= funct3 < 8) by exact (bv_unsigned_in_range 3 (bv_extract 12 3 raw)).
  assert (Hf3_cases : funct3 = 0 \/ funct3 = 1 \/ funct3 = 2 \/ funct3 = 3 \/
                      funct3 = 4 \/ funct3 = 5 \/ funct3 = 6 \/ funct3 = 7) by lia.
  destruct Hop as [Hop|Hop].
  - assert (Hopcode : bv_unsigned (bv_extract 0 7 raw) = 0x33) by now rewrite Hop.
    unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite Hopcode in Hdecode.
    fold funct7 funct3 in Hdecode.
    destruct (bool_decide (funct7 = 0x00)) eqn:E00; [|
      destruct (bool_decide (funct7 = 0x20)) eqn:E20; [|
      destruct (bool_decide (funct7 = 0x01)) eqn:E01; [|
      destruct (bool_decide (funct7 = 0x05)) eqn:E05; [|
      destruct (bool_decide (funct7 = 0x10)) eqn:E10; [|
      destruct (bool_decide (funct7 = 0x14)) eqn:E14; [|
      destruct (bool_decide (funct7 = 0x24)) eqn:E24; [|
      destruct (bool_decide (funct7 = 0x30)) eqn:E30; [|
      destruct (bool_decide (funct7 = 0x34)) eqn:E34]]]]]]]].
    all: try discriminate Hdecode.
    all: try (destruct (bool_decide (funct3 = 1)); inversion Hdecode; subst;
      destruct Hkind as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]; discriminate Hk).
    all: try (destruct Hf3_cases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; try discriminate Hdecode;
      inversion Hdecode; subst;
      destruct Hkind as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]; discriminate Hk).
    apply bool_decide_eq_true in E10.
    destruct Hf3_cases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; try discriminate Hdecode;
      inversion Hdecode; subst op rd rs1 rs2.
    + exists false, zba_sh1. split; [left; now split|].
      symmetry. apply scalar_zba_raw_encode;
        [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
    + exists false, zba_sh2. split; [right; left; now split|].
      symmetry. apply scalar_zba_raw_encode;
        [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
    + exists false, zba_sh3. split; [right; right; now split|].
      symmetry. apply scalar_zba_raw_encode;
        [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
  - assert (Hopcode : bv_unsigned (bv_extract 0 7 raw) = 0x3b) by now rewrite Hop.
    unfold decode32 in Hdecode. cbn beta zeta in Hdecode. rewrite Hopcode in Hdecode.
    fold funct7 funct3 in Hdecode.
    destruct (bool_decide (funct7 = 0x00)) eqn:E00; [|
      destruct (bool_decide (funct7 = 0x20)) eqn:E20; [|
      destruct (bool_decide (funct7 = 0x01)) eqn:E01; [|
      destruct (bool_decide (funct7 = 0x04)) eqn:E04; [|
      destruct (bool_decide (funct7 = 0x10)) eqn:E10; [|
      destruct (bool_decide (funct7 = 0x30)) eqn:E30]]]]].
    all: try discriminate Hdecode.
    all: try (destruct Hf3_cases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
      rewrite Hf in Hdecode; try discriminate Hdecode;
      inversion Hdecode; subst;
      destruct Hkind as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]; discriminate Hk).
    + apply bool_decide_eq_true in E04.
      destruct Hf3_cases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
        rewrite Hf in Hdecode; try discriminate Hdecode.
      * inversion Hdecode; subst op rd rs1 rs2.
        exists true, zba_sh0. split; [left; now split|].
        symmetry. apply scalar_zba_raw_encode;
          [exact Hop | apply bv_eq; exact E04 | apply bv_eq; exact Hf].
      * destruct (bool_decide (bv_unsigned (bv_extract 20 5 raw) = 0)); discriminate Hdecode.
    + apply bool_decide_eq_true in E10.
      destruct Hf3_cases as [Hf|[Hf|[Hf|[Hf|[Hf|[Hf|[Hf|Hf]]]]]]];
        rewrite Hf in Hdecode; try discriminate Hdecode;
        inversion Hdecode; subst op rd rs1 rs2.
      * exists true, zba_sh1. split; [right; left; now split|].
        symmetry. apply scalar_zba_raw_encode;
          [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
      * exists true, zba_sh2. split; [right; right; left; now split|].
        symmetry. apply scalar_zba_raw_encode;
          [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
      * exists true, zba_sh3. split; [right; right; right; now split|].
        symmetry. apply scalar_zba_raw_encode;
          [exact Hop | apply bv_eq; exact E10 | apply bv_eq; exact Hf].
Qed.

Theorem scalar_sail_board_dispatch_zba `{FloatOps}
    sys h s step_no txns raw op rd rs1 rs2 tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  (bv_extract 0 7 raw = Z_to_bv 7 0x33 \/ bv_extract 0 7 raw = Z_to_bv 7 0x3b) ->
  decode32 raw = Some (I_Bitmanip op rd rs1 rs2) ->
  scalar_zba_register_op op ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime Hprofile Hwait Hnone Hop Hdecode Hkind Hreplay.
  destruct (scalar_zba_raw_decode raw op rd rs1 rs2 Hop Hdecode Hkind)
    as (uw & shift & Hvalid & Hraw).
  subst raw.
  set (raw := encode_zba_register uw shift rs1 rs2 rd) in *.
  set (sail_insn := if uw
    then ST.ZBA_RTYPEUW (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)
    else ST.ZBA_RTYPE (ST.Regidx rs2, ST.Regidx rs1, ST.Regidx rd, shift)).
  set (value := eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2)).
  destruct (zba_register_decoders_agree uw shift op rs1 rs2 rd Hvalid) as [Hvm Hsail].
  pose proof (proj1 Hreplay) as Htrace.
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  assert (Hsail_decode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched sail_insn fetched trace).
  { intros fetched _. unfold raw. rewrite Hsail. exists []. constructor. }
  assert (Hexec_kind : R_scalar_zba_register rs1 rs2 rd op sail_insn).
  { destruct uw; [exact (@ScalarZbaRegisterUW rs1 rs2 rd shift op Hvalid)
                 |exact (@ScalarZbaRegister rs1 rs2 rd shift op Hvalid)]. }
  assert (Hsource_step :
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (I_Bitmanip op rd rs1 rs2)) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd value) (bv_add_Z (hart_pc h) 4))).
  { intro Hsource. eapply StepUsing_IntALU; [exact Hwait | exact Hnone | exact Hsource |].
    right. right. right. right. right. right. left.
    exists op, rs1, rs2. split; reflexivity. }
  destruct (scalar_sail_board_clocked_base_write_from_fetch 0x80000000 sys h s step_no raw
    (I_Bitmanip op rd rs1 rs2) sail_insn rd value tlb ic txns
    Hprofile Hwait Hnone Hvm Hfetch Hsail_decode
    (fun body Hb => sail_scalar_execute_zba_register reject_effects h body
      rs1 rs2 rd op sail_insn Hexec_kind (R_hart_xregs _ _ Hb))
    Hsource_step Htrace)
    as (s' & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
