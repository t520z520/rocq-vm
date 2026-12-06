(** * Clocked retirement of encoded RV64M instructions from a matched fetch *)
From Stdlib Require Import List ZArith.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM CLINT.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 Decode FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun HartStateEquiv LrScEquiv
  WfiBoundary XRegBridge MulEquiv_Macro MulEquiv_DivMacro
  ScalarAccessBoardPagedMul ScalarAccessBoardPagedDiv IrqEquivTimerProfile
  ScalarAccessBoardClockSchedule ScalarAccessBoardClockMisaProfile ScalarAccessBoardMisaProfile
  ScalarAccessBoardReservationProfile ScalarAccessBoardClockedIntWrite ScalarAccessBoardFetchReplay
  ScalarAccessBoardTranslationProfile ScalarAccessDirectTranslationCache SailPhysicalBus SailScalarPhysicalBus.

Open Scope Z_scope.

Inductive DecodedMulDiv :=
| DecodedMultiply (instruction : DecodedMul)
| DecodedDivide (instruction : DecodedDiv).

Definition mul_div_decoded_ok (instruction : DecodedMulDiv) : Prop :=
  match instruction with
  | DecodedMultiply c => mul_decoded_ok c
  | DecodedDivide _ => True
  end.

Definition encode_board_mul_div (instruction : DecodedMulDiv) rd : word32 :=
  match instruction with
  | DecodedMultiply c => encode_board_mul c rd
  | DecodedDivide c => encode_board_div c rd
  end.

Definition vm_mul_div_instr (instruction : DecodedMulDiv) rd : Instr :=
  match instruction with
  | DecodedMultiply c => vm_mul_instr c rd
  | DecodedDivide c => vm_div_instr c rd
  end.

Definition sail_mul_div_instr (instruction : DecodedMulDiv) rd : ST.instruction :=
  match instruction with
  | DecodedMultiply c => sail_mul c rd
  | DecodedDivide c => sail_div c rd
  end.

Definition mul_div_value (instruction : DecodedMulDiv) h : word64 :=
  match instruction with
  | DecodedMultiply c => mul_value c h
  | DecodedDivide c => div_value c h
  end.

Theorem scalar_sail_board_dispatch_mul_div `{FloatOps}
    sys h s step_no txns (instruction : DecodedMulDiv) rd raw tlb ic :
  let board := sail_rva20s64_board_config 0x80000000 in
  let cfg := board_to_platform_cfg board 0 in
  let irqs := derive_irqs board sys 0 in
  let mtime := clint_mtime (sys_clint sys) in
  R_scalar_board_reservation_boundary sys h s ->
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  mul_div_decoded_ok instruction ->
  raw = encode_board_mul_div instruction rd ->
  scalar_board_fetch_replay sys h txns (FetchOk 4 raw (decode32 raw) tlb ic) (ST.F_Base raw) tlb ->
  exists sys' h' s',
    scalar_board_clocked_macro_execution board step_no sys h s sys' h' s' /\
    R_wfi_boundary h' s' /\ R_sail_reservation (hart_reservation h') s'.
Proof.
  intros board cfg irqs mtime Hprofile Hwait Hnone Hvalid Hraw Hreplay.
  pose proof (proj1 Hreplay) as Htrace.
  pose proof (scalar_board_reachable_profile_misa sys h s (proj1 Hprofile)) as Hmisa.
  assert (Hsource_decode : decode32 raw = Some (vm_mul_div_instr instruction rd)).
  { rewrite Hraw. destruct instruction as [c|c]; cbn [mul_div_decoded_ok encode_board_mul_div vm_mul_div_instr
      sail_mul_div_instr mul_div_value] in Hvalid |- *.
    - exact (ScalarAccessBoardPagedMul.board_mul_decode_source c rd Hvalid).
    - exact (ScalarAccessBoardPagedDiv.board_div_decode_source c rd). }
  pose proof (scalar_board_fetch_replay_base_run sys h txns raw tlb ic Hreplay) as Hfetch.
  assert (Hdecode : forall fetched,
    ST.register_lookup sail_r_misa fetched = ST.register_lookup sail_r_misa s ->
    exists trace, sail_run (with_registers reject_effects) (Sail.ext_decode raw)
      fetched (sail_mul_div_instr instruction rd) fetched trace).
  { intros fetched Hmf. rewrite Hraw. destruct instruction as [c|c]; cbn [mul_div_decoded_ok encode_board_mul_div vm_mul_div_instr
      sail_mul_div_instr mul_div_value] in Hvalid |- *.
    - apply ScalarAccessBoardPagedMul.board_mul_decode_sail; [exact Hvalid|].
      now rewrite Hmf, Hmisa.
    - apply ScalarAccessBoardPagedDiv.board_div_decode_sail. rewrite Hmf, Hmisa.
      apply bv_eq. reflexivity. }
  assert (Hexecute : forall body, R_hart (set_icache (set_tlb h tlb) ic) body -> exists trace,
    sail_run (with_registers reject_effects) (Sail.execute (sail_mul_div_instr instruction rd))
      body Sail.RETIRE_SUCCESS (sail_xwrite body rd (mul_div_value instruction h)) trace).
  { intros body Hr.
    pose proof (R_hart_xregs _ _ Hr) as Hx. destruct instruction as [c|c]; cbn [mul_div_decoded_ok encode_board_mul_div vm_mul_div_instr
      sail_mul_div_instr mul_div_value] in Hvalid |- *.
    - now apply execute_mul_body.
    - now apply execute_div_body. }
  assert (Hsource :
    fetch_instr_direct cfg h txns (FetchOk 4 raw (Some (vm_mul_div_instr instruction rd)) tlb ic) ->
    hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
      (fun outcome event => (outcome, event)) cfg irqs mtime h (HRetired, HBus txns)
      (retire_to (write_xreg (set_icache (set_tlb h tlb) ic) rd (mul_div_value instruction h))
        (bv_add_Z (hart_pc h) 4))).
  { intro Hf. eapply StepUsing_IntALU; [exact Hwait|exact Hnone|exact Hf|].
    destruct instruction as [c|c]; destruct c; cbn [vm_mul_div_instr vm_mul_instr vm_div_instr
      mul_div_value mul_value div_value];
      first [ (right; right; right; right; left; do 3 eexists; now split)
            | (right; right; right; right; right; left; do 3 eexists; now split) ]. }
  destruct (scalar_sail_board_clocked_base_write_from_fetch 0x80000000 sys h s step_no raw
    (vm_mul_div_instr instruction rd) (sail_mul_div_instr instruction rd) rd (mul_div_value instruction h)
    tlb ic txns Hprofile Hwait Hnone Hsource_decode Hfetch Hdecode Hexecute Hsource Htrace)
    as (s' & trace & _ & _ & _ & Hround & [_ Hreservation] & Hsaved).
  eexists _, _, s'. exact (conj Hround (conj Hsaved Hreservation)).
Qed.
