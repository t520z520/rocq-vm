(** * Early access fault from a misaligned generated AMO.W or AMO.D *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords MachineWord.
From RocqVM.Base Require Import Types Platform.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  SailPostlude PCBridge ClockBridge MemComposition AmoEquivRam ScalarAccessAmoExecute
  SailPhysicalBus SailScalarPhysicalBus ScalarAccessOrdinaryTrapHandler.

Import ListNotations.
Open Scope Z_scope.

Lemma sail_amo_misaligned_policy sop aq rl :
  Sail.plat_misaligned_exception (sail_amo_access sop aq rl) false =
  Some ST.AccessFault.
Proof. reflexivity. Qed.

Lemma sail_atomic_vaddr_misaligned addr aw :
  is_aligned addr (atomic_width_to_access aw) = false ->
  Sail.is_aligned_vaddr (ST.Virtaddr addr)
    (width_bytes_Z (atomic_width_to_access aw)) = false.
Proof.
  unfold is_aligned, Sail.is_aligned_vaddr.
  intro H. apply bool_decide_eq_false_1 in H.
  assert (Hu : @uint 64 addr = bv_unsigned addr).
  { unfold uint, MachineWord.MachineWord.word_to_N. cbn. rewrite Z2N.id; [reflexivity | apply bv_unsigned_in_range]. }
  rewrite Hu, Z.rem_mod_nonneg.
  - now apply Z.eqb_neq.
  - apply bv_unsigned_in_range.
  - destruct aw; [change (0 < 4) | change (0 < 8)]; lia.
Qed.

Local Ltac scalar_amo_fault_reduce :=
  repeat first
    [ progress cbn beta iota zeta
    | progress rewrite mr_lift_return
    | progress rewrite mr_bind_return
    | progress rewrite mr_bind_returnm
    | progress rewrite mr_seq_return
    | progress rewrite ScalarAccessAmoExecute.scalar_amo_bind0 ].

Local Ltac scalar_amo_fault_lift_direct no_extra H :=
  first
    [ eapply run_lift_then_catch; [exact no_extra | exact H |]
    | eapply run_lift_then_catch2; [exact no_extra | exact H |]
    | eapply run_lift_then_catch3; [exact no_extra | exact H |]
    | eapply MemComposition.run_lift_then_catch4; [exact no_extra | exact H |] ].

Local Ltac scalar_amo_fault_lift no_extra H :=
  first
    [ scalar_amo_fault_lift_direct no_extra H
    | eapply MemComposition.sail_run_catch_bind_assoc;
      scalar_amo_fault_lift_direct no_extra H ];
  scalar_amo_fault_reduce.

(** The generated platform raises an access fault before translating or
    announcing a misaligned AMO. The only runs after address preparation
    are the privilege read and exception reporting. *)
Theorem scalar_sail_execute_amo_misaligned {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    (op : AmoOp) aq rl rs1 rs2 rd width ai va priv outcome
    initial informed addressed final ti ta tp tfault :
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  (width = 4 \/ width = 8) ->
  Sail.is_aligned_vaddr va width = false ->
  sail_run handle (Sail.default_access_info access) initial ai informed ti ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    informed (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    addressed priv addressed tp ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) (Sail.bits_of_virtaddr va) ai)
    addressed outcome final tfault ->
  sail_run handle
    (Sail.execute_AMO sop aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd))
    initial outcome final (ti ++ ta ++ tp ++ tfault)%list.
Proof.
  intros sop access Hwidth Halign Hinfo Haddr Hpriv Hfault.
  unfold Sail.execute_AMO. fold access.
  assert (Hassert : Z.leb width (Sail.xlen_bytes * 2) = true) by
    (destruct Hwidth as [-> | ->]; reflexivity).
  rewrite Hassert, ScalarAccessAmoExecute.scalar_amo_assert_true. scalar_amo_fault_reduce.
  scalar_amo_fault_lift no_extra Hinfo.
  scalar_amo_fault_lift no_extra Haddr.
  scalar_amo_fault_lift no_extra Hpriv.
  rewrite ScalarAccessAmoExecute.scalar_amo_before_disabled. scalar_amo_fault_reduce.
  rewrite Halign. change (ST.not false) with true. scalar_amo_fault_reduce.
  try rewrite sail_amo_misaligned_policy. scalar_amo_fault_reduce.
  rewrite <- (app_nil_r tfault).
  scalar_amo_fault_lift no_extra Hfault.
  change (sail_run handle (ST.returnM outcome) final outcome final []).
  constructor.
Qed.

(** The board report carries the ordinary store access-fault context at
    the original virtual address and uses the current instruction PC. *)
Theorem scalar_sail_board_execute_amo_misaligned bcfg s mem op aq rl rs1 rs2 rd aw ai
    (addr : vaddr) ti ta :
  let handle := sail_scalar_physical_effects bcfg in
  let access := sail_amo_access (sail_amoop_of_vm op) aq rl in
  let bytes := width_bytes_Z (atomic_width_to_access aw) in
  let ctx := scalar_address_exception_context (ST.E_SAMO_Access_Fault tt) addr in
  is_aligned addr (atomic_width_to_access aw) = false ->
  Sail.access_is_gva ai = false ->
  sail_run handle (Sail.default_access_info access) (s, mem) ai (s, mem) ti ->
  sail_run handle
    (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai bytes)
    (s, mem) (ST.Ext_DataAddr_OK (ST.Virtaddr addr)) (s, mem) ta ->
  exists tp tfault, sail_run handle
    (Sail.execute_AMO (sail_amoop_of_vm op) aq rl (ST.Regidx rs2) (ST.Regidx rs1) bytes (ST.Regidx rd))
    (s, mem) (ST.Trap (ST.register_lookup ClockBridge.sail_priv_reg s, ctx, sail_pc s))
    (s, mem) (ti ++ ta ++ tp ++ tfault)%list.
Proof.
  intros handle access bytes ctx Halign Hgva Hinfo Haddr.
  set (priv := ST.register_lookup ClockBridge.sail_priv_reg s).
  set (outcome := ST.Trap (priv, ctx, sail_pc s)).
  assert (Hwidth : bytes = 4 \/ bytes = 8) by (destruct aw; [left | right]; reflexivity).
  assert (Hpriv : exists tp, sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    (s, mem) priv (s, mem) tp).
  { eexists. eapply SailRunNext with (v := priv) (s1 := (s, mem));
      [reflexivity | constructor]. }
  destruct Hpriv as [tp Hpriv].
  assert (Hfault : exists tfault, sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) addr ai)
    (s, mem) outcome (s, mem) tfault).
  { unfold Sail.memory_exception, Sail.mem_exception_context. rewrite Hgva.
    unfold Sail.trap, outcome, ctx, priv, ClockBridge.sail_priv_reg, sail_pc.
    eexists. econstructor; [reflexivity |]. econstructor; [reflexivity | constructor]. }
  destruct Hfault as [tfault Hfault].
  exists tp, tfault.
  exact (scalar_sail_execute_amo_misaligned handle
    ltac:(intros T e [regs memory]; reflexivity)
    op aq rl rs1 rs2 rd bytes ai (ST.Virtaddr addr) priv outcome
    (s, mem) (s, mem) (s, mem) (s, mem) ti ta tp tfault
    Hwidth (sail_atomic_vaddr_misaligned addr aw Halign) Hinfo Haddr Hpriv Hfault).
Qed.

(** In the source the same access fault carries the unchanged fetch bus
    trace, since the instruction raises it before translating the address. *)
Theorem scalar_source_amo_misaligned_direct `{FloatOps}
    cfg irqs mtime h txns len raw tlb ic aw op aq rl rd rs1 rs2 :
  let addr := read_xreg h rs1 in
  let code := exception_code ExcStoreAccessFault in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h txns
    (FetchOk len raw (Some (I_AMO aw op aq rl rd rs1 rs2)) tlb ic) ->
  is_aligned addr (atomic_width_to_access aw) = false ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h (HTrap false code addr, HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false code addr).
Proof.
  intros addr code Hwait Hnone Hfetch Halign.
  refine (@StepUsing_AtomicMisaligned H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h txns len raw tlb ic (I_AMO aw op aq rl rd rs1 rs2) aw rs1 ExcStoreAccessFault
    Hwait Hnone Hfetch _ Halign).
  right. right. now exists op, aq, rl, rd, rs2.
Qed.
