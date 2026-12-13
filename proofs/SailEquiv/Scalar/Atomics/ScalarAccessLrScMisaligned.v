(** * Early generated access faults for misaligned load-reserved and store-conditional *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast CSR Hart Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemComposition ScalarAccessAmoExecute ScalarAccessExecuteStore.

Import ListNotations.
Open Scope Z_scope.

Local Ltac scalar_atomic_misaligned_reduce :=
  repeat first
    [ progress cbn beta iota zeta
    | progress rewrite mr_lift_return
    | progress rewrite mr_bind_return
    | progress rewrite mr_bind_returnm
    | progress rewrite mr_seq_return
    | progress rewrite ScalarAccessAmoExecute.scalar_amo_bind0 ].

Local Ltac scalar_atomic_misaligned_lift no_extra H :=
  first
    [ eapply run_lift_then_catch; [exact no_extra | exact H |]
    | eapply run_lift_then_catch2; [exact no_extra | exact H |]
    | eapply run_lift_then_catch3; [exact no_extra | exact H |]
    | eapply MemComposition.run_lift_then_catch4; [exact no_extra | exact H |] ];
  scalar_atomic_misaligned_reduce.

Lemma scalar_sail_lr_misaligned_policy aq rl :
  Sail.plat_misaligned_exception (ST.LoadReserved (aq, rl, ST.Data)) true =
    Some ST.AccessFault.
Proof. reflexivity. Qed.

Theorem sail_vmem_lr_misaligned {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aq rl va width ai st mid final priv tpriv tfault outcome :
  Sail.is_aligned_vaddr va width = false ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) st priv mid tpriv ->
  sail_run handle (Sail.memory_exception (ST.E_Load_Access_Fault tt) (Sail.bits_of_virtaddr va) ai)
    mid outcome final tfault ->
  sail_run handle (Sail.vmem_read_addr va width
    (ST.LoadReserved (aq, rl, ST.Data)) ai aq (andb aq rl) true)
    st (Values.Err outcome) final (tpriv ++ tfault).
Proof.
  intros Halign Hpriv Hfault.
  unfold Sail.vmem_read_addr.
  change (Bool.eqb true (Sail.is_load_reserved (ST.LoadReserved (aq, rl, ST.Data)))) with true.
  rewrite MemComposition.assert_exp_true_returns_defs. try rewrite MemComposition.mr_seq_return_defs.
  scalar_atomic_misaligned_lift no_extra Hpriv.
  rewrite ScalarAccessAmoExecute.scalar_amo_before_disabled. scalar_atomic_misaligned_reduce.
  rewrite Halign. change (ST.not false) with true.
  scalar_atomic_misaligned_reduce.
  rewrite scalar_sail_lr_misaligned_policy. scalar_atomic_misaligned_reduce.
  rewrite <- (app_nil_r tfault).
  scalar_atomic_misaligned_lift no_extra Hfault.
  constructor.
Qed.

Lemma scalar_sail_sc_misaligned_policy aq rl :
  Sail.plat_misaligned_exception (ST.StoreConditional (aq, rl, ST.Data)) true =
    Some ST.AccessFault.
Proof. reflexivity. Qed.

Theorem sail_vmem_sc_misaligned {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aq rl va width data ai st mid final priv tpriv tfault outcome :
  Sail.is_aligned_vaddr va width = false ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) st priv mid tpriv ->
  sail_run handle (Sail.memory_exception (ST.E_SAMO_Access_Fault tt) (Sail.bits_of_virtaddr va) ai)
    mid outcome final tfault ->
  sail_run handle (Sail.vmem_write_addr va width data
    (ST.StoreConditional (aq, rl, ST.Data)) ai (andb aq rl) rl true)
    st (Values.Err outcome) final (tpriv ++ tfault).
Proof.
  intros Halign Hpriv Hfault.
  unfold Sail.vmem_write_addr.
  change (Bool.eqb true (Sail.is_store_conditional (ST.StoreConditional (aq, rl, ST.Data)))) with true.
  rewrite MemComposition.assert_exp_true_returns_defs. try rewrite MemComposition.mr_seq_return_defs.
  scalar_atomic_misaligned_lift no_extra Hpriv.
  rewrite ScalarAccessAmoExecute.scalar_amo_before_disabled. scalar_atomic_misaligned_reduce.
  rewrite Halign. change (ST.not false) with true.
  scalar_atomic_misaligned_reduce.
  rewrite scalar_sail_sc_misaligned_policy. scalar_atomic_misaligned_reduce.
  rewrite <- (app_nil_r tfault).
  scalar_atomic_misaligned_lift no_extra Hfault.
  constructor.
Qed.

Theorem sail_execute_lr_misaligned {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aq rl rs1 rd aw va ai st addressed mid final priv tinfo taddr tpriv tfault outcome :
  let width := width_bytes_Z (atomic_width_to_access aw) in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  Sail.is_aligned_vaddr va width = false ->
  sail_run handle (Sail.default_access_info access) st ai st tinfo ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    st (ST.Ext_DataAddr_OK va) addressed taddr ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege)) addressed priv mid tpriv ->
  sail_run handle (Sail.memory_exception (ST.E_Load_Access_Fault tt) (Sail.bits_of_virtaddr va) ai)
    mid outcome final tfault ->
  exists trace,
    sail_run handle (Sail.execute_LOADRES aq rl (ST.Regidx rs1) width (ST.Regidx rd))
      st (Sail.with_excinst_offset outcome va) final trace.
Proof.
  intros width access Halign Hinfo Haddr Hpriv Hfault.
  assert (Hvmem : sail_run handle
      (Sail.vmem_read (ST.Regidx rs1) (Sail.zeros' 64) width access aq (andb aq rl) true)
      st (Values.Err (Sail.with_excinst_offset outcome va)) final
      (tinfo ++ taddr ++ (tpriv ++ tfault) ++ [])).
  { unfold Sail.vmem_read. eapply sail_run_bind; [exact Hinfo |].
    unfold Sail.vmem_read_explicit.
    eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
    cbn beta iota zeta. rewrite mr_bind_return.
    pose proof (sail_vmem_lr_misaligned handle no_extra aq rl va width ai addressed mid final
      priv tpriv tfault outcome Halign Hpriv Hfault) as Hread.
    eapply run_lift_then_catch; [exact no_extra |exact Hread|constructor]. }
  assert (Hassert : Z.leb width Sail.xlen_bytes = true) by (destruct aw; reflexivity).
  unfold Sail.execute_LOADRES.
  rewrite Hassert, ScalarAccessAmoExecute.scalar_amo_assert_true.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
  eexists. eapply sail_run_bind; [exact Hvmem | constructor].
Qed.

Theorem sail_vmem_write_sc_misaligned {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    rs offset w aq rl va ai data st addressed final outcome ti ta tw :
  let kind := ST.StoreConditional (aq, rl, ST.Data) in
  let width := width_bytes_Z w in
  sail_run handle (Sail.default_access_info kind) st ai st ti ->
  sail_run handle (Sail.get_transformed_data_addr rs offset kind ai width)
    st (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_write_addr va width data kind ai (andb aq rl) rl true)
    addressed (Values.Err outcome) final tw ->
  sail_run handle (Sail.vmem_write rs offset width data kind (andb aq rl) rl true)
    st (Values.Err (Sail.with_excinst_offset outcome va)) final (ti ++ ta ++ tw).
Proof.
  intros kind width Hinfo Haddr Hwrite. unfold Sail.vmem_write.
  eapply sail_run_bind; [exact Hinfo |].
  unfold Sail.vmem_write_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tw).
  eapply run_lift_then_catch; [exact no_extra | exact Hwrite | constructor].
Qed.

Theorem sail_execute_sc_misaligned_from_vmem {S} (handle : effect_handler_on S)
    aw aq rl rs1 rs2 rd (data : word64) state final outcome tread tmem :
  let w := atomic_width_to_access aw in
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) state data state tread ->
  sail_run handle
    (Sail.vmem_write (ST.Regidx rs1) (Sail.zeros' 64) (width_bytes_Z w)
      (scalar_store_payload w data) (ST.StoreConditional (aq, rl, ST.Data)) (andb aq rl) rl true)
    state (Values.Err outcome) final tmem ->
  exists trace,
    sail_run handle
      (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) (width_bytes_Z w) (ST.Regidx rd))
      state outcome final trace.
Proof.
  intros w Hread Hmem. unfold Sail.execute_STORECON.
  assert (Hwidth : Z.leb (width_bytes_Z w) Sail.xlen_bytes = true) by
    (destruct aw; reflexivity).
  rewrite Hwidth, ScalarAccessAmoExecute.scalar_amo_assert_true.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
  eexists. eapply sail_run_bind; [exact Hread |].
  cbn beta iota zeta.
  eapply sail_run_bind; [exact Hmem | constructor].
Qed.

Theorem scalar_source_lr_misaligned_direct `{FloatOps}
    cfg irqs mtime h txns len raw tlb ic aw aq rl rd rs1 :
  let addr := read_xreg h rs1 in
  let code := exception_code ExcLoadAccessFault in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h txns
    (FetchOk len raw (Some (I_LR aw aq rl rd rs1)) tlb ic) ->
  is_aligned addr (atomic_width_to_access aw) = false ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h (HTrap false code addr, HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false code addr).
Proof.
  intros addr code Hwait Hnone Hfetch Halign.
  refine (@StepUsing_AtomicMisaligned H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h txns len raw tlb ic (I_LR aw aq rl rd rs1) aw rs1 ExcLoadAccessFault
    Hwait Hnone Hfetch _ Halign).
  left. now exists aq, rl, rd.
Qed.

Theorem scalar_source_sc_misaligned_direct `{FloatOps}
    cfg irqs mtime h txns len raw tlb ic aw aq rl rd rs1 rs2 :
  let addr := read_xreg h rs1 in
  let code := exception_code ExcStoreAccessFault in
  hart_wait h = false ->
  select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
  fetch_instr_using translate_addr_direct cfg h txns
    (FetchOk len raw (Some (I_SC aw aq rl rd rs1 rs2)) tlb ic) ->
  is_aligned addr (atomic_width_to_access aw) = false ->
  hart_step_using translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h (HTrap false code addr, HBus txns)
    (apply_trap (set_icache (set_tlb h tlb) ic) false code addr).
Proof.
  intros addr code Hwait Hnone Hfetch Halign.
  refine (@StepUsing_AtomicMisaligned H translate_addr_direct (HartOutcome * HartEvent)%type
    (fun outcome event => (outcome, event)) cfg irqs mtime
    h txns len raw tlb ic (I_SC aw aq rl rd rs1 rs2) aw rs1 ExcStoreAccessFault
    Hwait Hnone Hfetch _ Halign).
  right. left. now exists aq, rl, rd, rs2.
Qed.
