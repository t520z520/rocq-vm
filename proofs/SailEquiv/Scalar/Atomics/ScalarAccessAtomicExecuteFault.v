(** * Generated LR, SC and AMO execution when a virtual access faults *)
From Stdlib Require Import List ZArith.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import Ast.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailEarlyReturn
  MemComposition AmoEquivRam ScalarAccessAmoExecute ScalarAccessLrScMisaligned
  ScalarAccessExecuteStore.

Import ListNotations.
Open Scope Z_scope.

Theorem sail_execute_lr_from_virtual_fault {S} (handle : effect_handler_on S)
    aw aq rl rs1 rd state final outcome trace :
  let width := width_bytes_Z (atomic_width_to_access aw) in
  sail_run handle
    (Sail.vmem_read (ST.Regidx rs1) (Sail.zeros' 64) width
      (ST.LoadReserved (aq, rl, ST.Data)) aq (andb aq rl) true)
    state (Values.Err outcome) final trace ->
  sail_run handle (Sail.execute_LOADRES aq rl (ST.Regidx rs1) width (ST.Regidx rd))
    state outcome final trace.
Proof.
  intros width Hmem. unfold Sail.execute_LOADRES.
  assert (Hwidth : Z.leb width Sail.xlen_bytes = true) by (destruct aw; reflexivity).
  rewrite Hwidth, ScalarAccessAmoExecute.scalar_amo_assert_true.
  cbn [ST.Defs.bind ST.Interface.iMon_bind ST.returnM ST.Defs.returnm].
  rewrite <- (app_nil_r trace). eapply sail_run_bind; [exact Hmem|constructor].
Qed.

(** The generated explicit virtual read records the byte offset on the
    exception. The failed read returns before installing a reservation. *)
Theorem sail_execute_lr_from_address_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aw aq rl rs1 rd va ai state addressed final outcome ti ta tm :
  let width := width_bytes_Z (atomic_width_to_access aw) in
  let access := ST.LoadReserved (aq, rl, ST.Data) in
  sail_run handle (Sail.default_access_info access) state ai state ti ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_read_addr va width access ai aq (andb aq rl) true)
    addressed (Values.Err outcome) final tm ->
  sail_run handle (Sail.execute_LOADRES aq rl (ST.Regidx rs1) width (ST.Regidx rd))
    state (Sail.with_excinst_offset outcome va) final (ti ++ ta ++ tm).
Proof.
  intros width access Hinfo Haddr Hread.
  apply (sail_execute_lr_from_virtual_fault handle aw aq rl rs1 rd).
  unfold Sail.vmem_read. eapply sail_run_bind; [exact Hinfo |].
  unfold Sail.vmem_read_explicit.
  eapply run_lift_then_catch; [exact no_extra | exact Haddr |].
  cbn beta iota zeta. rewrite mr_bind_return.
  rewrite <- (app_nil_r tm). eapply run_lift_then_catch; [exact no_extra | exact Hread | constructor].
Qed.

(** A failed SC virtual write skips destination writeback and cancellation. *)
Theorem sail_execute_sc_from_address_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    aw aq rl rs1 rs2 rd va ai (value : word64) state addressed final outcome tx ti ta tm :
  let w := atomic_width_to_access aw in
  let width := width_bytes_Z w in
  let access := ST.StoreConditional (aq, rl, ST.Data) in
  sail_run handle (Sail.rX_bits (ST.Regidx rs2)) state value state tx ->
  sail_run handle (Sail.default_access_info access) state ai state ti ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    state (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (Sail.vmem_write_addr va width (scalar_store_payload w value) access
    ai (andb aq rl) rl true) addressed (Values.Err outcome) final tm ->
  exists trace,
    sail_run handle (Sail.execute_STORECON aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd))
      state (Sail.with_excinst_offset outcome va) final trace.
Proof.
  intros w width access Hvalue Hinfo Haddr Hwrite.
  eapply sail_execute_sc_misaligned_from_vmem; [exact Hvalue|].
  exact (sail_vmem_write_sc_misaligned handle no_extra (ST.Regidx rs1) (Sail.zeros' 64)
    w aq rl va ai (scalar_store_payload w value) state addressed final outcome ti ta tm
    Hinfo Haddr Hwrite).
Qed.

Local Ltac atomic_fault_reduce :=
  repeat first
    [ progress cbn beta iota zeta
    | progress rewrite mr_lift_return
    | progress rewrite mr_bind_return
    | progress rewrite mr_bind_returnm
    | progress rewrite mr_seq_return
    | progress rewrite ScalarAccessAmoExecute.scalar_amo_bind0 ].

Local Ltac atomic_fault_lift no_extra H :=
  let lift := ltac:(first
    [ eapply run_lift_then_catch; [exact no_extra | exact H |]
    | eapply run_lift_then_catch2; [exact no_extra | exact H |]
    | eapply run_lift_then_catch3; [exact no_extra | exact H |]
    | eapply MemComposition.run_lift_then_catch4; [exact no_extra | exact H |] ]) in
  first [lift | eapply MemComposition.sail_run_catch_bind_assoc; lift]; atomic_fault_reduce.

(** A generated AMO translation error returns its trap before the physical
    write announcement, data read or data store. *)
Theorem sail_execute_amo_from_translation_fault {S} (handle : effect_handler_on S)
    (no_extra : forall T (e : ST.exception) st, handle T (SI.ExtraOutcome e) st = None)
    op aw aq rl rs1 rs2 rd va ai priv context outcome initial informed addressed translated final
    ti ta tp ttaddr tfault :
  let sop := sail_amoop_of_vm op in
  let access := sail_amo_access sop aq rl in
  let width := width_bytes_Z (atomic_width_to_access aw) in
  Sail.is_aligned_vaddr va width = true ->
  sail_run handle (Sail.default_access_info access) initial ai informed ti ->
  sail_run handle (Sail.get_transformed_data_addr (ST.Regidx rs1) (Sail.zeros' 64) access ai width)
    informed (ST.Ext_DataAddr_OK va) addressed ta ->
  sail_run handle (ST.Defs.read_reg (ST.R_Privilege ST.cur_privilege))
    addressed priv addressed tp ->
  sail_run handle (Sail.translateAddr va access (ST.AccessInfo_eff_privilege ai))
    addressed (Values.Err (context, tt)) translated ttaddr ->
  sail_run handle (Sail.trap context) translated outcome final tfault ->
  sail_run handle
    (Sail.execute_AMO sop aq rl (ST.Regidx rs2) (ST.Regidx rs1) width (ST.Regidx rd))
    initial outcome final (ti ++ ta ++ tp ++ ttaddr ++ tfault)%list.
Proof.
  intros sop access width Halign Hinfo Haddr Hpriv Htranslate Hfault.
  unfold Sail.execute_AMO. fold access.
  assert (Hwidth : Z.leb width (Sail.xlen_bytes * 2) = true) by (destruct aw; reflexivity).
  rewrite Hwidth, ScalarAccessAmoExecute.scalar_amo_assert_true. atomic_fault_reduce.
  atomic_fault_lift no_extra Hinfo.
  atomic_fault_lift no_extra Haddr.
  atomic_fault_lift no_extra Hpriv.
  rewrite ScalarAccessAmoExecute.scalar_amo_before_disabled. atomic_fault_reduce.
  rewrite Halign. change (ST.not true) with false. atomic_fault_reduce.
  atomic_fault_lift no_extra Htranslate.
  rewrite <- (app_nil_r tfault). atomic_fault_lift no_extra Hfault.
  change (sail_run handle (ST.returnM outcome) final outcome final []). constructor.
Qed.
