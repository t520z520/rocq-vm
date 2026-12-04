(** * Zalrsc (LR.W/LR.D and SC.W/SC.D): effects, RAM and reservations

    This file relates the generated Sail Zalrsc instruction bodies

      [Sail.execute_LOADRES aq rl rs1 width rd]
      [Sail.execute_STORECON aq rl rs2 rs1 width rd]

    to the handwritten [Step_LR], [Step_SC_Success] and [Step_SC_Fail]
    rules in [src/ISA/Hart.v].  The results are deliberately factored into
    three independent pieces, mirroring [AmoEquivRam.v] and
    [AmoEquivEffects.v]:

      - the exact generated read/write request profile (read kind, write
        kind, access kind and [MemoryAccessType]);
      - the actual generated [sail_mem_read]/[sail_mem_write] effect runs
        under an explicit LR/SC envelope, together with their exact
        sequential-RAM effect;
      - the reservation-set relation between [hart_reservation] and the
        opaque Sail externs ([load_reservation], [match_reservation],
        [cancel_reservation]).

    As in the AMO files, this is a sequential value/effect projection.  It
    does not claim concurrent scheduler equivalence, and it does not unfold
    the opaque Sail reservation externs: [R_sail_reservation] is the
    explicit bridge hypothesis for their observable success/failure
    behaviour. *)

From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable numbers bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts
  ConcurrencyInterfaceTypesV2 ConcurrencyInterfaceBuiltinsV2.
From Riscv Require Import sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith CSR Hart PMP Sv39 FloatOps.
From RocqVMProofs.SailEquiv Require Import AmoEquiv_Op AmoEquivRam
  AmoEquivEffects SailBridge SailRun RamWriteAdapter RamChunks XRegBridge.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Module SI := ST.Interface.

Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Widths and generated LR/SC flag conventions                        *)
(* ------------------------------------------------------------------ *)

Definition lrsc_width_supported_b (w : AccessWidth) : bool :=
  match w with W4 => true | W8 => true | _ => false end.

Lemma lrsc_width_supported_iff w :
  lrsc_width_supported_b w = true <-> (w = W4 \/ w = W8).
Proof. destruct w; cbn; intuition discriminate. Qed.

(* [execute_LOADRES] passes
     [vmem_read ... aq (andb aq rl) true],
   so the generated read kind is [read_kind_of_flags aq (andb aq rl) true].
   The only legal flag combination for which this is not an internal error
   satisfies [rl -> aq]. *)
Definition sail_lr_read_kind_value (aq rl : bool) : ST.read_kind :=
  if aq then
    if rl then ST.Read_RISCV_reserved_strong_acquire
    else ST.Read_RISCV_reserved_acquire
  else ST.Read_RISCV_reserved.

(* [execute_STORECON] passes
     [vmem_write ... (andb aq rl) rl true],
   so the generated write kind is
   [write_kind_of_flags (andb aq rl) rl true].  The only legal flag
   combination for which this is not an internal error satisfies [aq -> rl]. *)
Definition sail_sc_write_kind_value (aq rl : bool) : ST.write_kind :=
  if aq then ST.Write_RISCV_conditional_strong_release
  else if rl then ST.Write_RISCV_conditional_release
  else ST.Write_RISCV_conditional.

Definition sail_lr_access (aq rl : bool) : ST.MemoryAccessType ST.mem_payload :=
  ST.LoadReserved (aq, rl, ST.Data).

Definition sail_sc_access (aq rl : bool) : ST.MemoryAccessType ST.mem_payload :=
  ST.StoreConditional (aq, rl, ST.Data).

Lemma sail_lr_read_kind_exact aq rl (Hlegal : rl = true -> aq = true) :
  Sail.read_kind_of_flags aq (andb aq rl) true =
  ST.returnM (sail_lr_read_kind_value aq rl).
Proof.
  destruct aq, rl; try reflexivity;
    exfalso; specialize (Hlegal eq_refl); discriminate Hlegal.
Qed.

Lemma sail_sc_write_kind_exact aq rl (Hlegal : aq = true -> rl = true) :
  Sail.write_kind_of_flags (andb aq rl) rl true =
  ST.returnM (sail_sc_write_kind_value aq rl).
Proof.
  destruct aq, rl; try reflexivity;
    exfalso; specialize (Hlegal eq_refl); discriminate Hlegal.
Qed.

(* ------------------------------------------------------------------ *)
(* Generated request profile                                          *)
(* ------------------------------------------------------------------ *)

Definition sail_lr_read_request (aq rl : bool) (pa : paddr) (w : AccessWidth)
    : SI.MemReq.t :=
  SI.MemReq.make
    (ST.AK_Read (sail_lr_read_kind_value aq rl, sail_lr_access aq rl))
    pa tt (Z.to_N (width_bytes_Z w)) 0%N.

Definition sail_sc_write_request (aq rl : bool) (pa : paddr) (w : AccessWidth)
    : SI.MemReq.t :=
  SI.MemReq.make
    (ST.AK_Write (sail_sc_write_kind_value aq rl, sail_sc_access aq rl))
    pa tt (Z.to_N (width_bytes_Z w)) 0%N.

Lemma sail_lr_read_request_access aq rl pa w :
  SI.MemReq.access_kind (sail_lr_read_request aq rl pa w) =
  ST.AK_Read
    (sail_lr_read_kind_value aq rl,
     ST.LoadReserved (aq, rl, ST.Data)).
Proof. reflexivity. Qed.

Lemma sail_sc_write_request_access aq rl pa w :
  SI.MemReq.access_kind (sail_sc_write_request aq rl pa w) =
  ST.AK_Write
    (sail_sc_write_kind_value aq rl,
     ST.StoreConditional (aq, rl, ST.Data)).
Proof. reflexivity. Qed.

(* Record-shaped requests used by the generated [sail_mem_read] and
   [sail_mem_write] effect calls. *)
Definition lr_mem_read_request (aq rl : bool) (pa : paddr) (w : AccessWidth) :
  Mem_request (width_bytes_Z w) 0 (Z.of_N ST.Arch.addr_size)
    ST.Arch.addr_space ST.Arch.mem_acc :=
  {| Mem_request_access_kind :=
       ST.AK_Read (sail_lr_read_kind_value aq rl, sail_lr_access aq rl);
     Mem_request_address := @to_sail_word 64 pa;
     Mem_request_address_space := tt;
     Mem_request_size := width_bytes_Z w;
     Mem_request_num_tag := 0 |}.

Definition sc_mem_write_request (aq rl : bool) (pa : paddr) (w : AccessWidth) :
  Mem_request (width_bytes_Z w) 0 (Z.of_N ST.Arch.addr_size)
    ST.Arch.addr_space ST.Arch.mem_acc :=
  {| Mem_request_access_kind :=
       ST.AK_Write (sail_sc_write_kind_value aq rl, sail_sc_access aq rl);
     Mem_request_address := @to_sail_word 64 pa;
     Mem_request_address_space := tt;
     Mem_request_size := width_bytes_Z w;
     Mem_request_num_tag := 0 |}.

Lemma lr_mem_read_request_access aq rl pa w :
  Mem_request_access_kind (lr_mem_read_request aq rl pa w) =
  ST.AK_Read
    (sail_lr_read_kind_value aq rl,
     ST.LoadReserved (aq, rl, ST.Data)).
Proof. reflexivity. Qed.

Lemma sc_mem_write_request_access aq rl pa w :
  Mem_request_access_kind (sc_mem_write_request aq rl pa w) =
  ST.AK_Write
    (sail_sc_write_kind_value aq rl,
     ST.StoreConditional (aq, rl, ST.Data)).
Proof. reflexivity. Qed.

Definition sail_lr_payload (ram : RamState) (pa : paddr) (w : AccessWidth)
    : mword (8 * width_bytes_Z w) :=
  Z_to_bv _ (little_endian_to_bv 8 (mem_read_bytes ram pa (width_bytes w))).

Definition sail_lr_load_value (ram : RamState) (pa : paddr) (w : AccessWidth)
    : word64 :=
  le_bytes_to_word64 (mem_read_bytes ram pa (width_bytes w)).

(* ------------------------------------------------------------------ *)
(* Explicit LR/SC effect envelope                                     *)
(* ------------------------------------------------------------------ *)

Record LrScEffectEnvelope := {
  lrsc_env_address : paddr;
  lrsc_env_width : AccessWidth;
  lrsc_env_access : ST.MemoryAccessType ST.mem_payload;
  lrsc_env_read_kind : ST.read_kind;
  lrsc_env_write_kind : ST.write_kind
}.

Definition LrScEffectState :=
  (ST.regstate * (RamState * option LrScEffectEnvelope))%type.

Definition lr_envelope (pa : paddr) (w : AccessWidth) (aq rl : bool)
    : LrScEffectEnvelope :=
  {| lrsc_env_address := pa;
     lrsc_env_width := w;
     lrsc_env_access := sail_lr_access aq rl;
     lrsc_env_read_kind := sail_lr_read_kind_value aq rl;
     lrsc_env_write_kind := sail_sc_write_kind_value aq rl |}.

Definition sc_envelope (pa : paddr) (w : AccessWidth) (aq rl : bool)
    : LrScEffectEnvelope :=
  {| lrsc_env_address := pa;
     lrsc_env_width := w;
     lrsc_env_access := sail_sc_access aq rl;
     lrsc_env_read_kind := sail_lr_read_kind_value aq rl;
     lrsc_env_write_kind := sail_sc_write_kind_value aq rl |}.

(* The envelope is installed explicitly.  It only answers the read/write
   effect call at exactly the expected width and tag; all other effects
   fall through to the supplied handler. *)
Definition with_lrsc_envelope
    (fallback : effect_handler_on LrScEffectState) :
    effect_handler_on LrScEffectState :=
  fun T oc sr =>
    match fallback T oc sr with
    | Some x => Some x
    | None =>
        match oc in SI.outcome _ A return _ -> option (A * LrScEffectState) with
        | SI.MemRead mr => fun '(s, (ram, env)) =>
            match env with
            | Some e =>
                if (N.eqb (SI.MemReq.size mr)
                           (Z.to_N (width_bytes_Z (lrsc_env_width e))) &&
                    N.eqb (SI.MemReq.num_tag mr) 0)%bool
                then Some
                  (inl (Z_to_bv _
                          (little_endian_to_bv 8
                             (mem_read_bytes ram (lrsc_env_address e)
                                (width_bytes (lrsc_env_width e)))),
                        Z_to_bv _ 0),
                   (s, (ram, env)))
                else None
            | None => None
            end
        | SI.MemWrite mr value _tags => fun '(s, (ram, env)) =>
            match env with
            | Some e =>
                if (N.eqb (SI.MemReq.size mr)
                           (Z.to_N (width_bytes_Z (lrsc_env_width e))) &&
                    N.eqb (SI.MemReq.num_tag mr) 0)%bool
                then Some
                  (inl (Some true),
                   (s, (apply_ram_write ram
                          (lrsc_env_address e, lrsc_env_width e,
                           Z_to_bv 64 (bv_unsigned value)), env)))
                else None
            | None => None
            end
        | _ => fun _ => None
        end sr
    end.

Lemma lrsc_envelope_extends fallback T oc sr v sr' :
  fallback T oc sr = Some (v, sr') ->
  with_lrsc_envelope fallback T oc sr = Some (v, sr').
Proof. intro H. unfold with_lrsc_envelope. rewrite H. reflexivity. Qed.

Lemma lrsc_envelope_none_read s ram mr :
  with_lrsc_envelope (with_registers_and_bus reject_effects) _
    (SI.MemRead mr) (s, (ram, None)) = None.
Proof.
  unfold with_lrsc_envelope, with_registers_and_bus, reject_effects.
  cbn [with_registers_and_bus reject_effects]. reflexivity.
Qed.

Lemma lrsc_envelope_none_write s ram mr value tags :
  with_lrsc_envelope (with_registers_and_bus reject_effects) _
    (SI.MemWrite mr value tags) (s, (ram, None)) = None.
Proof.
  unfold with_lrsc_envelope, with_registers_and_bus, reject_effects.
  cbn [with_registers_and_bus reject_effects]. reflexivity.
Qed.

Lemma lrsc_envelope_read_response s ram aq rl pa w (mr : SI.MemReq.t) :
  SI.MemReq.size mr = Z.to_N (width_bytes_Z w) ->
  SI.MemReq.num_tag mr = 0%N ->
  with_lrsc_envelope (with_registers_and_bus reject_effects) _ (SI.MemRead mr)
    (s, (ram, Some (lr_envelope pa w aq rl))) =
  Some
    (inl (Z_to_bv _
            (little_endian_to_bv 8
               (mem_read_bytes ram pa (width_bytes w))),
          Z_to_bv _ 0),
     (s, (ram, Some (lr_envelope pa w aq rl)))).
Proof.
  intros Hsize Htag.
  unfold with_lrsc_envelope, with_registers_and_bus, reject_effects, lr_envelope.
  cbn [with_registers_and_bus reject_effects].
  cbn [lrsc_env_width lrsc_env_address].
  rewrite Hsize, Htag, N.eqb_refl.
  cbn [andb]. reflexivity.
Qed.

Lemma lrsc_envelope_write_response s ram aq rl pa w
    (value : bv (8 * Z.to_N (width_bytes_Z w))) (tags : bv 0%N) :
  with_lrsc_envelope (with_registers_and_bus reject_effects) _
    (SI.MemWrite
       (SI.MemReq.make
          (ST.AK_Write (sail_sc_write_kind_value aq rl,
                        sail_sc_access aq rl))
          pa tt (Z.to_N (width_bytes_Z w)) 0%N)
       value tags)
    (s, (ram, Some (sc_envelope pa w aq rl))) =
  Some
    (inl (Some true),
     (s, (apply_ram_write ram
            (pa, w, Z_to_bv 64 (bv_unsigned value)),
          Some (sc_envelope pa w aq rl)))).
Proof.
  unfold with_lrsc_envelope, with_registers_and_bus, reject_effects,
    sc_envelope.
  cbn [SI.MemReq.size SI.MemReq.num_tag lrsc_env_width lrsc_env_address].
  rewrite N.eqb_refl.
  cbn [andb]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Actual generated Sail effects                                      *)
(* ------------------------------------------------------------------ *)

Lemma sail_lr_mem_read_ok s ram aq rl pa w :
  lrsc_width_supported_b w = true ->
  exists tr,
    sail_run (with_lrsc_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_read (lr_mem_read_request aq rl pa w))
      (s, (ram, Some (lr_envelope pa w aq rl)))
      (Values.Ok
         (ST.Defs.bytes_of_bv
           (Z_to_bv _
              (little_endian_to_bv 8
                 (mem_read_bytes ram pa (width_bytes w)))),
          ST.Defs.bools_of_bv (Z_to_bv _ 0)))
      (s, (ram, Some (lr_envelope pa w aq rl))) tr.
Proof.
  intros Hw. destruct w; try discriminate Hw.
  all: eexists; unfold ST.Defs.sail_mem_read; cbn beta iota zeta;
    econstructor;
    [ cbn [with_lrsc_envelope with_registers_and_bus
             reject_effects Mem_request_size Mem_request_num_tag
             lrsc_env_width lr_envelope];
      try rewrite !autocast_refl, !cast_N_refl;
      cbn [N.eqb andb]; unfold sail_lr_payload;
      reflexivity
    | cbn beta iota zeta; constructor ].
Qed.

Lemma sail_sc_mem_write_ok s ram aq rl pa w
    (value_bytes : vec (mword 8) (width_bytes_Z w)) :
  lrsc_width_supported_b w = true ->
  exists tr,
    sail_run (with_lrsc_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_write (sc_mem_write_request aq rl pa w)
         value_bytes (vec_of_list_len []))
      (s, (ram, Some (sc_envelope pa w aq rl)))
      (Values.Ok tt)
      (s, (apply_ram_write ram
             (pa, w,
              Z_to_bv 64
                (bv_unsigned (ST.Defs.bv_of_bytes value_bytes))),
           Some (sc_envelope pa w aq rl))) tr.
Proof.
  intros Hw. destruct w; try discriminate Hw.
  all: eexists; unfold ST.Defs.sail_mem_write; cbn beta iota zeta;
    econstructor;
    [ cbn [with_lrsc_envelope with_registers_and_bus
             reject_effects Mem_request_size Mem_request_num_tag
             lrsc_env_width sc_envelope];
      try rewrite !autocast_refl, !cast_N_refl;
      cbn [N.eqb andb]; reflexivity
    | cbn beta iota zeta; constructor ].
Qed.

(* ------------------------------------------------------------------ *)
(* Sequential RAM correspondence                                      *)
(* ------------------------------------------------------------------ *)

Lemma apply_ram_write_as_mem_write ram pa w value :
  apply_ram_write ram (pa, w, value) =
  mem_write_bytes ram pa (word_to_le_bytes w value).
Proof. reflexivity. Qed.

Lemma ram_load_matches_sail_lr_aw4 base size pa ram :
  range_contains base size pa W4 = true ->
  ram_bus_step base size (BusLoad pa W4 RData) ram
    (BusOk (sail_lr_load_value ram pa W4)) ram.
Proof.
  intro Hr. unfold sail_lr_load_value.
  eapply Ram_Load. exact Hr.
Qed.

Lemma ram_load_matches_sail_lr_aw8 base size pa ram :
  range_contains base size pa W8 = true ->
  ram_bus_step base size (BusLoad pa W8 RData) ram
    (BusOk (sail_lr_load_value ram pa W8)) ram.
Proof.
  intro Hr. unfold sail_lr_load_value.
  eapply Ram_Load. exact Hr.
Qed.

Lemma ram_store_matches_sail_sc_aw4 base size pa data ram :
  range_contains base size pa W4 = true ->
  ram_bus_step base size (BusStore pa W4 data) ram
    (BusOk (Z_to_bv 64 0))
    (mem_write_bytes ram pa (word_to_le_bytes W4 data)).
Proof.
  intro Hr. eapply Ram_Store. exact Hr.
Qed.

Lemma ram_store_matches_sail_sc_aw8 base size pa data ram :
  range_contains base size pa W8 = true ->
  ram_bus_step base size (BusStore pa W8 data) ram
    (BusOk (Z_to_bv 64 0))
    (mem_write_bytes ram pa (word_to_le_bytes W8 data)).
Proof.
  intro Hr. eapply Ram_Store. exact Hr.
Qed.

(* The value written by the SC bus request is the little-endian value
   assembled from the generated Sail bytes.  The RAM update is therefore
   exactly [apply_ram_write]. *)
Lemma sail_sc_write_bus_ram_eq ram pa w (value_bytes : vec (mword 8) (width_bytes_Z w)) :
  apply_ram_write ram
    (pa, w, Z_to_bv 64 (bv_unsigned (ST.Defs.bv_of_bytes value_bytes))) =
  mem_write_bytes ram pa
    (word_to_le_bytes w
       (Z_to_bv 64 (bv_unsigned (ST.Defs.bv_of_bytes value_bytes)))).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Return-value width/sign extension                                  *)
(* ------------------------------------------------------------------ *)

Definition vm_lr_return (aw : AtomicWidth) (rdata : word64) : word64 :=
  match aw with
  | AW4 => sext64 (bv_extract 0 32 rdata)
  | AW8 => rdata
  end.

Lemma sail_lr_payload_w4_low32 ram pa :
  bv_extract 0 32 (sail_lr_load_value ram pa W4) =
  sail_lr_payload ram pa W4.
Proof.
  unfold sail_lr_load_value, sail_lr_payload, le_bytes_to_word64.
  apply bv_eq.
  rewrite bv_extract_0_unsigned.
  pose proof (little_endian_to_bv_bound 8 (mem_read_bytes ram pa 4)) as Hb.
  change (@length (bv 8) (mem_read_bytes ram pa 4)) with
    (@length byte (mem_read_bytes ram pa 4)) in Hb.
  rewrite length_mem_read_bytes in Hb.
  change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) < 2 ^ (4 * 8)) in Hb.
  rewrite Z_to_bv_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      18446744073709551616); lia).
  rewrite bv_wrap_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      4294967296); lia).
  rewrite Z_to_bv_small by
    (change (0 <= little_endian_to_bv 8 (mem_read_bytes ram pa 4) <
      4294967296); lia).
  reflexivity.
Qed.

Lemma sail_lr_payload_w8_eq ram pa :
  sail_lr_payload ram pa W8 = sail_lr_load_value ram pa W8.
Proof.
  unfold sail_lr_payload, sail_lr_load_value, le_bytes_to_word64.
  cbn [width_bytes_Z width_bytes].
  reflexivity.
Qed.

Lemma sail_lr_return_agrees_aw4 ram pa :
  @Sail.sign_extend' 32 64 (sail_lr_payload ram pa W4) =
  vm_lr_return AW4 (sail_lr_load_value ram pa W4).
Proof.
  unfold vm_lr_return, sext64.
  rewrite <- sail_lr_payload_w4_low32.
  reflexivity.
Qed.

Lemma sail_lr_return_agrees_aw8 ram pa :
  @Sail.sign_extend' 64 64 (sail_lr_payload ram pa W8) =
  vm_lr_return AW8 (sail_lr_load_value ram pa W8).
Proof.
  unfold vm_lr_return.
  rewrite sail_lr_payload_w8_eq.
  apply AmoEquiv_Op.sail_sext64_identity.
Qed.

(* [execute_STORECON] writes zero on success and one on failure to [rd].
   These are exactly the values installed by [Step_SC_Success] and
   [Step_SC_Fail]. *)
Definition sail_sc_result_value (b : bool) : word64 :=
  Z_to_bv 64 (if b then 0 else 1).

Lemma sail_sc_success_result_value :
  sail_sc_result_value true = Z_to_bv 64 0.
Proof. reflexivity. Qed.

Lemma sail_sc_fail_result_value :
  sail_sc_result_value false = Z_to_bv 64 1.
Proof. reflexivity. Qed.

Lemma sail_sc_result_value_eq b :
  @Sail.zero_extend' 1 64 (Sail.bool_bit_forwards (negb b)) =
  sail_sc_result_value b.
Proof. destruct b; reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Reservation-set relation                                           *)
(* ------------------------------------------------------------------ *)

(* The observable request made by the generated Sail [match_reservation]
   call on a physical address. *)
Definition sail_reservation_match (pa : paddr) : bool :=
  Sail.match_reservation (Sail.bits_of_physaddr (ST.Physaddr pa)).

(* [sail_match] stands for the observable [Sail.match_reservation] result.
   The relation says it agrees pointwise with the VM's reservation-set
   granularity check. *)
Definition R_reservation (cfg : PlatformConfig) (rsrv : option paddr)
    (sail_match : paddr -> bool) : Prop :=
  forall pa, sail_match pa = reservation_matches cfg rsrv pa.

(* The concrete instance for the opaque Sail extern. *)
Definition R_sail_reservation (cfg : PlatformConfig) (rsrv : option paddr) : Prop :=
  R_reservation cfg rsrv sail_reservation_match.

Lemma reservation_matches_none cfg pa :
  reservation_matches cfg None pa = false.
Proof. reflexivity. Qed.

Lemma reservation_matches_some cfg r pa :
  reservation_matches cfg (Some r) pa =
  bool_decide
    (Z.land (bv_unsigned r)
       (Z.lnot (Z.ones (Z.of_N (cfg_rsrv_exp cfg)))) =
     Z.land (bv_unsigned pa)
       (Z.lnot (Z.ones (Z.of_N (cfg_rsrv_exp cfg))))).
Proof. reflexivity. Qed.

Lemma reservation_matches_self cfg r :
  reservation_matches cfg (Some r) r = true.
Proof.
  unfold reservation_matches.
  rewrite bool_decide_true; reflexivity.
Qed.

Lemma R_reservation_matches cfg rsrv sail_match pa
    (H : R_reservation cfg rsrv sail_match) :
  sail_match pa = reservation_matches cfg rsrv pa.
Proof. apply H. Qed.

Lemma R_reservation_none_intro cfg sail_match
    (H : forall pa, sail_match pa = false) :
  R_reservation cfg None sail_match.
Proof.
  intro pa. rewrite H. reflexivity.
Qed.

Lemma R_reservation_some_intro cfg sail_match r
    (H : forall pa, sail_match pa = reservation_matches cfg (Some r) pa) :
  R_reservation cfg (Some r) sail_match.
Proof. exact H. Qed.

(* Post-LR relation: the VM installs [Some pa], and the Sail-side matcher
   is the corresponding granularity predicate. *)
Lemma R_reservation_after_lr cfg pa :
  R_reservation cfg (Some pa) (reservation_matches cfg (Some pa)).
Proof. intro q. reflexivity. Qed.

(* Post-SC relation: both sides clear the reservation. *)
Lemma R_reservation_after_sc cfg :
  R_reservation cfg None (fun _ => false).
Proof. intro q. reflexivity. Qed.

Lemma R_reservation_match_iff cfg rsrv sail_match pa
    (H : R_reservation cfg rsrv sail_match) :
  sail_match pa = true <-> reservation_matches cfg rsrv pa = true.
Proof. rewrite H. reflexivity. Qed.

(* The actual opaque Sail [match_reservation] therefore decides SC success
   exactly as the VM's [reservation_matches]. *)
Theorem sail_match_reservation_iff_vm cfg rsrv pa
    (H : R_sail_reservation cfg rsrv) :
  Sail.match_reservation (Sail.bits_of_physaddr (ST.Physaddr pa)) = true <->
  reservation_matches cfg rsrv pa = true.
Proof.
  unfold R_sail_reservation, R_reservation, sail_reservation_match in *.
  rewrite H. reflexivity.
Qed.

(* VM-side reservation updates: LR installs the matched physical address,
   SC clears it. *)
Lemma hart_reservation_set_reservation h rsrv :
  hart_reservation (set_reservation h rsrv) = rsrv.
Proof. reflexivity. Qed.

Lemma lr_installs_reservation h pa :
  hart_reservation (set_reservation h (Some pa)) = Some pa.
Proof. reflexivity. Qed.

Lemma sc_clears_reservation h :
  hart_reservation (set_reservation h None) = None.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Combined effect/RAM theorems                                       *)
(* ------------------------------------------------------------------ *)

Theorem sail_lr_effect_equiv base size s ram aq rl pa w :
  lrsc_width_supported_b w = true ->
  range_contains base size pa w = true ->
  exists tr,
    sail_run (with_lrsc_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_read (lr_mem_read_request aq rl pa w))
      (s, (ram, Some (lr_envelope pa w aq rl)))
      (Values.Ok
         (ST.Defs.bytes_of_bv
           (Z_to_bv _
              (little_endian_to_bv 8
                 (mem_read_bytes ram pa (width_bytes w)))),
          ST.Defs.bools_of_bv (Z_to_bv _ 0)))
      (s, (ram, Some (lr_envelope pa w aq rl))) tr /\
    ram_bus_step base size (BusLoad pa w RData) ram
      (BusOk (sail_lr_load_value ram pa w)) ram.
Proof.
  intros Hw Hrange.
  destruct (sail_lr_mem_read_ok s ram aq rl pa w Hw) as [tr Hrun].
  exists tr. split; [exact Hrun |].
  destruct w; try discriminate Hw.
  - apply ram_load_matches_sail_lr_aw4. exact Hrange.
  - apply ram_load_matches_sail_lr_aw8. exact Hrange.
Qed.

Theorem sail_sc_effect_equiv base size s ram aq rl pa w
    (value_bytes : vec (mword 8) (width_bytes_Z w)) :
  lrsc_width_supported_b w = true ->
  range_contains base size pa w = true ->
  exists tr,
    sail_run (with_lrsc_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_write (sc_mem_write_request aq rl pa w)
         value_bytes (vec_of_list_len []))
      (s, (ram, Some (sc_envelope pa w aq rl)))
      (Values.Ok tt)
      (s, (apply_ram_write ram
             (pa, w,
              Z_to_bv 64
                (bv_unsigned (ST.Defs.bv_of_bytes value_bytes))),
           Some (sc_envelope pa w aq rl))) tr /\
    ram_bus_step base size
      (BusStore pa w
         (Z_to_bv 64 (bv_unsigned (ST.Defs.bv_of_bytes value_bytes))))
      ram (BusOk (Z_to_bv 64 0))
      (apply_ram_write ram
         (pa, w,
          Z_to_bv 64 (bv_unsigned (ST.Defs.bv_of_bytes value_bytes)))).
Proof.
  intros Hw Hrange.
  destruct (sail_sc_mem_write_ok s ram aq rl pa w value_bytes Hw) as [tr Hrun].
  exists tr. split; [exact Hrun |].
  rewrite apply_ram_write_as_mem_write.
  destruct w; try discriminate Hw.
  - eapply ram_store_matches_sail_sc_aw4. exact Hrange.
  - eapply ram_store_matches_sail_sc_aw8. exact Hrange.
Qed.

(* ------------------------------------------------------------------ *)
(* Sail execution-body tails                                          *)
(* ------------------------------------------------------------------ *)

Lemma bind_returnM_lrsc {A B} (a : A) (k : A -> ST.M B) :
  ST.Defs.bind (ST.returnM a) k = k a.
Proof. reflexivity. Qed.

(* The generated LR body, once the memory read has returned [Ok data], only
   writes [sign_extend' 64 data] to [rd].  This is the exact register effect
   paired with [Step_LR] below. *)
Lemma sail_execute_LOADRES_ok s aq rl rs1 width rd
    (data : mword (8 * width))
    (Hleb : Z.leb width Sail.xlen_bytes = true)
    (Hmem :
      Sail.vmem_read (ST.Regidx rs1) (Sail.zeros' 64) width
        (ST.LoadReserved (aq, rl, ST.Data)) aq (andb aq rl) true =
      ST.returnM (Values.Ok data)) :
  exists tr,
    sail_run (with_registers reject_effects)
      (Sail.execute_LOADRES aq rl (ST.Regidx rs1) width (ST.Regidx rd))
      s Sail.RETIRE_SUCCESS
      (sail_xwrite s rd (@Sail.sign_extend' (8 * width) 64 data)) tr.
Proof.
  unfold Sail.execute_LOADRES.
  rewrite Hleb.
  cbn [ST.Defs.assert_exp' ST.Defs.bind ST.Interface.iMon_bind
       ST.returnM ST.Defs.returnm].
  rewrite Hmem.
  rewrite bind_returnM_lrsc.
  cbn beta iota zeta.
  destruct (sail_wX_bits_runs reject_effects s rd
    (@Sail.sign_extend' (8 * width) 64 data)) as [tr Hw].
  exists (@app _ tr nil).
  unfold ST.Defs.bind0.
  eapply sail_run_bind; [exact Hw |].
  cbn beta iota zeta. constructor.
Qed.

(* The generated SC body writes [sail_sc_result_value b] to [rd] and then
   calls the opaque [cancel_reservation] extern.  As with the AMO effect
   adapter, the RAM/write half is proved above; the register result value is
   recorded by [sail_sc_result_value], and the reservation-clearing effect is
   related by [R_reservation_after_sc] and [sc_clears_reservation].  The
   opaque cancellation call itself is deliberately not unfolded. *)

(* ------------------------------------------------------------------ *)
(* Exact handwritten step wrappers                                    *)
(* ------------------------------------------------------------------ *)

Section ExactSteps.
Context `{FloatOps} (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64).

Lemma step_lr_exact h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 pa tlb2 attrs rdata
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns1
      (FetchOk len raw (Some (I_LR aw aq rl rd rs1)) tlb1 ic1))
    (Hsbuf : hart_sbuf h = [])
    (Halign : is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true)
    (Htrans : translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccLoad
      (read_xreg h rs1) txns2 (TransOk pa tlb2))
    (Hpmp : pmp_check (csr_pmp (hart_csr h))
      (effective_priv (hart_csr h) (hart_priv h) AccLoad)
      pa (atomic_width_to_access aw) AccLoad = true)
    (Hpma : pma_check_access cfg pa (atomic_width_to_access aw) AccLoad
      true false = Some attrs) :
  hart_step cfg irqs mtime h
    (HBus (txns1 ++ txns2 ++
      [(BusLoad pa (atomic_width_to_access aw) RData, BusOk rdata)]))
    (retire_to
       (write_xreg
          (set_reservation (set_icache (set_tlb h tlb2) ic1) (Some pa)) rd
          (match aw with
           | AW4 => sext64 (bv_extract 0 32 rdata)
           | AW8 => rdata
           end))
       (bv_add_Z (hart_pc h) len)).
Proof. eapply Step_LR; eassumption. Qed.

Lemma step_sc_success_exact h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 rs2
    pa tlb2 attrs rdummy
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns1
      (FetchOk len raw (Some (I_SC aw aq rl rd rs1 rs2)) tlb1 ic1))
    (Hsbuf : hart_sbuf h = [])
    (Halign : is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true)
    (Htrans : translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccStore
      (read_xreg h rs1) txns2 (TransOk pa tlb2))
    (Hpmp : pmp_check (csr_pmp (hart_csr h))
      (effective_priv (hart_csr h) (hart_priv h) AccStore)
      pa (atomic_width_to_access aw) AccStore = true)
    (Hpma : pma_check_access cfg pa (atomic_width_to_access aw) AccStore
      true false = Some attrs)
    (Hmatch : reservation_matches cfg (hart_reservation h) pa = true) :
  hart_step cfg irqs mtime h
    (HBus (txns1 ++ txns2 ++
      [(BusStore pa (atomic_width_to_access aw) (read_xreg h rs2),
        BusOk rdummy)]))
    (retire_to
       (write_xreg
          (set_reservation (set_icache (set_tlb h tlb2) ic1) None) rd
          (Z_to_bv 64 0))
       (bv_add_Z (hart_pc h) len)).
Proof. eapply Step_SC_Success; eassumption. Qed.

Lemma step_sc_fail_exact h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 rs2
    pa tlb2 attrs
    (Hwait : hart_wait h = false)
    (Hsel : select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None)
    (Hfetch : fetch_instr cfg h txns1
      (FetchOk len raw (Some (I_SC aw aq rl rd rs1 rs2)) tlb1 ic1))
    (Hsbuf : hart_sbuf h = [])
    (Halign : is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = true)
    (Htrans : translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccStore
      (read_xreg h rs1) txns2 (TransOk pa tlb2))
    (Hpmp : pmp_check (csr_pmp (hart_csr h))
      (effective_priv (hart_csr h) (hart_priv h) AccStore)
      pa (atomic_width_to_access aw) AccStore = true)
    (Hpma : pma_check_access cfg pa (atomic_width_to_access aw) AccStore
      true false = Some attrs) :
  hart_step cfg irqs mtime h
    (HBus (txns1 ++ txns2))
    (retire_to
       (write_xreg
          (set_reservation (set_icache (set_tlb h tlb2) ic1) None) rd
          (Z_to_bv 64 1))
       (bv_add_Z (hart_pc h) len)).
Proof. eapply Step_SC_Fail; eassumption. Qed.

End ExactSteps.
