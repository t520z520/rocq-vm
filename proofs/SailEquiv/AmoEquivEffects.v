From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base decidable bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords TypeCasts
  ConcurrencyInterfaceTypesV2.
From Riscv Require sail_riscv_types sail_riscv.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Ast IntArith.
From RocqVMProofs.SailEquiv Require Import AmoEquivRam SailBridge SailRun
  RamWriteAdapter.

Module ST := sail_riscv_types.
Module Sail := sail_riscv.
Module SI := ST.Interface.

Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* Explicit AMO effect envelope                                      *)
(* ------------------------------------------------------------------ *)

(* This module proves the generated Sail effect-level read/write fragment
   used by an AMO: a MemRead with a reserved read kind followed by a MemWrite
   with a conditional write kind.  It does not prove the full
   [Sail.checked_mem_read]/[Sail.checked_mem_write] pair (the PMA/PMP/split
   checks remain separate); it gives the actual generated
   [sail_mem_read]/[sail_mem_write] effects under an explicit AMO envelope.

   The envelope is essential: the AMO handler is not a generic reservation
   handler.  It is active only when the explicit [Some envelope] state is
   installed, and it does not model LR/SC reservation success, aborts, or
   concurrent events. *)

Definition amo_width_supported_b (w : AccessWidth) : bool :=
  match w with W4 => true | W8 => true | _ => false end.

Record AmoEffectEnvelope := {
  amo_env_address : paddr;
  amo_env_width : AccessWidth;
  amo_env_op : ST.amoop;
  amo_env_aq : bool;
  amo_env_rl : bool;
  amo_env_read_kind : ST.read_kind;
  amo_env_write_kind : ST.write_kind
}.

Definition AmoEffectState :=
  (ST.regstate * (RamState * option AmoEffectEnvelope))%type.

Definition amo_envelope (pa : paddr) (w : AccessWidth) (sop : ST.amoop)
    (aq rl : bool) : AmoEffectEnvelope :=
  {| amo_env_address := pa;
     amo_env_width := w;
     amo_env_op := sop;
     amo_env_aq := aq;
     amo_env_rl := rl;
     amo_env_read_kind := AmoEquivRam.sail_amo_read_kind_value aq rl;
     amo_env_write_kind := AmoEquivRam.sail_amo_write_kind_value aq rl |}.

Definition with_amo_envelope
    (fallback : effect_handler_on AmoEffectState) : effect_handler_on AmoEffectState :=
  fun T oc sr =>
    match fallback T oc sr with
    | Some x => Some x
    | None =>
        match oc in SI.outcome _ A return _ -> option (A * AmoEffectState) with
        | SI.MemRead mr => fun '(s, (ram, env)) =>
            match env with
            | Some e =>
                if (N.eqb (SI.MemReq.size mr)
                           (Z.to_N (width_bytes_Z (amo_env_width e))) &&
                    N.eqb (SI.MemReq.num_tag mr) 0)%bool
                then Some
                  (inl (Z_to_bv _
                          (little_endian_to_bv 8
                             (mem_read_bytes ram (amo_env_address e)
                                (width_bytes (amo_env_width e)))),
                        Z_to_bv _ 0),
                   (s, (ram, env)))
                else None
            | None => None
            end
        | SI.MemWrite mr value _tags => fun '(s, (ram, env)) =>
            match env with
            | Some e =>
                if (N.eqb (SI.MemReq.size mr)
                           (Z.to_N (width_bytes_Z (amo_env_width e))) &&
                    N.eqb (SI.MemReq.num_tag mr) 0)%bool
                then Some
                  (inl (Some true),
                   (s, (apply_ram_write ram
                          (amo_env_address e, amo_env_width e,
                           Z_to_bv 64 (bv_unsigned value)), env)))
                else None
            | None => None
            end
        | _ => fun _ => None
        end sr
    end.

Lemma amo_envelope_extends fallback T oc sr v sr' :
  fallback T oc sr = Some (v, sr') ->
  with_amo_envelope fallback T oc sr = Some (v, sr').
Proof. intro H. unfold with_amo_envelope. rewrite H. reflexivity. Qed.

(* Absent the explicit envelope, the AMO-specific branches are not used. *)
Lemma amo_envelope_none_read s ram mr :
  with_amo_envelope (with_registers_and_bus reject_effects) _ (SI.MemRead mr) (s, (ram, None)) = None.
Proof.
  unfold with_amo_envelope, with_registers_and_bus, reject_effects.
  cbn [with_registers_and_bus reject_effects]. reflexivity.
Qed.

Lemma amo_envelope_none_write s ram mr value tags :
  with_amo_envelope (with_registers_and_bus reject_effects) _
    (SI.MemWrite mr value tags) (s, (ram, None)) = None.
Proof.
  unfold with_amo_envelope, with_registers_and_bus, reject_effects.
  cbn [with_registers_and_bus reject_effects]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Generated Atomic request profile                                  *)
(* ------------------------------------------------------------------ *)

Definition amo_mem_read_request (sop : ST.amoop) (aq rl : bool)
    (pa : paddr) (w : AccessWidth) :
  Mem_request (width_bytes_Z w) 0 (Z.of_N ST.Arch.addr_size)
    ST.Arch.addr_space ST.Arch.mem_acc :=
  {| Mem_request_access_kind :=
       ST.AK_Read (AmoEquivRam.sail_amo_read_kind_value aq rl,
                   AmoEquivRam.sail_amo_access sop aq rl);
     Mem_request_address := @to_sail_word 64 pa;
     Mem_request_address_space := tt;
     Mem_request_size := width_bytes_Z w;
     Mem_request_num_tag := 0 |}.

Definition amo_mem_write_request (sop : ST.amoop) (aq rl : bool)
    (pa : paddr) (w : AccessWidth) :
  Mem_request (width_bytes_Z w) 0 (Z.of_N ST.Arch.addr_size)
    ST.Arch.addr_space ST.Arch.mem_acc :=
  {| Mem_request_access_kind :=
       ST.AK_Write (AmoEquivRam.sail_amo_write_kind_value aq rl,
                    AmoEquivRam.sail_amo_access sop aq rl);
     Mem_request_address := @to_sail_word 64 pa;
     Mem_request_address_space := tt;
     Mem_request_size := width_bytes_Z w;
     Mem_request_num_tag := 0 |}.

Lemma amo_width_supported_iff w :
  amo_width_supported_b w = true <-> (w = W4 \/ w = W8).
Proof. destruct w; cbn; intuition discriminate. Qed.

Lemma amo_read_request_access sop aq rl pa w :
  Mem_request_access_kind (amo_mem_read_request sop aq rl pa w) =
    ST.AK_Read
      (AmoEquivRam.sail_amo_read_kind_value aq rl,
       ST.Atomic (sop, aq, rl, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

Lemma amo_write_request_access sop aq rl pa w :
  Mem_request_access_kind (amo_mem_write_request sop aq rl pa w) =
    ST.AK_Write
      (AmoEquivRam.sail_amo_write_kind_value aq rl,
       ST.Atomic (sop, aq, rl, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

(* The exact baseline conventions requested by the generated AMO flags:
   [aq = false, rl = false] gives exactly [Read_RISCV_reserved] and
   [Write_RISCV_conditional]. *)
Lemma amo_read_request_reserved sop pa w :
  Mem_request_access_kind (amo_mem_read_request sop false false pa w) =
    ST.AK_Read
      (ST.Read_RISCV_reserved,
       ST.Atomic (sop, false, false, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

Lemma amo_write_request_conditional sop pa w :
  Mem_request_access_kind (amo_mem_write_request sop false false pa w) =
    ST.AK_Write
      (ST.Write_RISCV_conditional,
       ST.Atomic (sop, false, false, ST.Data, ST.Data)).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Typed outcome conventions, before full checked read/write         *)
(* ------------------------------------------------------------------ *)

(* MemRead has outcome type [((bytes, tags) + abort)].  The AMO envelope
   returns [inl (bytes, tags)] for a matching width and tag vector. *)
Lemma amo_envelope_read_response s ram sop aq rl pa w (mr : SI.MemReq.t) :
  SI.MemReq.size mr = Z.to_N (width_bytes_Z w) ->
  SI.MemReq.num_tag mr = 0%N ->
  with_amo_envelope (with_registers_and_bus reject_effects) _ (SI.MemRead mr)
    (s, (ram, Some (amo_envelope pa w sop aq rl))) =
  Some
    (inl (Z_to_bv _
            (little_endian_to_bv 8
               (mem_read_bytes ram pa (width_bytes w))),
          Z_to_bv _ 0),
     (s, (ram, Some (amo_envelope pa w sop aq rl)))).
Proof.
  intros Hsize Htag.
  unfold with_amo_envelope, with_registers_and_bus, reject_effects, amo_envelope.
  cbn [with_registers_and_bus reject_effects].
  cbn [amo_env_width amo_env_address].
  rewrite Hsize, Htag, N.eqb_refl.
  cbn [andb]. reflexivity.
Qed.

(* Exact conditional-write response at the generated request shape:
   [Write_RISCV_conditional] yields [inl (Some true)] for a successful RAM
   write.  This is the conditional-success convention; it does not pretend to
   be an LR/SC reservation success. *)
Lemma amo_envelope_write_conditional s ram sop aq rl pa w
    (value : bv (8 * Z.to_N (width_bytes_Z w))) (tags : bv 0%N) :
  with_amo_envelope (with_registers_and_bus reject_effects) _
    (SI.MemWrite
       (SI.MemReq.make
          (ST.AK_Write (AmoEquivRam.sail_amo_write_kind_value aq rl,
                        AmoEquivRam.sail_amo_access sop aq rl))
          pa tt (Z.to_N (width_bytes_Z w)) 0%N)
       value tags)
    (s, (ram, Some (amo_envelope pa w sop aq rl))) =
  Some
    (inl (Some true),
     (s, (apply_ram_write ram
            (pa, w, Z_to_bv 64 (bv_unsigned value)),
          Some (amo_envelope pa w sop aq rl)))).
Proof.
  unfold with_amo_envelope, with_registers_and_bus, reject_effects,
    amo_envelope.
  cbn [SI.MemReq.size SI.MemReq.num_tag amo_env_width amo_env_address].
  rewrite N.eqb_refl.
  cbn [andb]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Actual generated effect runs                                      *)
(* ------------------------------------------------------------------ *)

(* This is the real generated [sail_mem_read], not a fabricated handler
   response: [sail_mem_read] converts the handler's [inl (bytes, tags)] into
   [Ok (bytes, tags)].  The envelope is installed explicitly. *)
Lemma sail_amo_mem_read_ok s ram sop aq rl pa w :
  amo_width_supported_b w = true ->
  exists tr,
    sail_run (with_amo_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_read (amo_mem_read_request sop aq rl pa w))
      (s, (ram, Some (amo_envelope pa w sop aq rl)))
      (Values.Ok
         (ST.Defs.bytes_of_bv
            (Z_to_bv _
               (little_endian_to_bv 8
                  (mem_read_bytes ram pa (width_bytes w)))),
          ST.Defs.bools_of_bv (Z_to_bv _ 0)))
      (s, (ram, Some (amo_envelope pa w sop aq rl))) tr.
Proof.
  intros Hw. destruct w; try discriminate Hw.
  all: eexists; unfold ST.Defs.sail_mem_read; cbn beta iota zeta;
    econstructor;
    [ cbn [with_amo_envelope with_registers_and_bus
             reject_effects Mem_request_size Mem_request_num_tag
             amo_env_width amo_envelope];
      try rewrite !autocast_refl, !cast_N_refl;
      cbn [N.eqb andb];
      reflexivity
    | cbn beta iota zeta; constructor ].
Qed.

(* The real generated [sail_mem_write].  Its handler response is
   [inl (Some true)] (conditional success), and [sail_mem_write] maps any
   [inl _] to [Ok tt].  RAM is updated by exactly the width-many bytes. *)
Lemma sail_amo_mem_write_ok s ram sop aq rl pa w
    (value_bytes : vec (mword 8) (width_bytes_Z w)) :
  amo_width_supported_b w = true ->
  exists tr,
    sail_run (with_amo_envelope (with_registers_and_bus reject_effects))
      (ST.Defs.sail_mem_write (amo_mem_write_request sop aq rl pa w)
         value_bytes (vec_of_list_len []))
      (s, (ram, Some (amo_envelope pa w sop aq rl)))
      (Values.Ok tt)
      (s, (apply_ram_write ram
             (pa, w,
              Z_to_bv 64
                (bv_unsigned (ST.Defs.bv_of_bytes value_bytes))),
           Some (amo_envelope pa w sop aq rl))) tr.
Proof.
  intros Hw. destruct w; try discriminate Hw.
  all: eexists; unfold ST.Defs.sail_mem_write; cbn beta iota zeta;
    econstructor;
    [ cbn [with_amo_envelope with_registers_and_bus
             reject_effects Mem_request_size Mem_request_num_tag
             amo_env_width amo_envelope];
      try rewrite !autocast_refl, !cast_N_refl;
      cbn [N.eqb andb]; reflexivity
    | cbn beta iota zeta; constructor ].
Qed.

(* ------------------------------------------------------------------ *)
(* Concurrency / checked-path caveats                                *)
(* ------------------------------------------------------------------ *)

(* These results are value/effect projections for one uninterrupted AMO
   memory access.  They deliberately do not:
   - claim equivalence of concurrent or separately scheduled events;
   - model LR/SC reservation state or decide reservation success;
   - reduce the full generated [checked_mem_read]/[checked_mem_write]
     checks (PMA/PMP/split/MMIO remain separate premises in future work);
   - cover AMOCAS or width-16 pair-register accesses. *)
