(** Route reflection for every instruction-fetch result on the exact board.
    This is the fetch-side premise needed by the routed BaseALU source
    classifier: a routed Bare fetch is exactly a direct RAM trace and leaves
    the complete system state unchanged. *)
From Stdlib Require Import List ZArith Lia Program.Equality.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import Hart CSR Decode FloatOps Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import
  ScalarAccessBoardRamRouteLoadResponseFrame RamChunks.

Import ListNotations.
Open Scope Z_scope.

Section ExactBareFetchRouteReflection.
Context `{FloatOps}.
Local Definition board (ram_size : Z) := sail_rva20s64_board_config ram_size.
Local Definition route (ram_size : Z) :=
  bus_route_step (board ram_size) (MasterHart 0).
Local Definition ram_bus (ram_size : Z) :=
  ram_bus_step (vb_ram_base (board ram_size)) (vb_ram_size (board ram_size)).

Local Lemma scalar_route_txns_split {S} (bus : BusSlaveRel S) xs ys s0 s2 :
  bus_txns_step bus (xs ++ ys) s0 s2 ->
  exists s1, bus_txns_step bus xs s0 s1 /\ bus_txns_step bus ys s1 s2.
Proof.
  revert s0. induction xs as [|[req resp] xs IH]; intros s0 Hbus.
  - exists s0. split; [constructor|exact Hbus].
  - cbn [app] in Hbus. inversion Hbus; subst.
    match goal with
    | Htail : bus_txns_step bus (xs ++ ys) ?s1 ?s2 |- _ =>
        destruct (IH s1 Htail) as (smid & Hprefix & Hsuffix);
        exists smid; split; [econstructor; eassumption|exact Hsuffix]
    end.
Qed.

Local Lemma scalar_exact_board_bare_half_route_reflect
    ram_size cfg (cs : CsrState) tlb ic va txns result
    (sys sys' : SysState) :
  0 < ram_size <= 0x80000000 ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 ram_size pa W2 = true) ->
  translation_active cs (effective_priv cs PrivM AccFetch) = false ->
  fetch_half_using translate_addr_direct cfg cs tlb ic PrivM va txns result ->
  bus_txns_step (route ram_size) txns sys sys' ->
  bus_txns_step (ram_bus ram_size) txns (sys_ram sys) (sys_ram sys) /\ sys' = sys.
Proof.
  intros Hsize Hpma_range Hbare Hhalf Hroute.
  dependent destruction Hhalf.
  all: match goal with
  | Htr : translate_addr_direct _ _ _ _ AccFetch _ _ _ |- _ =>
      inversion Htr; subst; cbv zeta in *;
      try solve [match goal with
      | Hactive : translation_active _ ?eff = true |- _ =>
          change (translation_active cs (effective_priv cs PrivM AccFetch) = true) in Hactive;
          congruence
      end]; cbn [app] in Hroute
  end.
  - inversion Hroute; subst. split; [constructor|reflexivity].
  - inversion Hroute; subst. split; [constructor|reflexivity].
  - dependent destruction Hroute.
    try match goal with
    | Hnil : bus_txns_step _ nil _ _ |- _ => dependent destruction Hnil
    end.
    lazymatch goal with
    | Hstep : route _ (BusLoad ?pa W2 RFetch) ?before (BusOk ?data) ?after
        |- _ =>
        assert (Hrange : range_contains 0x80000000 ram_size pa W2 = true)
          by (apply Hpma_range; assumption);
        destruct (scalar_exact_board_ram_routed_load_response_frame
          ram_size before after pa W2 RFetch (BusOk data)
          Hsize Hrange Hstep) as [Hresponse Hframe];
        injection Hresponse as Hdata; subst data;
        split;
        [econstructor; [apply Ram_Load; exact Hrange|constructor]|exact Hframe]
    end.
  - dependent destruction Hroute.
    try match goal with
    | Hnil : bus_txns_step _ nil _ _ |- _ => dependent destruction Hnil
    end.
    lazymatch goal with
    | Hstep : route _ (BusLoad ?pa W2 RFetch) ?before BusFault ?after
        |- _ =>
        assert (Hrange : range_contains 0x80000000 ram_size pa W2 = true)
          by (apply Hpma_range; assumption);
        destruct (scalar_exact_board_ram_routed_load_response_frame
          ram_size before after pa W2 RFetch BusFault Hsize Hrange Hstep)
          as [Hresponse _]; discriminate
    end.
Qed.

Theorem scalar_exact_board_bare_fetch_route_reflect
    ram_size cfg (h : HartState) txns result (sys sys' : SysState) :
  0 < ram_size <= 0x80000000 ->
  (forall pa, pma_check_access cfg pa W2 AccFetch false false <> None ->
    range_contains 0x80000000 ram_size pa W2 = true) ->
  hart_priv h = PrivM ->
  translation_active (hart_csr h)
    (effective_priv (hart_csr h) PrivM AccFetch) = false ->
  fetch_instr_direct cfg h txns result ->
  bus_txns_step (route ram_size) txns sys sys' ->
  bus_txns_step (ram_bus ram_size) txns (sys_ram sys) (sys_ram sys) /\ sys' = sys.
Proof.
  intros Hsize Hpma_range Hpriv Hbare Hfetch Hroute.
  unfold fetch_instr_direct in Hfetch.
  dependent destruction Hfetch; try rewrite Hpriv in *.
  - (* Odd PC, no fetch transactions. *)
    inversion Hroute; subst. split; [constructor|reflexivity].
  - (* Low-half fault. *)
    match goal with
    | Hhalf : fetch_half_using translate_addr_direct cfg (hart_csr h)
        (hart_tlb h) (hart_icache h) PrivM (hart_pc h) ?ts ?res,
      Hroute : bus_txns_step (route ram_size) ?ts sys sys' |- _ =>
        eapply scalar_exact_board_bare_half_route_reflect;
        [exact Hsize|exact Hpma_range|exact Hbare|exact Hhalf|exact Hroute]
    end.
  - (* Compressed instruction. *)
    match goal with
    | Hhalf : fetch_half_using translate_addr_direct cfg (hart_csr h)
        (hart_tlb h) (hart_icache h) PrivM (hart_pc h) ?ts (HalfOk _ _ _),
      Hroute : bus_txns_step (route ram_size) ?ts sys sys' |- _ =>
        eapply scalar_exact_board_bare_half_route_reflect;
        [exact Hsize|exact Hpma_range|exact Hbare|exact Hhalf|exact Hroute]
    end.
  - (* First half succeeds, second half faults. *)
    match goal with
    | Hlo : fetch_half_using translate_addr_direct cfg (hart_csr h)
        (hart_tlb h) (hart_icache h) PrivM (hart_pc h) ?ts1
        (HalfOk ?lo ?tlb1 ?ic1),
      Hhi : fetch_half_using translate_addr_direct cfg (hart_csr h)
        ?tlb1 ?ic1 PrivM (bv_add_Z (hart_pc h) 2) ?ts2 (HalfFault _ _ _),
      Hroute : bus_txns_step (route ram_size) (?ts1 ++ ?ts2) sys sys' |- _ =>
        destruct (scalar_route_txns_split (route ram_size) ts1 ts2
          sys sys' Hroute) as [middle [Hroute1 Hroute2]];
        destruct (scalar_exact_board_bare_half_route_reflect ram_size cfg
          (hart_csr h) (hart_tlb h) (hart_icache h) (hart_pc h) ts1
          (HalfOk lo tlb1 ic1) sys middle Hsize Hpma_range Hbare Hlo Hroute1)
          as [Hram1 Hmiddle];
        subst middle;
        destruct (scalar_exact_board_bare_half_route_reflect ram_size cfg
          (hart_csr h) tlb1 ic1 (bv_add_Z (hart_pc h) 2) ts2
          _ sys sys' Hsize Hpma_range Hbare Hhi Hroute2)
          as [Hram2 Hsys];
        split; [eapply bus_txns_step_append; eassumption|exact Hsys]
    end.
  - (* 32-bit instruction. *)
    match goal with
    | Hlo : fetch_half_using translate_addr_direct cfg (hart_csr h)
        (hart_tlb h) (hart_icache h) PrivM (hart_pc h) ?ts1
        (HalfOk ?lo ?tlb1 ?ic1),
      Hhi : fetch_half_using translate_addr_direct cfg (hart_csr h)
        ?tlb1 ?ic1 PrivM (bv_add_Z (hart_pc h) 2) ?ts2 (HalfOk ?hi ?tlb2 ?ic2),
      Hroute : bus_txns_step (route ram_size) (?ts1 ++ ?ts2) sys sys' |- _ =>
        destruct (scalar_route_txns_split (route ram_size) ts1 ts2
          sys sys' Hroute) as [middle [Hroute1 Hroute2]];
        destruct (scalar_exact_board_bare_half_route_reflect ram_size cfg
          (hart_csr h) (hart_tlb h) (hart_icache h) (hart_pc h) ts1
          (HalfOk lo tlb1 ic1) sys middle Hsize Hpma_range Hbare Hlo Hroute1)
          as [Hram1 Hmiddle];
        subst middle;
        destruct (scalar_exact_board_bare_half_route_reflect ram_size cfg
          (hart_csr h) tlb1 ic1 (bv_add_Z (hart_pc h) 2) ts2
          (HalfOk hi tlb2 ic2) sys sys' Hsize Hpma_range Hbare Hhi Hroute2)
          as [Hram2 Hsys];
        split; [eapply bus_txns_step_append; eassumption|exact Hsys]
    end.
Qed.

End ExactBareFetchRouteReflection.
