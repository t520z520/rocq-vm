(** Exact-board routed RAM trace frame, modulo the reservation snoops that
    the router performs on harts other than the executing hart. *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessBoardRamRouteAccessInversion.

Import ListNotations.
Open Scope Z_scope.

Local Definition exact_board (ram_size : Z) :=
  sail_rva20s64_board_config ram_size.
Local Definition exact_route (ram_size : Z) :=
  bus_route_step (exact_board ram_size) (MasterHart 0).
Local Definition exact_ram_bus (ram_size : Z) :=
  ram_bus_step 0x80000000 ram_size.

Local Lemma scalar_snoop_harts_preserves_absence bcfg master req harts hid :
  harts !! hid = None -> snoop_all_harts bcfg master req harts !! hid = None.
Proof.
  intros Hlookup. unfold snoop_all_harts. rewrite map_lookup_imap, Hlookup. reflexivity.
Qed.

Local Lemma scalar_exact_route_step_ram_frame `{FloatOps}
    ram_size (sys sys' : SysState) req resp :
  0 < ram_size <= 0x80000000 ->
  req_in_range 0x80000000 ram_size req = true ->
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  bus_route_step (exact_board ram_size) (MasterHart 0) req sys resp sys' ->
  exists ram',
    ram_bus_step 0x80000000 ram_size req (sys_ram sys) resp ram' /\
    sys_ram sys' = ram' /\
    sys_rom sys' = sys_rom sys /\
    sys_clint sys' = sys_clint sys /\
    sys_plic sys' = sys_plic sys /\
    sys_uart sys' = sys_uart sys /\
    sys_blk sys' = sys_blk sys /\
    sys_sig sys' = sys_sig sys /\
    (forall hid, hid <> 0%nat -> sys_harts sys' !! hid = None).
Proof.
  intros Hsize Hrange Hsupport Hroute.
  destruct (scalar_exact_board_ram_route_exclusions ram_size req Hsize Hrange)
    as (Hrom & Hclint & Hzero & Hsig).
  unfold exact_board in Hroute.
  change (req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size)) req = true) in Hrange.
  change (req_in_range (vb_rom_base (sail_rva20s64_board_config ram_size))
    (vb_rom_size (sail_rva20s64_board_config ram_size)) req = false) in Hrom.
  change (req_in_range (vb_clint_base (sail_rva20s64_board_config ram_size))
    (vb_clint_size (sail_rva20s64_board_config ram_size)) req = false) in Hclint.
  assert (Hplic : req_in_range (vb_plic_base (sail_rva20s64_board_config ram_size))
    (vb_plic_size (sail_rva20s64_board_config ram_size)) req = false) by exact Hzero.
  assert (Huart : req_in_range (vb_uart_base (sail_rva20s64_board_config ram_size))
    (vb_uart_size (sail_rva20s64_board_config ram_size)) req = false) by exact Hzero.
  assert (Hblk : req_in_range (vb_blk_base (sail_rva20s64_board_config ram_size))
    (vb_blk_size (sail_rva20s64_board_config ram_size)) req = false) by exact Hzero.
  inversion Hroute; subst; try congruence.
  eexists; split; [eassumption|].
  repeat split; try reflexivity.
  intros hid Hneq.
  cbn. destruct resp.
  - apply scalar_snoop_harts_preserves_absence. now apply Hsupport.
  - now apply Hsupport.
Qed.

(** The list-level frame needed at a [Sys_HartBus] boundary.  The executing
    hart is 0, and the board starts with no other hart entries.  RAM accesses
    may snoop hart 0 (in particular AMOs), so only the other-hart absence and
    non-RAM device frame are asserted here. *)
Theorem scalar_exact_board_ram_routed_trace_frame `{FloatOps}
    ram_size (sys sys' : SysState) txns :
  0 < ram_size <= 0x80000000 ->
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) txns ->
  bus_txns_step (exact_route ram_size) txns sys sys' ->
  exists ram',
    bus_txns_step (exact_ram_bus ram_size) txns (sys_ram sys) ram' /\
    sys_ram sys' = ram' /\
    sys_rom sys' = sys_rom sys /\
    sys_clint sys' = sys_clint sys /\
    sys_plic sys' = sys_plic sys /\
    sys_uart sys' = sys_uart sys /\
    sys_blk sys' = sys_blk sys /\
    sys_sig sys' = sys_sig sys /\
    (forall hid, hid <> 0%nat -> sys_harts sys' !! hid = None).
Proof.
  intros Hsize Hsupport Hrequests Htrace.
  revert Hrequests Hsupport.
  induction Htrace as [sys0 | req resp rest sys0 sys1 sys2 Hhead Htail IH];
    intros Hrequests Hsupport.
  - inversion Hrequests; subst. exists (sys_ram sys0).
    repeat split; try constructor; try reflexivity; exact Hsupport.
  - inversion Hrequests as [|[req' resp'] rest' Hrequest Hrequests']; subst.
    cbn [fst] in Hrequest.
    destruct (scalar_exact_route_step_ram_frame ram_size sys0 sys1 req resp
      Hsize Hrequest Hsupport Hhead)
      as [ram1 [Hram1 [Hramframe [Hrom [Hclint [Hplic [Huart [Hblk [Hsig Hsupport1]]]]]]]]].
    destruct (IH Hrequests' Hsupport1)
      as [ramfinal [Htailram [Hramfinal [Hrom' [Hclint' [Hplic' [Huart' [Hblk' [Hsig' Hsupportfinal]]]]]]]]].
    rewrite Hramframe in Htailram.
    exists ramfinal. repeat apply conj.
    + econstructor; eassumption.
    + exact Hramfinal.
    + congruence.
    + congruence.
    + congruence.
    + congruence.
    + congruence.
    + congruence.
    + exact Hsupportfinal.
Qed.

(** After [Sys_HartBus] replaces the active hart, all non-hart device fields
    still match the old boundary and no nonzero hart is introduced. *)
Corollary scalar_exact_board_ram_hartbus_replacement_frame `{FloatOps}
    ram_size (sys sys1 : SysState) h' txns :
  0 < ram_size <= 0x80000000 ->
  (forall hid, hid <> 0%nat -> sys_harts sys !! hid = None) ->
  Forall (fun txn => req_in_range 0x80000000 ram_size (fst txn) = true) txns ->
  bus_txns_step (exact_route ram_size) txns sys sys1 ->
  exists ram',
    bus_txns_step (exact_ram_bus ram_size) txns (sys_ram sys) ram' /\
    let final := BuildSysState (<[0%nat := h']> (sys_harts sys1))
      (sys_rom sys1) (sys_ram sys1) (sys_clint sys1) (sys_plic sys1)
      (sys_uart sys1) (sys_blk sys1) (sys_sig sys1) in
    sys_rom final = sys_rom sys /\
    sys_ram final = ram' /\
    sys_clint final = sys_clint sys /\
    sys_plic final = sys_plic sys /\
    sys_uart final = sys_uart sys /\
    sys_blk final = sys_blk sys /\
    sys_sig final = sys_sig sys /\
    sys_harts final = <[0%nat := h']> (sys_harts sys) /\
    (forall hid, hid <> 0%nat -> sys_harts final !! hid = None).
Proof.
  intros Hsize Hsupport Hrequests Htrace.
  destruct (scalar_exact_board_ram_routed_trace_frame ram_size sys sys1 txns
    Hsize Hsupport Hrequests Htrace)
    as [ram' [Hram [Hram' [Hrom [Hclint [Hplic [Huart [Hblk [Hsig Hsupport1]]]]]]]]].
  exists ram'. split; [exact Hram|].
  cbn. repeat split; try assumption.
  - apply map_eq. intros hid.
    destruct (Nat.eq_dec hid 0%nat) as [->|Hneq].
    + rewrite !lookup_insert. reflexivity.
    + rewrite !lookup_insert_ne by lia.
      rewrite Hsupport1 by exact Hneq. rewrite Hsupport by exact Hneq. reflexivity.
  - intros hid Hneq. rewrite lookup_insert_ne; [apply Hsupport1; exact Hneq|lia].
Qed.
