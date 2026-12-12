(** Exact response and whole-system frame for a routed successful RAM load.
    This variant does not assume the response in advance. *)
From Stdlib Require Import ZArith Lia.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import FloatOps.
From RocqVM.Machine Require Import Virt.

Open Scope Z_scope.

Local Lemma scalar_response_snoop_load_identity bcfg master addr w kind harts :
  snoop_all_harts bcfg master (BusLoad addr w kind) harts = harts.
Proof.
  unfold snoop_all_harts. apply map_eq. intros hid.
  rewrite map_lookup_imap.
  destruct (harts !! hid) as [h|] eqn:Hlookup; [|reflexivity].
  cbn [snoop_hart_reservation bus_req_write_range]. reflexivity.
Qed.

(** The explicit exclusion facts are exactly those used by the staged
    range-only inverse. *)
Lemma scalar_board_ram_routed_load_response_frame `{FloatOps}
    (board : VirtBoardConfig) (sys sys' : SysState)
    addr width kind response :
  req_in_range (vb_ram_base board) (vb_ram_size board)
    (BusLoad addr width kind) = true ->
  req_in_range (vb_rom_base board) (vb_rom_size board) (BusLoad addr width kind) = false ->
  req_in_range (vb_clint_base board) (vb_clint_size board) (BusLoad addr width kind) = false ->
  req_in_range (vb_plic_base board) (vb_plic_size board) (BusLoad addr width kind) = false ->
  req_in_range (vb_uart_base board) (vb_uart_size board) (BusLoad addr width kind) = false ->
  req_in_range (vb_blk_base board) (vb_blk_size board) (BusLoad addr width kind) = false ->
  req_in_sail_sig_range board (BusLoad addr width kind) = false ->
  bus_route_step board (MasterHart 0) (BusLoad addr width kind) sys response sys' ->
  response = BusOk
    (le_bytes_to_word64 (mem_read_bytes (sys_ram sys) addr (width_bytes width))) /\
  sys' = sys.
Proof.
  intros Hram Hrom Hclint Hplic Huart Hblk Hsig Hroute.
  inversion Hroute; subst; try congruence.
  match goal with
  | Hram_step : ram_bus_step _ _ (BusLoad _ _ _) _ _ _ |- _ =>
      inversion Hram_step; subst
  end.
  - split; [reflexivity|].
    unfold harts'. cbn.
    rewrite scalar_response_snoop_load_identity.
    destruct sys. reflexivity.
  - cbn [req_in_range] in Hram. congruence.
Qed.

Local Lemma scalar_response_req_outside_low_aperture base size req :
  base + size < 0x80000000 ->
  req_in_range 0x80000000 (bv_modulus 64) req = true ->
  req_in_range base size req = false.
Proof.
  intros Htop Hram.
  destruct req as [pa w kind | pa w data | pa w op data];
    cbn [req_in_range] in *; unfold range_contains in *;
    apply bool_decide_false;
    apply bool_decide_eq_true_1 in Hram as [Hlo _];
    intros [_ Hhi];
    assert (0 < width_bytes_Z w) by (destruct w; vm_compute; reflexivity);
    lia.
Qed.

(** Exact-board version: the only premise about the request is that it lies
    in the configured RAM aperture. *)
Theorem scalar_exact_board_ram_routed_load_response_frame `{FloatOps}
    ram_size (sys sys' : SysState) addr width kind response :
  0 < ram_size <= 0x80000000 ->
  req_in_range (vb_ram_base (sail_rva20s64_board_config ram_size))
    (vb_ram_size (sail_rva20s64_board_config ram_size))
    (BusLoad addr width kind) = true ->
  bus_route_step (sail_rva20s64_board_config ram_size) (MasterHart 0)
    (BusLoad addr width kind) sys response sys' ->
  response = BusOk
    (le_bytes_to_word64 (mem_read_bytes (sys_ram sys) addr (width_bytes width))) /\
  sys' = sys.
Proof.
  intros Hsize Hram Hroute.
  assert (Hupper : req_in_range 0x80000000 (bv_modulus 64)
      (BusLoad addr width kind) = true).
  { unfold req_in_range, range_contains in *.
    cbn [vb_ram_base vb_ram_size sail_rva20s64_board_config] in Hram.
    apply bool_decide_eq_true_1 in Hram as [Hlo Hend].
    apply bool_decide_true; split; [exact Hlo|].
    change (bv_unsigned addr + width_bytes_Z width <=
      0x80000000 + 18446744073709551616).
    lia. }
  assert (Hrom : req_in_range 0x1000 0x1000 (BusLoad addr width kind) = false).
  { apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  assert (Hclint : req_in_range 0x02000000 0xC0000
      (BusLoad addr width kind) = false).
  { apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  assert (Hplic : req_in_range 0 0 (BusLoad addr width kind) = false).
  { apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  assert (Huart : req_in_range 0 0 (BusLoad addr width kind) = false).
  { apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  assert (Hblk : req_in_range 0 0 (BusLoad addr width kind) = false).
  { apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  assert (Hsig : req_in_sail_sig_range (sail_rva20s64_board_config ram_size)
      (BusLoad addr width kind) = false).
  { unfold req_in_sail_sig_range.
    cbn [sail_rva20s64_board_config vb_sail_profile].
    unfold sail_sig_base, sail_sig_size.
    apply scalar_response_req_outside_low_aperture; [lia|exact Hupper]. }
  eapply scalar_board_ram_routed_load_response_frame;
    [exact Hram | exact Hrom | exact Hclint | exact Hplic | exact Huart |
     exact Hblk | exact Hsig | exact Hroute].
Qed.
