(** * A successful positive-width STORE fragment served by RAM selects MainMemory *)
From Stdlib Require Import List ZArith Lia.
From stdpp Require Import decidable bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM SailInterruptGenerator.
From RocqVM.ISA Require Import CSR Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import ScalarAccessSourceGeometry.
From RocqVMProofs.SailEquiv Require RunnerSailReducedCoverage.

Import ListNotations.
Open Scope Z_scope.

Local Lemma scalar_sail_store_pma_in_ram_is_main_memory ram_size hid pa len attrs :
  0 < len ->
  0x80000000 <= bv_unsigned pa ->
  pma_check_range (board_to_platform_cfg (sail_rva20s64_board_config ram_size) hid)
    pa len AccStore false false = Some attrs ->
  pma_mem_type attrs = MainMemory.
Proof.
  intros Hlen Hlo Hchecked.
  destruct (RunnerSailReducedCoverage.runner_checked_pma_region _ _ _ _ _ _ _ Hchecked)
    as (region & Hin & Hattrs & Hcontains).
  rewrite <- Hattrs.
  cbn [board_to_platform_cfg cfg_regions sail_rva20s64_board_config vb_sail_profile app In] in Hin.
  destruct Hin as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]; [..|reflexivity].
  all: exfalso; unfold pma_region_contains in Hcontains;
    apply bool_decide_eq_true_1 in Hcontains as [_ Hupper];
    cbn [pma_base pma_size vb_rom_base vb_rom_size vb_clint_base vb_clint_size
      vb_plic_base vb_plic_size vb_uart_base vb_uart_size vb_blk_base vb_blk_size
      sail_rva20s64_board_config sail_sig_base sail_sig_size] in Hupper;
    rewrite Z_to_bv_unsigned in Hupper;
    lazymatch type of Hupper with
    | ?addr + ?width <= ?top =>
        let bound := eval vm_compute in top in change (addr + width <= bound) in Hupper
    end;
    lia.
Qed.

Local Lemma scalar_served_write_io_head_in_ram base size pa width permitted checks bytes writes suffix ram final :
  scalar_write_io_chunks ((pa, width, permitted) :: checks) bytes writes None ->
  bus_txns_step (ram_bus_step base size) (writes ++ suffix) ram final ->
  base <= bv_unsigned pa.
Proof.
  intros Hwrite Hbus.
  inversion Hwrite as [| | a w rest data response trace result Hnext]; subst.
  cbn [app] in Hbus.
  inversion Hbus as [|req resp tail initial middle finish Hhead Hrest]; subst.
  inversion Hhead; subst.
  match goal with
  | H : range_contains base size pa width = true |- _ =>
      unfold range_contains in H; apply bool_decide_eq_true_1 in H; exact (proj1 H)
  end.
Qed.

(** The suffix can contain the next translation walk. In the I/O branch
    the first chunk would have to be a successful RAM store at [pa].
    Its address rules out an I/O PMA selection on this board. *)
Theorem scalar_exact_board_served_store_fragment_is_main_memory
    ram_size cs eff pa len attrs bytes writes buffer suffix ram final :
  let board := sail_rva20s64_board_config ram_size in
  let cfg := board_to_platform_cfg board 0 in
  (0 < len)%nat ->
  pma_check_range cfg pa (Z.of_nat len) AccStore false false = Some attrs ->
  scalar_write_range attrs (scalar_physical_checks cs eff AccStore pa len attrs)
    [] pa len bytes writes (None, buffer) ->
  bus_txns_step (ram_bus_step (vb_ram_base board) (vb_ram_size board))
    (writes ++ suffix) ram final ->
  pma_mem_type attrs = MainMemory.
Proof.
  intros board cfg Hlen Hpma Hwrite Hserved.
  unfold scalar_write_range in Hwrite.
  destruct (pma_mem_type attrs) eqn:Htype; [reflexivity|].
  destruct Hwrite as (fault & writes_io & Hio & Hwrites & Hresult).
  injection Hresult as Hfault Hbuffer. subst fault writes.
  cbn [scalar_drain_txns map app] in Hserved.
  set (w := scalar_uniform_width pa len).
  set (n := width_bytes w).
  set (count := (len / n)%nat).
  assert (Hcover : (count * n = len)%nat) by exact (scalar_uniform_width_covers pa len).
  assert (Hcount : (0 < count)%nat) by nia.
  assert (Hbase : 0x80000000 <= bv_unsigned pa).
  { unfold scalar_physical_checks in Hio. fold w n count in Hio.
    destruct count as [|count]; [lia|].
    cbn [seq map Nat.mul Z.of_nat] in Hio.
    rewrite bv_add_Z_0 in Hio.
    exact (scalar_served_write_io_head_in_ram 0x80000000 ram_size pa w _ _ _ writes_io suffix
      ram final Hio Hserved). }
  pose proof (scalar_sail_store_pma_in_ram_is_main_memory ram_size 0 pa (Z.of_nat len)
    attrs ltac:(lia) Hbase Hpma) as Hmain.
  congruence.
Qed.
