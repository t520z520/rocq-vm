(** Derive concrete STORE translation witnesses from the served source step. *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import base bitvector.definitions.
From SailStdpp Require Import Operators_mwords.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Hart Sv39.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailScalarPhysicalBus ScalarAccessGeometry
  ScalarAccessMisalignedRam ScalarAccessSourceRoutedStoreRangeBridge
  ScalarAccessSourceServedTranslationWitness ScalarAccessSourceRoutedStoreNonempty.

Import ListNotations.
Open Scope Z_scope.

Local Definition board := sail_rva20s64_board_config 0x80000000.
Local Definition cfg := board_to_platform_cfg board 0%nat.
Local Definition ram_bus := ram_bus_step 0x80000000 0x80000000.

Local Definition served_store :=
  scalar_source_served_translation_above 0x80000000 0x80000000.

Definition scalar_exact_board_served_store_witness sys h w (imm : bv 12) rs1 rs2 tlb : Prop :=
  let ram := sys_ram sys in
  let cs := hart_csr h in
  let priv := hart_priv h in
  let va := bv_add (read_xreg h rs1) (sext64 imm) in
  let room := 4096 - bv_unsigned va mod 4096 in
  let bytes := word_to_le_bytes w (read_xreg h rs2) in
  let first := fun pa tlb' => served_store ram cfg cs tlb priv AccStore va pa tlb' in
  if is_aligned va w then exists pa tlb', first pa tlb'
  else if translation_active cs (effective_priv cs priv AccStore) && (room <? width_bytes_Z w)
  then exists pa tlb' pa_high tlb'',
    first pa tlb' /\
    served_store (mem_write_bytes ram pa (firstn (Z.to_nat room) bytes))
      cfg cs tlb' priv AccStore (@add_vec_int 64 va room) pa_high tlb''
  else exists pa tlb', first pa tlb'.

Theorem scalar_exact_board_store_repair_witness_from_served_store
    sys h w (imm : bv 12) rs1 rs2 tlb buffer final_tlb txns final_ram :
  hart_sbuf h = [] ->
  Forall (fun t => req_in_range 0x80000000 0x80000000 (fst t) = true) txns ->
  store_scalar_using translate_addr_direct cfg (hart_csr h) (hart_priv h) (hart_sbuf h)
    tlb (bv_add (read_xreg h rs1) (sext64 imm)) w
    (word_to_le_bytes w (read_xreg h rs2)) txns (StoreOk buffer final_tlb) ->
  bus_txns_step ram_bus txns (sys_ram sys) final_ram ->
  scalar_exact_board_served_store_witness sys h w imm rs1 rs2 tlb.
Proof.
  intros Hempty Haperture Hstore Hbus.
  rewrite Hempty in Hstore.
  unfold scalar_exact_board_served_store_witness.
  cbn beta zeta.
  set (ram := sys_ram sys) in *.
  set (cs := hart_csr h) in *.
  set (priv := hart_priv h) in *.
  set (va := bv_add (read_xreg h rs1) (sext64 imm)) in *.
  set (room := 4096 - bv_unsigned va mod 4096).
  set (paged := translation_active cs (effective_priv cs priv AccStore)).
  destruct (is_aligned va w) eqn:Halign.
  - destruct (scalar_source_routed_aligned_store_translation cs priv [] tlb va w _
      txns buffer final_tlb ram final_ram Halign Haperture Hstore Hbus)
      as (pa & walk & Htranslate & Hwalk & Hlo).
    exists pa, final_tlb, walk. repeat apply conj; assumption.
  - assert (Hnonnegative : 0 < room).
    { unfold room. pose proof (Z.mod_pos_bound (bv_unsigned va) 4096 ltac:(lia)). lia. }
    destruct (paged && (room <? width_bytes_Z w))%bool eqn:Hsplit.
    + assert (Hsmall : room < width_bytes_Z w).
      { apply andb_true_iff in Hsplit. destruct Hsplit as [_ Hlt].
        now apply Z.ltb_lt in Hlt. }
      pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct
        cfg cs priv [] tlb va w (word_to_le_bytes w (read_xreg h rs2)) txns
        (StoreOk buffer final_tlb) eq_refl Halign) Hstore) as Hranges.
      unfold scalar_virtual_ranges in Hranges.
      fold paged room in Hranges.
      change (width_bytes_Z w) with (Z.of_nat (width_bytes w)) in Hsplit.
      rewrite Hsplit in Hranges.
      assert (Hlenlo : (0 < Z.to_nat room)%nat) by lia.
      assert (Hlenhi : (0 < width_bytes w - Z.to_nat room)%nat)
        by (unfold width_bytes_Z in Hsmall; lia).
      assert (Hlength : (Z.to_nat room + (width_bytes w - Z.to_nat room) <=
          length (word_to_le_bytes w (read_xreg h rs2)))%nat).
      { rewrite length_word_to_le_bytes. unfold width_bytes_Z in Hsmall. lia. }
      pose proof (scalar_source_routed_split_ranges_buffer_nonempty
        0x80000000 cs priv tlb va (Z.to_nat room) (bv_add_Z va room)
        (width_bytes w - Z.to_nat room)%nat _ txns buffer final_tlb ram final_ram
        ltac:(lia) Hlenlo Hlenhi Hlength Hranges Hbus) as Hnonempty.
      destruct (scalar_source_routed_split_store_ranges cs priv tlb
        va (Z.to_nat room) (bv_add_Z va room) (width_bytes w - Z.to_nat room)%nat _
        txns buffer final_tlb ram final_ram Hlenlo Hlenhi Hranges Hbus Hnonempty)
        as (pa_low & mid_tlb & walk_low & pa_high & walk_high &
          Htrans_low & Hwalk_low & Htrans_high & Hwalk_high & Hlo & Hhi & _).
      unfold sail_physical_byte_range in Hlo, Hhi.
      apply bool_decide_eq_true_1 in Hlo, Hhi.
      rewrite sail_scalar_address_offset.
      exists pa_low, mid_tlb, pa_high, final_tlb. split.
      * exists walk_low. exact (conj Htrans_low (conj Hwalk_low (proj1 Hlo))).
      * exists walk_high. exact (conj Htrans_high (conj Hwalk_high (proj1 Hhi))).
    + assert (Hsingle : scalar_virtual_ranges paged va w = [(va, width_bytes w)]).
      { unfold scalar_virtual_ranges. fold room.
        change (width_bytes_Z w) with (Z.of_nat (width_bytes w)) in Hsplit.
        now rewrite Hsplit. }
      pose proof (proj1 (store_scalar_using_misaligned_ranges translate_addr_direct
        cfg cs priv [] tlb va w (word_to_le_bytes w (read_xreg h rs2)) txns
        (StoreOk buffer final_tlb) eq_refl Halign) Hstore) as Hranges.
      fold paged in Hranges. rewrite Hsingle in Hranges.
      assert (Hlength : (width_bytes w <=
          length (word_to_le_bytes w (read_xreg h rs2)))%nat)
        by now rewrite length_word_to_le_bytes.
      pose proof (scalar_source_routed_single_range_buffer_nonempty
        0x80000000 cs priv tlb va (width_bytes w) _ txns buffer final_tlb ram final_ram
        ltac:(lia) ltac:(destruct w; cbv [width_bytes]; lia) Hlength Hranges Hbus)
        as Hnonempty.
      destruct (scalar_source_routed_single_store_range cs priv tlb va w (read_xreg h rs2)
        txns buffer final_tlb ram final_ram Halign Hsingle Hstore Hbus Hnonempty)
        as (pa & Htranslate & Hwalk & _ & _ & Hrange).
      unfold sail_physical_byte_range in Hrange.
      apply bool_decide_eq_true_1 in Hrange.
      exists pa, final_tlb, txns.
      exact (conj Htranslate (conj Hwalk (proj1 Hrange))).
Qed.
