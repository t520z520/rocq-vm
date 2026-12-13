(** * Lifting virtual RAM fragment correspondence to misaligned scalar operations *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From SailStdpp Require Import Values Operators_mwords.
From RocqVM.Base Require Import Types Platform.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR Sv39 Hart.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun SailPhysicalBus
  SailScalarPhysicalBus RamChunks ScalarAccessReadRam ScalarAccessWriteRangeSource.

Import ListNotations.
Open Scope Z_scope.

Lemma load_scalar_using_misaligned_ranges translate cfg cs priv sbuf tlb va w txns result :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  load_scalar_using translate cfg cs priv sbuf tlb va w txns result <->
  scalar_read_ranges translate cfg cs priv sbuf tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
    txns result.
Proof.
  intros Hpolicy Hmisaligned. unfold load_scalar_using.
  now rewrite Hpolicy, Hmisaligned.
Qed.

Lemma store_scalar_using_misaligned_ranges translate cfg cs priv sbuf tlb va w bytes txns result :
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  store_scalar_using translate cfg cs priv sbuf tlb va w bytes txns result <->
  scalar_write_ranges translate cfg cs priv sbuf tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w)
    bytes txns result.
Proof.
  intros Hpolicy Hmisaligned. unfold store_scalar_using.
  now rewrite Hpolicy, Hmisaligned.
Qed.

Lemma scalar_ram_split_load_bytes_length ram pa_low pa_high w first :
  0 < first < width_bytes_Z w ->
  length (mem_read_bytes ram pa_low (Z.to_nat first) ++
          mem_read_bytes ram pa_high (Z.to_nat (width_bytes_Z w - first))) =
    width_bytes w.
Proof.
  intro Hfirst. rewrite app_length, !length_mem_read_bytes.
  apply Nat2Z.inj. rewrite Nat2Z.inj_add, !Z2Nat.id by lia.
  unfold width_bytes_Z. lia.
Qed.

(** The input fragment run is the result of
    [scalar_virtual_ram_load_range_agrees]. *)
Theorem scalar_misaligned_virtual_ram_load_single bcfg cfg translate cs priv tlb tlb'
    s final rom ram va pa w ai walk reads trace :
  let len := width_bytes w in
  let bytes := mem_read_bytes ram pa len in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_read_ranges translate cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
    (walk ++ reads) (LoadOk bytes tlb') ->
  bus_txns_step bus walk ram ram ->
  bus_txns_step bus reads ram ram ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (scalar_ram_read_payload ram pa len)) (final, mem) trace ->
  length bytes = len /\
  load_scalar_using translate cfg cs priv [] tlb va w (walk ++ reads) (LoadOk bytes tlb') /\
  bus_txns_step bus (walk ++ reads) ram ram /\
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) (width_bytes_Z w) (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (scalar_ram_read_payload ram pa len)) (final, mem) trace.
Proof.
  intros len bytes mem handle bus Hpolicy Hmisaligned Hsource Hwalk Hreads Hsail.
  split; [apply length_mem_read_bytes |].
  split.
  - exact (proj2 (load_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w
      (walk ++ reads) (LoadOk bytes tlb') Hpolicy Hmisaligned) Hsource).
  - split; [eapply bus_txns_step_append; eassumption | exact Hsail].
Qed.

(** At a page split, the source executes each fragment's walk followed by
    its reads. The combined word is the one returned by the virtual run. *)
Theorem scalar_misaligned_virtual_ram_load_split bcfg cfg translate cs priv tlb final_tlb
    s final rom ram va pa_low pa_high w ai first walk_low reads_low walk_high reads_high trace :
  let width := width_bytes_Z w in
  let bytes := mem_read_bytes ram pa_low (Z.to_nat first) ++
               mem_read_bytes ram pa_high (Z.to_nat (width - first)) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  let txns := (walk_low ++ reads_low) ++ (walk_high ++ reads_high) in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  0 < first < width ->
  scalar_read_ranges translate cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccLoad)) va w)
    txns (LoadOk bytes final_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus reads_low ram ram ->
  bus_txns_step bus walk_high ram ram ->
  bus_txns_step bus reads_high ram ram ->
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (Z_to_bv _ (little_endian_to_bv 8 bytes))) (final, mem) trace ->
  length bytes = width_bytes w /\
  load_scalar_using translate cfg cs priv [] tlb va w txns (LoadOk bytes final_tlb) /\
  bus_txns_step bus txns ram ram /\
  sail_run handle
    (Sail.vmem_read_addr (ST.Virtaddr va) width (ST.Load ST.Data) ai false false false)
    (s, mem) (Values.Ok (Z_to_bv _ (little_endian_to_bv 8 bytes))) (final, mem) trace.
Proof.
  intros width bytes mem handle bus txns Hpolicy Hmisaligned Hsplit Hsource
    Hwalk1 Hreads1 Hwalk2 Hreads2 Hsail.
  split; [now apply scalar_ram_split_load_bytes_length |].
  split.
  - exact (proj2 (load_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w
      txns (LoadOk bytes final_tlb) Hpolicy Hmisaligned) Hsource).
  - split; [|exact Hsail].
    unfold txns. apply bus_txns_step_append with (s1 := ram);
      eapply bus_txns_step_append; eassumption.
Qed.

(** A successful single RAM fragment retains its complete store buffer.
    The macro's final drain commits that buffer after the source walk. *)
Theorem scalar_misaligned_virtual_ram_store_single bcfg cfg translate cs priv tlb tlb'
    s final rom ram final_ram va w ai (value : mword (8 * width_bytes_Z w)) buffer walk trace :
  let width := width_bytes_Z w in
  let bytes := bv_to_little_endian width 8 (bv_unsigned value) in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let bus := ram_bus_step (vb_ram_base bcfg) (vb_ram_size bcfg) in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  scalar_write_ranges translate cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w)
    bytes walk (StoreOk buffer tlb') ->
  bus_txns_step bus walk ram ram ->
  bus_txns_step bus (scalar_drain_txns buffer) ram final_ram ->
  sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace ->
  store_scalar_using translate cfg cs priv [] tlb va w bytes walk (StoreOk buffer tlb') /\
  bus_txns_step bus walk ram ram /\
  bus_txns_step bus (scalar_drain_txns buffer) ram final_ram /\
  bus_txns_step bus (walk ++ scalar_drain_txns buffer) ram final_ram /\
  sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace.
Proof.
  intros width bytes mem handle bus Hpolicy Hmisaligned Hsource Hwalk Hdrain Hsail.
  split.
  - exact (proj2 (store_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w
      bytes walk (StoreOk buffer tlb') Hpolicy Hmisaligned) Hsource).
  - split; [exact Hwalk | split; [exact Hdrain |]].
    split; [eapply bus_txns_step_append; eassumption | exact Hsail].
Qed.

(** The low fragment commits before the high walk. In particular, the
    high PTW runs against the updated RAM, even when it reads a PTE
    overwritten by the low fragment. *)
Theorem scalar_misaligned_virtual_ram_store_split bcfg cfg translate cs priv tlb final_tlb
    s final rom ram final_ram va pa_low w ai first
    (value : mword (8 * width_bytes_Z w)) high_buffer walk_low walk_high trace :
  let width := width_bytes_Z w in
  let bytes := bv_to_little_endian width 8 (bv_unsigned value) in
  let low_bytes := firstn (Z.to_nat first) bytes in
  let low_buffer := sbuf_enqueue_bytes_aux pa_low low_bytes in
  let mid_ram := mem_write_bytes ram pa_low low_bytes in
  let data_txns := walk_low ++ scalar_drain_txns low_buffer ++ walk_high in
  let mem := mkSailPhysicalMemory rom ram in
  let handle := sail_scalar_physical_effects bcfg in
  let base := vb_ram_base bcfg in
  let size := vb_ram_size bcfg in
  let bus := ram_bus_step base size in
  cfg_sail_scalar_access cfg = true ->
  is_aligned va w = false ->
  0 < first < width ->
  base <= bv_unsigned pa_low ->
  bv_unsigned pa_low + first <= base + size ->
  bv_unsigned pa_low + first < bv_modulus 64 ->
  scalar_write_ranges translate cfg cs priv [] tlb
    (scalar_virtual_ranges (translation_active cs (effective_priv cs priv AccStore)) va w)
    bytes data_txns (StoreOk high_buffer final_tlb) ->
  bus_txns_step bus walk_low ram ram ->
  bus_txns_step bus walk_high mid_ram mid_ram ->
  bus_txns_step bus (scalar_drain_txns high_buffer) mid_ram final_ram ->
  sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace ->
  store_scalar_using translate cfg cs priv [] tlb va w bytes data_txns (StoreOk high_buffer final_tlb) /\
  bus_txns_step bus data_txns ram mid_ram /\
  bus_txns_step bus (scalar_drain_txns high_buffer) mid_ram final_ram /\
  bus_txns_step bus (data_txns ++ scalar_drain_txns high_buffer) ram final_ram /\
  sail_run handle
    (Sail.vmem_write_addr (ST.Virtaddr va) width value (ST.Store ST.Data) ai false false false)
    (s, mem) (Values.Ok true) (final, mkSailPhysicalMemory rom final_ram) trace.
Proof.
  intros width bytes low_bytes low_buffer mid_ram data_txns mem handle base size bus
    Hpolicy Hmisaligned Hsplit Hlo Hhi Hwrap Hsource Hwalk1 Hwalk2 Hdrain2 Hsail.
  assert (Hnat : Z.of_nat (Z.to_nat first) = first) by (apply Z2Nat.id; lia).
  pose proof (scalar_ram_write_fragment_drains base size ram pa_low (Z.to_nat first) bytes
    Hlo ltac:(now rewrite Hnat) ltac:(now rewrite Hnat)) as Hdrain1.
  cbv zeta in Hdrain1. fold low_bytes low_buffer mid_ram bus in Hdrain1.
  assert (Hdata : bus_txns_step bus data_txns ram mid_ram).
  { unfold data_txns. apply bus_txns_step_append with (s1 := ram); [exact Hwalk1 |].
    now apply bus_txns_step_append with (s1 := mid_ram). }
  split.
  - exact (proj2 (store_scalar_using_misaligned_ranges translate cfg cs priv [] tlb va w
      bytes data_txns (StoreOk high_buffer final_tlb) Hpolicy Hmisaligned) Hsource).
  - split; [exact Hdata | split; [exact Hdrain2 |]].
    split; [eapply bus_txns_step_append; eassumption | exact Hsail].
Qed.
