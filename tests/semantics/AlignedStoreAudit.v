(** Regression witness for aligned-store tearing in the byte-drain model.
    The initial state has two M-mode harts in Bare mode, separate cached
    programs backed by RAM, empty buffers, and a zero data word.
    Hart 0 executes sw a0,0(a1), then drains one byte. Hart 1 executes
    lw a2,0(a1). This is a counterexample from an explicit state, not a
    proof of reachability from reset. After a fix, replace this positive
    witness with a no-tearing theorem and a non-vacuity test. *)
From Stdlib Require Import List ZArith.
From stdpp Require Import gmap bitvector.definitions.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface RAM CLINT PLIC UART VirtioBlk.
From RocqVM.ISA Require Import Ast Decode FloatOps CSR Hart PMP Sv39.
From RocqVM.Machine Require Import Virt.
Import ListNotations.
Open Scope Z_scope.
Local Definition board := qemu_virt_config 2 0x80000000.
Local Definition a : paddr := Z_to_bv 64 0x80000000.
Local Definition pc0 := Z_to_bv 64 0x80001000.
Local Definition pc1 := Z_to_bv 64 0x80002000.
Local Definition value := Z_to_bv 64 0x11223344.
Local Definition torn := Z_to_bv 64 0x44.
Local Definition ic pc lo hi :=
  icache_insert_half (icache_insert_half ∅ pc (Z_to_bv 16 lo))
    (bv_add_Z pc 2) (Z_to_bv 16 hi).
Local Definition writer := set_icache
  (write_xreg (init_hart_state pc0 a 0) (Z_to_bv 5 10) value)
  (ic pc0 0xa023 0x00a5).
Local Definition reader := set_icache (init_hart_state pc1 a 1) (ic pc1 0xa603 5).
Local Definition ram := mem_write_bytes
  (mem_write_bytes empty_ram pc0 (word_to_le_bytes W4 (Z_to_bv 64 0x00a5a023)))
  pc1 (word_to_le_bytes W4 (Z_to_bv 64 0x0005a603)).
Local Definition start := mkSysState (<[0%nat:=writer]> {[1%nat:=reader]})
  empty_rom ram init_clint_state init_plic_state init_uart_state (init_virtio_blk ∅ 0).
Local Definition buf := sbuf_enqueue_bytes [] a (word_to_le_bytes W4 value).
Local Definition written := retire_to (set_sbuf writer buf) (bv_add_Z pc0 4).
Local Definition loaded := retire_to (write_xreg reader (Z_to_bv 5 12) torn) (bv_add_Z pc1 4).
Ltac calc := vm_compute; reflexivity.
Ltac half addr := eapply FetchHalf_ICacheHit with (pa:=addr);
  [apply Trans_Bare; calc | calc | vm_compute; discriminate | calc].
Ltac fetch pc lo hi :=
  refine (Fetch_32Ok _ _ _ [] [] (Z_to_bv 16 lo) (Z_to_bv 16 hi)
    ∅ (ic pc lo hi) ∅ (ic pc lo hi) _ _ _ _);
  [calc | half pc | calc | half (bv_add_Z pc 2)].
Definition program_at (h : HartState) (p : paddr) (lo hi : Z) :=
  hart_pc h = p /\
  icache_lookup_half (hart_icache h) p = Some (Z_to_bv 16 lo) /\
  icache_lookup_half (hart_icache h) (bv_add_Z p 2) = Some (Z_to_bv 16 hi) /\
  bv_unsigned (le_bytes_to_word64 (mem_read_bytes (sys_ram start) p 4)) =
    lo + 65536 * hi.

Lemma initial_code_matches :
  program_at writer pc0 0xa023 0x00a5 /\ program_at reader pc1 0xa603 5.
Proof. unfold program_at. repeat split; calc. Qed.

Section Proofs.
Context `{FloatOps}.
Lemma sw : board_hart_step board 0 start writer (HBus []) written.
Proof.
  unfold board_hart_step. cbn [board qemu_virt_config vb_sail_profile].
  refine (Step_Store _ _ _ writer [] [] 4 (Z_to_bv 32 0x00a5a023)
    ∅ (ic pc0 0xa023 0x00a5) W4 (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 64 0)
    buf ∅ _ _ _ _).
  - reflexivity.
  - calc.
  - replace (Some (I_Store W4 (Z_to_bv 5 11) (Z_to_bv 5 10) (Z_to_bv 64 0))) with (decode32 (Z_to_bv 32 0x00a5a023)) by (vm_compute; f_equal; f_equal; apply bv_eq; reflexivity).
    fetch pc0 0xa023 0x00a5.
  - unfold store_scalar_using.
    eapply StoreChunks_Step with (txns1:=[]) (txns2:=[]) (sbuf1:=buf) (tlb1:=∅).
    + eapply StoreChunk_RamOk with (attrs:=pma_ram_attrs) (pa:=a);
        [apply Trans_Bare; calc | calc | calc | reflexivity].
    + constructor.
Qed.
Local Definition commit (s : SysState) (n : nat) h :=
  BuildSysState (<[n:=h]> (sys_harts s)) (sys_rom s) (sys_ram s) (sys_clint s)
    (sys_plic s) (sys_uart s) (sys_blk s) (sys_sig s).
Local Definition s1 := commit start 0 written.
Local Definition one := BusStore a W1 torn.
Local Definition after_byte := BuildSysState
  (snoop_all_harts board (MasterHart 0) one (sys_harts s1)) (sys_rom s1)
  (mem_write_bytes ram a (word_to_le_bytes W1 torn)) (sys_clint s1)
  (sys_plic s1) (sys_uart s1) (sys_blk s1) (sys_sig s1).
Local Definition s2 := commit after_byte 0 (set_sbuf written (tl buf)).
Local Definition read_req := BusLoad a W4 RData.
Local Definition after_read := BuildSysState
  (snoop_all_harts board (MasterHart 1) read_req (sys_harts s2)) (sys_rom s2)
  (sys_ram s2) (sys_clint s2) (sys_plic s2) (sys_uart s2) (sys_blk s2) (sys_sig s2).
Local Definition s3 := commit after_read 1 loaded.

Lemma lw : board_hart_step board 1 s2 reader (HBus [(read_req, BusOk torn)]) loaded.
Proof.
  refine (Step_Load (board_to_platform_cfg board 1) (derive_irqs board s2 1)
    (clint_mtime (sys_clint s2)) reader [] [(read_req, BusOk torn)] 4
    (Z_to_bv 32 0x0005a603) ∅ (ic pc1 0xa603 5) W4 true
    (Z_to_bv 5 12) (Z_to_bv 5 11) (Z_to_bv 64 0)
    (word_to_le_bytes W4 torn) ∅ _ _ _ _).
  - reflexivity.
  - calc.
  - replace (Some (I_Load W4 true (Z_to_bv 5 12) (Z_to_bv 5 11) (Z_to_bv 64 0)))
      with (decode32 (Z_to_bv 32 0x0005a603)) by
        (vm_compute; f_equal; f_equal; apply bv_eq; reflexivity).
    fetch pc1 0xa603 5.
  - unfold load_scalar_using.
    eapply LoadChunks_Step with (txns1:=[(read_req, BusOk torn)]) (txns2:=[])
      (bs1:=word_to_le_bytes W4 torn) (tlb1:=∅) (res2:=LoadOk [] ∅).
    + eapply LoadChunk_RamOk with (attrs:=pma_ram_attrs) (pa:=a) (txns:=[]) (rdata:=torn);
        [apply Trans_Bare; calc | calc | calc | reflexivity].
    + constructor.
Qed.
Theorem aligned_sw_torn_lw :
  is_aligned a W4 = true /\
  le_bytes_to_word64 (mem_read_bytes (sys_ram start) a 4) = Z_to_bv 64 0 /\
  read_xreg writer (Z_to_bv 5 10) = value /\
  sys_step board start EvSilent s1 /\
  sys_step board s1 EvSilent s2 /\
  sys_step board s2 EvSilent s3 /\
  (sys_harts s3 !! 1%nat) = Some loaded /\
  read_xreg loaded (Z_to_bv 5 12) = torn /\
  bv_unsigned torn = 0x44 /\ bv_unsigned value = 0x11223344.
Proof.
  split; [calc|]. split; [calc|]. split; [calc|].
  split.
  { eapply Sys_HartBus with (hid:=0%nat) (h:=writer) (txns:=[]) (sys1:=start).
    - reflexivity.
    - exact sw.
    - constructor. }
  split.
  { eapply Sys_HartBus with (hid:=0%nat) (h:=written)
      (txns:=[(one, BusOk (Z_to_bv 64 0))]) (sys1:=after_byte).
    - reflexivity.
    - apply Step_SbufDrain with (e:=mkStoreBufEntry a (Z_to_bv 8 0x44)). reflexivity.
    - eapply BusTxns_Cons with (s1:=after_byte); [|constructor].
      apply Route_RAM; [calc|]. apply Ram_Store. calc. }
  split.
  { eapply Sys_HartBus with (hid:=1%nat) (h:=reader)
      (txns:=[(read_req, BusOk torn)]) (sys1:=after_read).
    - reflexivity.
    - exact lw.
    - eapply BusTxns_Cons with (s1:=after_read); [|constructor].
      apply Route_RAM; [calc|]. apply Ram_Load. calc. }
  repeat split; reflexivity.
Qed.
End Proofs.
Print Assumptions initial_code_matches.
Print Assumptions aligned_sw_torn_lw.

(** In contrast to choosing an old instruction view, eviction after a
    fresh fill cannot uncover an older cached byte at the same address.
    This only addresses the cache arm, with no intervening refill. *)
Lemma no_old_half_after_fresh_fill (prior later : ICacheState) :
  later ⊆ icache_insert_half prior a (Z_to_bv 16 0x3344) ->
  icache_lookup_half later a <> Some (Z_to_bv 16 0).
Proof.
  intros Hsub. unfold icache_lookup_half.
  destruct (later !! a) as [lo|] eqn:Hlo;
    destruct (later !! bv_add_Z a 1) as [hi|] eqn:Hhi; try discriminate.
  pose proof (lookup_weaken _ _ _ _ Hlo Hsub) as L.
  pose proof (lookup_weaken _ _ _ _ Hhi Hsub) as U.
  unfold icache_insert_half in L, U.
  set (b0 := bv_extract 0 8 (Z_to_bv 16 0x3344)) in *.
  set (b1 := bv_extract 8 8 (Z_to_bv 16 0x3344)) in *.
  set (p := bv_add_Z a 1) in *.
  rewrite (lookup_insert_ne (<[a:=b0]> prior) p a b1) in L by
    (intro E; apply (f_equal bv_unsigned) in E; vm_compute in E; discriminate).
  rewrite (lookup_insert_eq prior a b0) in L.
  rewrite (lookup_insert_eq (<[a:=b0]> prior) p b1) in U.
  injection L as <-. injection U as <-.
  intro E. injection E as E.
  vm_compute in E. discriminate.
Qed.
Print Assumptions no_old_half_after_fresh_fill.
