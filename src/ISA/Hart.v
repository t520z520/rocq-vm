From Stdlib Require Import ZArith List Bool.
From stdpp Require Import base numbers bitvector.definitions gmap sets.
From RocqVM.Base Require Import Types BitOps Platform.
From RocqVM.Bus Require Import Interface.
From RocqVM.ISA Require Import Ast Decode IntArith FloatOps PMP CSR Sv39.

Import ListNotations.
Open Scope Z_scope.

(** * Single-Hart RVA20S64 + Ztso Small-Step Operational Semantics

    Combines:
    - Single-Source-of-Truth [HartState]
    - Byte-granular [Ztso] FIFO Store Buffer with Store-to-Load forwarding
    - Non-deterministic abstract TLB ([Sv39]) and abstract I-Cache ([FENCE.I])
    - [Zicclsm] split misaligned scalar loads/stores
    - Parameterized [FloatOps] (instantiated with [FlocqFloatOps] in production)
    - Clean family-grouped [Inductive hart_step] *)

(** ** Ztso Byte-Granular Store Buffer *)

Record StoreBufEntry : Type := mkStoreBufEntry {
  sb_addr : paddr;
  sb_byte : byte;
}.

Definition ICacheState := gmap paddr byte.

(** Look up the newest buffered byte for physical address [pa] in [sbuf]. *)
Fixpoint sbuf_lookup_byte (sbuf : list StoreBufEntry) (pa : paddr) : option byte :=
  match sbuf with
  | [] => None
  | e :: rest =>
      match sbuf_lookup_byte rest pa with
      | Some b => Some b
      | None => if bool_decide (sb_addr e = pa) then Some (sb_byte e) else None
      end
  end.

Fixpoint sbuf_enqueue_bytes_aux (pa : paddr) (bs : list byte) : list StoreBufEntry :=
  match bs with
  | [] => []
  | b :: rest => mkStoreBufEntry pa b :: sbuf_enqueue_bytes_aux (bv_add_Z pa 1) rest
  end.

Definition sbuf_enqueue_bytes (sbuf : list StoreBufEntry) (pa : paddr) (bs : list byte)
  : list StoreBufEntry :=
  sbuf ++ sbuf_enqueue_bytes_aux pa bs.

(** Overlay buffered bytes from [sbuf] onto a raw word read from RAM. *)
Fixpoint sbuf_overlay_bytes
    (sbuf : list StoreBufEntry) (pa : paddr) (bs : list byte) : list byte :=
  match bs with
  | [] => []
  | b :: rest =>
      let b' := match sbuf_lookup_byte sbuf pa with Some sb => sb | None => b end in
      b' :: sbuf_overlay_bytes sbuf (bv_add_Z pa 1) rest
  end.

(** ** Single-Source-of-Truth Hart State *)

Record HartState : Type := mkHartState {
  hart_priv        : PrivilegeMode;
  hart_pc          : word64;
  hart_xregs       : reg_id -> word64;
  hart_fregs       : freg_id -> word64;
  hart_csr         : CsrState;
  hart_reservation : option paddr;
  hart_wait        : bool;
  hart_sbuf        : list StoreBufEntry;
  hart_tlb         : TlbState;
  hart_icache      : ICacheState;
}.

Definition read_xreg (h : HartState) (r : reg_id) : word64 :=
  if bool_decide (bv_unsigned r = 0) then Z_to_bv 64 0
  else hart_xregs h r.

Definition write_xreg (h : HartState) (r : reg_id) (v : word64) : HartState :=
  if bool_decide (bv_unsigned r = 0) then h
  else
    mkHartState
      (hart_priv h) (hart_pc h)
      (fun r' => if bool_decide (r' = r) then v else hart_xregs h r')
      (hart_fregs h) (hart_csr h) (hart_reservation h) (hart_wait h)
      (hart_sbuf h) (hart_tlb h) (hart_icache h).

Definition read_freg (h : HartState) (r : freg_id) : word64 :=
  hart_fregs h r.

Definition write_freg (h : HartState) (r : freg_id) (v : word64) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h)
    (fun r' => if bool_decide (r' = r) then v else hart_fregs h r')
    (dirty_fs (hart_csr h)) (hart_reservation h) (hart_wait h)
    (hart_sbuf h) (hart_tlb h) (hart_icache h).

Definition set_pc (h : HartState) (pc' : word64) : HartState :=
  mkHartState
    (hart_priv h) pc' (hart_xregs h) (hart_fregs h) (hart_csr h)
    (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h).

Definition set_csr (h : HartState) (cs' : CsrState) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) cs'
    (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h).

Definition set_sbuf (h : HartState) (sb' : list StoreBufEntry) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) (hart_csr h)
    (hart_reservation h) (hart_wait h) sb' (hart_tlb h) (hart_icache h).

Definition set_tlb (h : HartState) (tlb' : TlbState) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) (hart_csr h)
    (hart_reservation h) (hart_wait h) (hart_sbuf h) tlb' (hart_icache h).

Definition set_icache (h : HartState) (ic' : ICacheState) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) (hart_csr h)
    (hart_reservation h) (hart_wait h) (hart_sbuf h) (hart_tlb h) ic'.

Definition set_reservation (h : HartState) (rsrv' : option paddr) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) (hart_csr h)
    rsrv' (hart_wait h) (hart_sbuf h) (hart_tlb h) (hart_icache h).

Definition set_wait (h : HartState) (w' : bool) : HartState :=
  mkHartState
    (hart_priv h) (hart_pc h) (hart_xregs h) (hart_fregs h) (hart_csr h)
    (hart_reservation h) w' (hart_sbuf h) (hart_tlb h) (hart_icache h).

(** Increment [mcycle] and [minstret] upon instruction retirement, respecting
    [mcountinhibit] bits 0 (CY) and 2 (IR). *)
Definition set_counters (cy ir : word64) (cs : CsrState) : CsrState :=
  mkCsrState
    (csr_misa cs) (csr_mstatus cs) (csr_medeleg cs) (csr_mideleg cs) (csr_mie cs) (csr_mip_sw cs)
    (csr_mtvec cs) (csr_mscratch cs) (csr_mepc cs) (csr_mcause cs) (csr_mtval cs)
    (csr_mcounteren cs) (csr_mcountinhibit cs) (csr_menvcfg cs)
    (csr_stvec cs) (csr_sscratch cs) (csr_sepc cs) (csr_scause cs) (csr_stval cs)
    (csr_satp cs) (csr_scounteren cs) (csr_senvcfg cs) (csr_stimecmp cs) (csr_fcsr cs)
    cy ir (csr_pmp cs).

Definition bump_counters_with (inc_cy inc_ir : bool) (cs : CsrState) : CsrState :=
  let cy' := if inc_cy then bv_add_Z (csr_mcycle cs) 1 else csr_mcycle cs in
  let ir' := if inc_ir then bv_add_Z (csr_minstret cs) 1 else csr_minstret cs in
  set_counters cy' ir' cs.

Definition bump_counters (retired : bool) (cs : CsrState) : CsrState :=
  bump_counters_with
    (negb (bv_bit (csr_mcountinhibit cs) 0))
    (retired && negb (bv_bit (csr_mcountinhibit cs) 2))
    cs.

Definition retire_to (h : HartState) (next_pc : word64) : HartState :=
  set_csr (set_pc h next_pc) (bump_counters true (hart_csr h)).

(** CSR-retirement counter update matching Sail/RISC-V privileged semantics:
    - [minstret] uses pre-write [mcountinhibit.IR] and suppresses increment when
      the retiring instruction writes [minstret] ([0xB02]).
    - [mcycle] uses post-write [mcountinhibit.CY] (matching post-step [tick_clock]). *)
Definition retire_csr_to
    (old_cs : CsrState) (csr : csr_addr) (do_write : bool)
    (h : HartState) (next_pc : word64) : HartState :=
  let cs' := hart_csr h in
  let inc_cy := negb (bv_bit (csr_mcountinhibit cs') 0) in
  let wrote_minstret := do_write && bool_decide (bv_unsigned csr = 0xB02) in
  let inc_ir := negb wrote_minstret && negb (bv_bit (csr_mcountinhibit old_cs) 2) in
  set_csr (set_pc h next_pc) (bump_counters_with inc_cy inc_ir cs').

Definition apply_trap
    (h : HartState) (is_irq : bool) (code : Z) (tval : word64) : HartState :=
  let '(priv', pc', cs') :=
    take_trap (hart_csr h) (hart_priv h) (hart_pc h) is_irq code tval
  in
  mkHartState
    priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters false cs')
    (hart_reservation h) false (hart_sbuf h) (hart_tlb h) (hart_icache h).

(** Reservation set match with granularity [2 ^ cfg_rsrv_exp] bytes. *)
Definition reservation_matches (cfg : PlatformConfig) (rsrv : option paddr) (pa : paddr) : bool :=
  match rsrv with
  | None => false
  | Some r =>
      let mask := Z.lnot (Z.ones (Z.of_N (cfg_rsrv_exp cfg))) in
      bool_decide (Z.land (bv_unsigned r) mask = Z.land (bv_unsigned pa) mask)
  end.

(** ** Zicclsm Misaligned Access Splitting (Increasing Address Order) *)

(** Split a scalar access [(va, w)] into naturally aligned chunks in increasing
    address order (matching [config/rocq-hart.json]: [default_allowed_within_exp = 0],
    [byte_by_byte = false], [order_decreasing = false]). *)
Definition max_aligned_width (a : Z) (rem : nat) : AccessWidth :=
  if (Nat.leb 8 rem && Z.eqb (a `mod` 8) 0)%bool then W8
  else if (Nat.leb 4 rem && Z.eqb (a `mod` 4) 0)%bool then W4
  else if (Nat.leb 2 rem && Z.eqb (a `mod` 2) 0)%bool then W2
  else W1.

Fixpoint split_chunks_aux (fuel : nat) (va : vaddr) (rem : nat) : list (vaddr * AccessWidth) :=
  match fuel, rem with
  | O, _ | _, O => []
  | S fuel', _ =>
      let w := max_aligned_width (bv_unsigned va) rem in
      let n := width_bytes w in
      (va, w) :: split_chunks_aux fuel' (bv_add_Z va (Z.of_nat n)) (rem - n)%nat
  end.

Definition split_access_chunks (va : vaddr) (w : AccessWidth) : list (vaddr * AccessWidth) :=
  split_chunks_aux 8%nat va (width_bytes w).

(** ** Instruction Fetch Relation (Sv39 + PMP + PMA + Abstract I-Cache) *)

Inductive HalfFetchRes : Type :=
| HalfOk    (h16 : word16) (tlb' : TlbState) (ic' : ICacheState)
| HalfFault (exc : Exception) (fault_va : vaddr).

Definition icache_lookup_half (ic : ICacheState) (pa : paddr) : option word16 :=
  match ic !! pa, ic !! (bv_add_Z pa 1) with
  | Some b0, Some b1 => Some (bv_concat 16 b1 b0)
  | _, _ => None
  end.

Definition icache_insert_half (ic : ICacheState) (pa : paddr) (h16 : word16) : ICacheState :=
  let b0 := bv_extract 0 8 h16 in
  let b1 := bv_extract 8 8 h16 in
  <[bv_add_Z pa 1 := b1]> (<[pa := b0]> ic).

Inductive fetch_half
    (cfg : PlatformConfig) (cs : CsrState) (tlb : TlbState) (ic : ICacheState)
    (priv : PrivilegeMode) (va : vaddr)
  : list BusTxn -> HalfFetchRes -> Prop :=
| FetchHalf_TransFault txns exc :
    translate_addr cfg cs tlb priv AccFetch va txns (TransFault exc) ->
    fetch_half cfg cs tlb ic priv va txns (HalfFault exc va)

| FetchHalf_PmpPmaFault txns pa tlb' :
    translate_addr cfg cs tlb priv AccFetch va txns (TransOk pa tlb') ->
    (pmp_check (csr_pmp cs) priv pa W2 AccFetch = false \/
     pma_check_access cfg pa W2 AccFetch false false = None) ->
    fetch_half cfg cs tlb ic priv va txns (HalfFault ExcInstrAccessFault va)

| FetchHalf_ICacheHit txns pa tlb' h16 :
    translate_addr cfg cs tlb priv AccFetch va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    icache_lookup_half ic pa = Some h16 ->
    fetch_half cfg cs tlb ic priv va txns (HalfOk h16 tlb' ic)

| FetchHalf_BusOk txns pa tlb' rdata :
    translate_addr cfg cs tlb priv AccFetch va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    let h16 := bv_extract 0 16 rdata in
    fetch_half cfg cs tlb ic priv va
      (txns ++ [(BusLoad pa W2 RFetch, BusOk rdata)])
      (HalfOk h16 tlb' (icache_insert_half ic pa h16))

| FetchHalf_BusFault txns pa tlb' :
    translate_addr cfg cs tlb priv AccFetch va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) priv pa W2 AccFetch = true ->
    pma_check_access cfg pa W2 AccFetch false false <> None ->
    fetch_half cfg cs tlb ic priv va
      (txns ++ [(BusLoad pa W2 RFetch, BusFault)])
      (HalfFault ExcInstrAccessFault va).

Inductive FetchResult : Type :=
| FetchOk    (len : Z) (raw : word32) (instr_opt : option Instr) (tlb' : TlbState) (ic' : ICacheState)
| FetchFault (exc : Exception) (fault_va : vaddr).

Inductive fetch_instr (cfg : PlatformConfig) (h : HartState)
  : list BusTxn -> FetchResult -> Prop :=
| Fetch_Misaligned :
    (* IALIGN = 16 with RVC: only odd PC is misaligned *)
    bv_bit (hart_pc h) 0 = true ->
    fetch_instr cfg h [] (FetchFault ExcInstrAddrMisaligned (hart_pc h))

| Fetch_LoFault txns exc fva :
    bv_bit (hart_pc h) 0 = false ->
    fetch_half cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
      txns (HalfFault exc fva) ->
    fetch_instr cfg h txns (FetchFault exc fva)

| Fetch_Compressed txns lo tlb1 ic1 :
    bv_bit (hart_pc h) 0 = false ->
    fetch_half cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
      txns (HalfOk lo tlb1 ic1) ->
    is_compressed lo = true ->
    fetch_instr cfg h txns (FetchOk 2 (zext32 lo) (decode16 lo) tlb1 ic1)

| Fetch_HiFault txns1 txns2 lo tlb1 ic1 exc fva :
    bv_bit (hart_pc h) 0 = false ->
    fetch_half cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
      txns1 (HalfOk lo tlb1 ic1) ->
    is_compressed lo = false ->
    fetch_half cfg (hart_csr h) tlb1 ic1 (hart_priv h) (bv_add_Z (hart_pc h) 2)
      txns2 (HalfFault exc fva) ->
    fetch_instr cfg h (txns1 ++ txns2) (FetchFault exc fva)

| Fetch_32Ok txns1 txns2 lo hi tlb1 ic1 tlb2 ic2 :
    bv_bit (hart_pc h) 0 = false ->
    fetch_half cfg (hart_csr h) (hart_tlb h) (hart_icache h) (hart_priv h) (hart_pc h)
      txns1 (HalfOk lo tlb1 ic1) ->
    is_compressed lo = false ->
    fetch_half cfg (hart_csr h) tlb1 ic1 (hart_priv h) (bv_add_Z (hart_pc h) 2)
      txns2 (HalfOk hi tlb2 ic2) ->
    let w32 := bv_concat 32 hi lo in
    fetch_instr cfg h (txns1 ++ txns2) (FetchOk 4 w32 (decode32 w32) tlb2 ic2).

(** ** Scalar Load / Store Relations (Sv39 + PMP + PMA + Ztso Store Buffer) *)

Inductive MemLoadRes : Type :=
| LoadOk    (bytes : list byte) (tlb' : TlbState)
| LoadFault (exc : Exception) (fault_va : vaddr).

Inductive load_chunk
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (sbuf : list StoreBufEntry) (tlb : TlbState) (va : vaddr) (w : AccessWidth)
  : list BusTxn -> MemLoadRes -> Prop :=
| LoadChunk_TransFault txns exc :
    translate_addr cfg cs tlb priv AccLoad va txns (TransFault exc) ->
    load_chunk cfg cs priv sbuf tlb va w txns (LoadFault exc va)

| LoadChunk_PmpPmaFault txns pa tlb' :
    let eff := effective_priv cs priv AccLoad in
    translate_addr cfg cs tlb priv AccLoad va txns (TransOk pa tlb') ->
    (pmp_check (csr_pmp cs) eff pa w AccLoad = false \/
     pma_check_access cfg pa w AccLoad false false = None) ->
    load_chunk cfg cs priv sbuf tlb va w txns (LoadFault ExcLoadAccessFault va)

| LoadChunk_RamOk txns pa tlb' attrs rdata :
    let eff := effective_priv cs priv AccLoad in
    translate_addr cfg cs tlb priv AccLoad va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
    pma_check_access cfg pa w AccLoad false false = Some attrs ->
    pma_mem_type attrs = MainMemory ->
    let raw_bs := word_to_le_bytes w rdata in
    let fwd_bs := sbuf_overlay_bytes sbuf pa raw_bs in
    load_chunk cfg cs priv sbuf tlb va w
      (txns ++ [(BusLoad pa w RData, BusOk rdata)])
      (LoadOk fwd_bs tlb')

| LoadChunk_IoOk txns pa tlb' attrs rdata :
    let eff := effective_priv cs priv AccLoad in
    translate_addr cfg cs tlb priv AccLoad va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
    pma_check_access cfg pa w AccLoad false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    (* Ztso IO ordering: drain Store Buffer before MMIO load *)
    sbuf = [] ->
    load_chunk cfg cs priv sbuf tlb va w
      (txns ++ [(BusLoad pa w RData, BusOk rdata)])
      (LoadOk (word_to_le_bytes w rdata) tlb')

| LoadChunk_BusFault txns pa tlb' attrs :
    let eff := effective_priv cs priv AccLoad in
    translate_addr cfg cs tlb priv AccLoad va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccLoad = true ->
    pma_check_access cfg pa w AccLoad false false = Some attrs ->
    (pma_mem_type attrs = MainMemory \/ sbuf = []) ->
    load_chunk cfg cs priv sbuf tlb va w
      (txns ++ [(BusLoad pa w RData, BusFault)])
      (LoadFault ExcLoadAccessFault va).

Inductive load_chunks
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (sbuf : list StoreBufEntry)
  : TlbState -> list (vaddr * AccessWidth) -> list BusTxn -> MemLoadRes -> Prop :=
| LoadChunks_Nil tlb :
    load_chunks cfg cs priv sbuf tlb [] [] (LoadOk [] tlb)

| LoadChunks_Fault tlb va w rest txns exc fva :
    load_chunk cfg cs priv sbuf tlb va w txns (LoadFault exc fva) ->
    load_chunks cfg cs priv sbuf tlb ((va, w) :: rest) txns (LoadFault exc fva)

| LoadChunks_Step tlb va w rest txns1 txns2 bs1 tlb1 res2 :
    load_chunk cfg cs priv sbuf tlb va w txns1 (LoadOk bs1 tlb1) ->
    load_chunks cfg cs priv sbuf tlb1 rest txns2 res2 ->
    let final_res :=
      match res2 with
      | LoadOk bs2 tlb2 => LoadOk (bs1 ++ bs2) tlb2
      | LoadFault exc fva => LoadFault exc fva
      end
    in
    load_chunks cfg cs priv sbuf tlb ((va, w) :: rest) (txns1 ++ txns2) final_res.

Inductive MemStoreRes : Type :=
| StoreOk    (sbuf' : list StoreBufEntry) (tlb' : TlbState)
| StoreFault (exc : Exception) (fault_va : vaddr) (sbuf' : list StoreBufEntry).

Inductive store_chunk
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
    (sbuf : list StoreBufEntry) (tlb : TlbState)
    (va : vaddr) (w : AccessWidth) (bs : list byte)
  : list BusTxn -> MemStoreRes -> Prop :=
| StoreChunk_TransFault txns exc :
    translate_addr cfg cs tlb priv AccStore va txns (TransFault exc) ->
    store_chunk cfg cs priv sbuf tlb va w bs txns (StoreFault exc va sbuf)

| StoreChunk_PmpPmaFault txns pa tlb' :
    let eff := effective_priv cs priv AccStore in
    translate_addr cfg cs tlb priv AccStore va txns (TransOk pa tlb') ->
    (pmp_check (csr_pmp cs) eff pa w AccStore = false \/
     pma_check_access cfg pa w AccStore false false = None) ->
    store_chunk cfg cs priv sbuf tlb va w bs txns (StoreFault ExcStoreAccessFault va sbuf)

| StoreChunk_RamOk txns pa tlb' attrs :
    let eff := effective_priv cs priv AccStore in
    translate_addr cfg cs tlb priv AccStore va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccStore = true ->
    pma_check_access cfg pa w AccStore false false = Some attrs ->
    pma_mem_type attrs = MainMemory ->
    (* Ztso: enqueue MainMemory store into per-hart FIFO Store Buffer *)
    store_chunk cfg cs priv sbuf tlb va w bs txns
      (StoreOk (sbuf_enqueue_bytes sbuf pa bs) tlb')

| StoreChunk_IoOk txns pa tlb' attrs rdummy :
    let eff := effective_priv cs priv AccStore in
    translate_addr cfg cs tlb priv AccStore va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccStore = true ->
    pma_check_access cfg pa w AccStore false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    sbuf = [] ->
    store_chunk cfg cs priv sbuf tlb va w bs
      (txns ++ [(BusStore pa w (le_bytes_to_word64 bs), BusOk rdummy)])
      (StoreOk [] tlb')

| StoreChunk_IoBusFault txns pa tlb' attrs :
    let eff := effective_priv cs priv AccStore in
    translate_addr cfg cs tlb priv AccStore va txns (TransOk pa tlb') ->
    pmp_check (csr_pmp cs) eff pa w AccStore = true ->
    pma_check_access cfg pa w AccStore false false = Some attrs ->
    pma_mem_type attrs = IOMemory ->
    sbuf = [] ->
    store_chunk cfg cs priv sbuf tlb va w bs
      (txns ++ [(BusStore pa w (le_bytes_to_word64 bs), BusFault)])
      (StoreFault ExcStoreAccessFault va []).

Inductive store_chunks
    (cfg : PlatformConfig) (cs : CsrState) (priv : PrivilegeMode)
  : list StoreBufEntry -> TlbState -> list (vaddr * AccessWidth) -> list byte ->
    list BusTxn -> MemStoreRes -> Prop :=
| StoreChunks_Nil sbuf tlb bs :
    store_chunks cfg cs priv sbuf tlb [] bs [] (StoreOk sbuf tlb)

| StoreChunks_Fault sbuf tlb va w rest bs txns exc fva sbuf1 :
    let n := width_bytes w in
    store_chunk cfg cs priv sbuf tlb va w (firstn n bs) txns (StoreFault exc fva sbuf1) ->
    store_chunks cfg cs priv sbuf tlb ((va, w) :: rest) bs txns (StoreFault exc fva sbuf1)

| StoreChunks_Step sbuf tlb va w rest bs txns1 txns2 sbuf1 tlb1 res2 :
    let n := width_bytes w in
    store_chunk cfg cs priv sbuf tlb va w (firstn n bs) txns1 (StoreOk sbuf1 tlb1) ->
    store_chunks cfg cs priv sbuf1 tlb1 rest (skipn n bs) txns2 res2 ->
    store_chunks cfg cs priv sbuf tlb ((va, w) :: rest) bs (txns1 ++ txns2) res2.

(** ** Floating-Point Pure Execution Dispatchers *)

Section FpExec.
  Context `{FloatOps}.

  Definition negate_f32 (v : word32) : word32 := bv_set_bit v 31 (negb (f32_sign v)).
  Definition negate_f64 (v : word64) : word64 := bv_set_bit v 63 (negb (f64_sign v)).

  Definition eval_fp_arith_instr (h : HartState) (ins : Instr) : option (fp_flags * word64) :=
    match ins with
    | I_FFma Fp32 op rm_raw _ frs1 frs2 frs3 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := unbox_f32 (read_freg h frs1) in
            let b := unbox_f32 (read_freg h frs2) in
            let c := unbox_f32 (read_freg h frs3) in
            let '(fl, r) :=
              match op with
              | FmaMADD  => fp_f32_muladd rm a b c
              | FmaMSUB  => fp_f32_muladd rm a b (negate_f32 c)
              | FmaNMSUB => fp_f32_muladd rm (negate_f32 a) b c
              | FmaNMADD => fp_f32_muladd rm (negate_f32 a) b (negate_f32 c)
              end
            in
            Some (fl, box_f32 r)
        end
    | I_FFma Fp64 op rm_raw _ frs1 frs2 frs3 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := read_freg h frs1 in
            let b := read_freg h frs2 in
            let c := read_freg h frs3 in
            let '(fl, r) :=
              match op with
              | FmaMADD  => fp_f64_muladd rm a b c
              | FmaMSUB  => fp_f64_muladd rm a b (negate_f64 c)
              | FmaNMSUB => fp_f64_muladd rm (negate_f64 a) b c
              | FmaNMADD => fp_f64_muladd rm (negate_f64 a) b (negate_f64 c)
              end
            in
            Some (fl, r)
        end
    | I_FArith Fp32 op rm_raw _ frs1 frs2 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := unbox_f32 (read_freg h frs1) in
            let b := unbox_f32 (read_freg h frs2) in
            let '(fl, r) :=
              match op with
              | FpADD => fp_f32_add rm a b
              | FpSUB => fp_f32_sub rm a b
              | FpMUL => fp_f32_mul rm a b
              | FpDIV => fp_f32_div rm a b
              end
            in
            Some (fl, box_f32 r)
        end
    | I_FArith Fp64 op rm_raw _ frs1 frs2 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := read_freg h frs1 in
            let b := read_freg h frs2 in
            let '(fl, r) :=
              match op with
              | FpADD => fp_f64_add rm a b
              | FpSUB => fp_f64_sub rm a b
              | FpMUL => fp_f64_mul rm a b
              | FpDIV => fp_f64_div rm a b
              end
            in
            Some (fl, r)
        end
    | I_FSqrt Fp32 rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let '(fl, r) := fp_f32_sqrt rm (unbox_f32 (read_freg h frs1)) in
            Some (fl, box_f32 r)
        end
    | I_FSqrt Fp64 rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm => Some (fp_f64_sqrt rm (read_freg h frs1))
        end
    | I_FSgnj Fp32 op _ frs1 frs2 =>
        Some (fflag_NONE, box_f32 (eval_fsgnj32 op (unbox_f32 (read_freg h frs1)) (unbox_f32 (read_freg h frs2))))
    | I_FSgnj Fp64 op _ frs1 frs2 =>
        Some (fflag_NONE, eval_fsgnj64 op (read_freg h frs1) (read_freg h frs2))
    | I_FMinMax Fp32 op _ frs1 frs2 =>
        let a := unbox_f32 (read_freg h frs1) in
        let b := unbox_f32 (read_freg h frs2) in
        let '(fl, r) := match op with FpMIN => eval_fmin32 a b | FpMAX => eval_fmax32 a b end in
        Some (fl, box_f32 r)
    | I_FMinMax Fp64 op _ frs1 frs2 =>
        let a := read_freg h frs1 in
        let b := read_freg h frs2 in
        Some (match op with FpMIN => eval_fmin64 a b | FpMAX => eval_fmax64 a b end)
    | I_FCvtFF Fp32 rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let '(fl, r) := fp_f64_to_f32 rm (read_freg h frs1) in
            Some (fl, box_f32 r)
        end
    | I_FCvtFF Fp64 rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm => Some (fp_f32_to_f64 rm (unbox_f32 (read_freg h frs1)))
        end
    | _ => None
    end.

  Definition eval_fp_to_int_instr (h : HartState) (ins : Instr) : option (fp_flags * word64) :=
    match ins with
    | I_FCmp Fp32 op _ frs1 frs2 =>
        let a := unbox_f32 (read_freg h frs1) in
        let b := unbox_f32 (read_freg h frs2) in
        let '(fl, bres) :=
          match op with FpEQ => fp_f32_eq a b | FpLT => fp_f32_lt a b | FpLE => fp_f32_le a b end
        in
        Some (fl, bool_to_bv 64 bres)
    | I_FCmp Fp64 op _ frs1 frs2 =>
        let a := read_freg h frs1 in
        let b := read_freg h frs2 in
        let '(fl, bres) :=
          match op with FpEQ => fp_f64_eq a b | FpLT => fp_f64_lt a b | FpLE => fp_f64_le a b end
        in
        Some (fl, bool_to_bv 64 bres)
    | I_FClass Fp32 _ frs1 => Some (fflag_NONE, eval_fclass32 (unbox_f32 (read_freg h frs1)))
    | I_FClass Fp64 _ frs1 => Some (fflag_NONE, eval_fclass64 (read_freg h frs1))
    | I_FMvFToX Fp32 _ frs1 =>
        (* FMV.X.W reads low 32 bits directly (without NaN-box checking) and sign-extends *)
        Some (fflag_NONE, sext64 (bv_extract 0 32 (read_freg h frs1)))
    | I_FMvFToX Fp64 _ frs1 =>
        Some (fflag_NONE, read_freg h frs1)
    | I_FCvtFToI Fp32 ifmt rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := unbox_f32 (read_freg h frs1) in
            match ifmt with
            | FmtI32 => let '(fl, r) := fp_f32_to_i32 rm a in Some (fl, sext64 r)
            | FmtU32 => let '(fl, r) := fp_f32_to_u32 rm a in Some (fl, sext64 r)
            | FmtI64 => Some (fp_f32_to_i64 rm a)
            | FmtU64 => Some (fp_f32_to_u64 rm a)
            end
        end
    | I_FCvtFToI Fp64 ifmt rm_raw _ frs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let a := read_freg h frs1 in
            match ifmt with
            | FmtI32 => let '(fl, r) := fp_f64_to_i32 rm a in Some (fl, sext64 r)
            | FmtU32 => let '(fl, r) := fp_f64_to_u32 rm a in Some (fl, sext64 r)
            | FmtI64 => Some (fp_f64_to_i64 rm a)
            | FmtU64 => Some (fp_f64_to_u64 rm a)
            end
        end
    | _ => None
    end.

  Definition eval_fp_from_int_instr (h : HartState) (ins : Instr) : option (fp_flags * word64) :=
    match ins with
    | I_FMvXToF Fp32 _ rs1 =>
        Some (fflag_NONE, box_f32 (bv_extract 0 32 (read_xreg h rs1)))
    | I_FMvXToF Fp64 _ rs1 =>
        Some (fflag_NONE, read_xreg h rs1)
    | I_FCvtIToF Fp32 ifmt rm_raw _ rs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let v := read_xreg h rs1 in
            let '(fl, r) :=
              match ifmt with
              | FmtI32 => fp_i32_to_f32 rm (bv_extract 0 32 v)
              | FmtU32 => fp_u32_to_f32 rm (bv_extract 0 32 v)
              | FmtI64 => fp_i64_to_f32 rm v
              | FmtU64 => fp_u64_to_f32 rm v
              end
            in
            Some (fl, box_f32 r)
        end
    | I_FCvtIToF Fp64 ifmt rm_raw _ rs1 =>
        match resolve_rm rm_raw (csr_fcsr (hart_csr h)) with
        | None => None
        | Some rm =>
            let v := read_xreg h rs1 in
            let '(fl, r) :=
              match ifmt with
              | FmtI32 => fp_i32_to_f64 rm (bv_extract 0 32 v)
              | FmtU32 => fp_u32_to_f64 rm (bv_extract 0 32 v)
              | FmtI64 => fp_i64_to_f64 rm v
              | FmtU64 => fp_u64_to_f64 rm v
              end
            in
            Some (fl, r)
        end
    | _ => None
    end.

  Definition fp_dst_freg (ins : Instr) : option freg_id :=
    match ins with
    | I_FFma _ _ _ rd _ _ _ | I_FArith _ _ _ rd _ _ | I_FSqrt _ _ rd _
    | I_FSgnj _ _ rd _ _ | I_FMinMax _ _ rd _ _ | I_FCvtFF _ _ rd _
    | I_FCvtIToF _ _ _ rd _ | I_FMvXToF _ rd _ => Some rd
    | _ => None
    end.

  Definition fp_dst_xreg (ins : Instr) : option reg_id :=
    match ins with
    | I_FCmp _ _ rd _ _ | I_FClass _ rd _ | I_FCvtFToI _ _ _ rd _ | I_FMvFToX _ rd _ => Some rd
    | _ => None
    end.

  Definition is_fp_instr (ins : Instr) : bool :=
    match ins with
    | I_FLoad _ _ _ _ | I_FStore _ _ _ _ | I_FFma _ _ _ _ _ _ _
    | I_FArith _ _ _ _ _ _ | I_FSqrt _ _ _ _ | I_FSgnj _ _ _ _ _
    | I_FMinMax _ _ _ _ _ | I_FCmp _ _ _ _ _ | I_FClass _ _ _
    | I_FCvtFF _ _ _ _ | I_FCvtFToI _ _ _ _ _ | I_FCvtIToF _ _ _ _ _
    | I_FMvFToX _ _ _ | I_FMvXToF _ _ _ => true
    | _ => false
    end.

(** ** Top-Level Family-Grouped Small-Step Relation [hart_step] *)

  Inductive HartEvent : Type :=
  | HInternal
  | HBus (txns : list BusTxn).

  Inductive hart_step (cfg : PlatformConfig) (irqs : IrqLines) (mtime : word64)
    : HartState -> HartEvent -> HartState -> Prop :=

  (** --- Background Micro-Architectural Steps (Ztso / TLB / I-Cache) --- *)

  | Step_SbufDrain h e rest rdummy :
      hart_sbuf h = e :: rest ->
      hart_step cfg irqs mtime h
        (HBus [(BusStore (sb_addr e) W1 (zext64 (sb_byte e)), BusOk rdummy)])
        (set_sbuf h rest)

  | Step_TlbEvict h tlb' :
      tlb' ⊆ hart_tlb h ->
      hart_step cfg irqs mtime h HInternal (set_tlb h tlb')

  | Step_ICacheEvict h ic' :
      ic' ⊆ hart_icache h ->
      hart_step cfg irqs mtime h HInternal (set_icache h ic')

  (** --- Asynchronous Interrupts & WFI Wake --- *)

  | Step_Interrupt h irq :
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = Some irq ->
      hart_step cfg irqs mtime h HInternal
        (apply_trap h true (interrupt_code irq) (Z_to_bv 64 0))

  | Step_WfiWake h :
      hart_wait h = true ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      pending_interrupts (hart_csr h) irqs mtime <> Z_to_bv 64 0 ->
      hart_step cfg irqs mtime h HInternal (set_wait h false)

  (** --- Instruction Fetch & Decode Faults --- *)

  | Step_FetchFault h txns exc fva :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchFault exc fva) ->
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h false (exception_code exc) fva)

  | Step_IllegalInstr h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw None tlb1 ic1) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  (** --- Integer, Upper Immediate, Branch, Jump --- *)

  | Step_UpperImm h txns len raw tlb1 ic1 rd imm (is_auipc : bool) :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns
        (FetchOk len raw (Some (if is_auipc then I_AUIPC rd imm else I_LUI rd imm)) tlb1 ic1) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      let v := if is_auipc then bv_add (hart_pc h) imm else imm in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to (write_xreg h1 rd v) (bv_add_Z (hart_pc h) len))

  | Step_Jump h txns len raw tlb1 ic1 ins rd target :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((exists imm, ins = I_JAL rd imm /\ target = bv_add (hart_pc h) imm) \/
       (exists rs1 imm, ins = I_JALR rd rs1 imm /\
          target = bv_and (bv_add (read_xreg h rs1) imm) (bv_not (Z_to_bv 64 1)))) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      let link := bv_add_Z (hart_pc h) len in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to (write_xreg h1 rd link) target)

  | Step_Branch h txns len raw tlb1 ic1 op rs1 rs2 imm :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some (I_Branch op rs1 rs2 imm)) tlb1 ic1) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      let taken := eval_branch op (read_xreg h rs1) (read_xreg h rs2) in
      let next_pc := if taken then bv_add (hart_pc h) imm else bv_add_Z (hart_pc h) len in
      hart_step cfg irqs mtime h (HBus txns) (retire_to h1 next_pc)

  | Step_IntALU h txns len raw tlb1 ic1 ins rd res :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((exists op rs1 imm, ins = I_OpImm op rd rs1 imm /\ res = eval_alu64 op (read_xreg h rs1) imm) \/
       (exists op rs1 rs2, ins = I_Op op rd rs1 rs2 /\ res = eval_alu64 op (read_xreg h rs1) (read_xreg h rs2)) \/
       (exists op rs1 imm, ins = I_OpImm32 op rd rs1 imm /\ res = eval_alu32 op (read_xreg h rs1) imm) \/
       (exists op rs1 rs2, ins = I_Op32 op rd rs1 rs2 /\ res = eval_alu32 op (read_xreg h rs1) (read_xreg h rs2)) \/
       (exists op rs1 rs2, ins = I_MulDiv op rd rs1 rs2 /\ res = eval_muldiv64 op (read_xreg h rs1) (read_xreg h rs2)) \/
       (exists op rs1 rs2, ins = I_MulDiv32 op rd rs1 rs2 /\ res = eval_muldiv32 op (read_xreg h rs1) (read_xreg h rs2)) \/
       (exists op rs1 rs2, ins = I_Bitmanip op rd rs1 rs2 /\ res = eval_bitmanip_bin op (read_xreg h rs1) (read_xreg h rs2)) \/
       (exists op rs1 imm, ins = I_BitmanipImm op rd rs1 imm /\ res = eval_bitmanip_bin op (read_xreg h rs1) imm) \/
       (exists op rs1, ins = I_BitmanipUn op rd rs1 /\ res = eval_bitmanip_un op (read_xreg h rs1))) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to (write_xreg h1 rd res) (bv_add_Z (hart_pc h) len))

  (** --- Scalar Loads & Stores (Zicclsm Misaligned Splitting) --- *)

  | Step_Load h txns1 txns2 len raw tlb1 ic1 w signed rd rs1 imm bs tlb2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_Load w signed rd rs1 imm)) tlb1 ic1) ->
      let va := bv_add (read_xreg h rs1) imm in
      load_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) txns2 (LoadOk bs tlb2) ->
      let val := if signed then le_bytes_to_sext64 w bs else le_bytes_to_word64 bs in
      let h1 := set_icache (set_tlb h tlb2) ic1 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (retire_to (write_xreg h1 rd val) (bv_add_Z (hart_pc h) len))

  | Step_LoadFault h txns1 txns2 len raw tlb1 ic1 w signed rd rs1 imm exc fva :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_Load w signed rd rs1 imm)) tlb1 ic1) ->
      let va := bv_add (read_xreg h rs1) imm in
      load_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) txns2 (LoadFault exc fva) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (apply_trap h1 false (exception_code exc) fva)

  | Step_Store h txns1 txns2 len raw tlb1 ic1 w rs1 rs2 imm sbuf2 tlb2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) tlb1 ic1) ->
      let va := bv_add (read_xreg h rs1) imm in
      let bs := word_to_le_bytes w (read_xreg h rs2) in
      store_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) bs txns2 (StoreOk sbuf2 tlb2) ->
      let h1 := set_sbuf (set_icache (set_tlb h tlb2) ic1) sbuf2 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (retire_to h1 (bv_add_Z (hart_pc h) len))

  | Step_StoreFault h txns1 txns2 len raw tlb1 ic1 w rs1 rs2 imm exc fva sbuf2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_Store w rs1 rs2 imm)) tlb1 ic1) ->
      let va := bv_add (read_xreg h rs1) imm in
      let bs := word_to_le_bytes w (read_xreg h rs2) in
      store_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) bs txns2 (StoreFault exc fva sbuf2) ->
      let h1 := set_sbuf (set_icache (set_tlb h tlb1) ic1) sbuf2 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (apply_trap h1 false (exception_code exc) fva)

  (** --- A Extension: LR / SC / AMO (Drains Ztso Store Buffer) --- *)

  | Step_LR h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 pa tlb2 attrs rdata :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_LR aw aq rl rd rs1)) tlb1 ic1) ->
      hart_sbuf h = [] ->
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv (hart_csr h) (hart_priv h) AccLoad in
      is_aligned va w = true ->
      translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccLoad va txns2 (TransOk pa tlb2) ->
      pmp_check (csr_pmp (hart_csr h)) eff pa w AccLoad = true ->
      pma_check_access cfg pa w AccLoad true false = Some attrs ->
      let val := match aw with AW4 => sext64 (bv_extract 0 32 rdata) | AW8 => rdata end in
      let h1 := set_reservation (set_icache (set_tlb h tlb2) ic1) (Some pa) in
      hart_step cfg irqs mtime h
        (HBus (txns1 ++ txns2 ++ [(BusLoad pa w RData, BusOk rdata)]))
        (retire_to (write_xreg h1 rd val) (bv_add_Z (hart_pc h) len))

  | Step_SC_Success h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 rs2 pa tlb2 attrs rdummy :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_SC aw aq rl rd rs1 rs2)) tlb1 ic1) ->
      hart_sbuf h = [] ->
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
      is_aligned va w = true ->
      translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccStore va txns2 (TransOk pa tlb2) ->
      pmp_check (csr_pmp (hart_csr h)) eff pa w AccStore = true ->
      pma_check_access cfg pa w AccStore true false = Some attrs ->
      reservation_matches cfg (hart_reservation h) pa = true ->
      let h1 := set_reservation (set_icache (set_tlb h tlb2) ic1) None in
      hart_step cfg irqs mtime h
        (HBus (txns1 ++ txns2 ++ [(BusStore pa w (read_xreg h rs2), BusOk rdummy)]))
        (retire_to (write_xreg h1 rd (Z_to_bv 64 0)) (bv_add_Z (hart_pc h) len))

  | Step_SC_Fail h txns1 txns2 len raw tlb1 ic1 aw aq rl rd rs1 rs2 pa tlb2 attrs :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_SC aw aq rl rd rs1 rs2)) tlb1 ic1) ->
      hart_sbuf h = [] ->
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv (hart_csr h) (hart_priv h) AccStore in
      is_aligned va w = true ->
      translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccStore va txns2 (TransOk pa tlb2) ->
      pmp_check (csr_pmp (hart_csr h)) eff pa w AccStore = true ->
      pma_check_access cfg pa w AccStore true false = Some attrs ->
      (* SC may fail when reservation does not match, or spuriously per spec *)
      let h1 := set_reservation (set_icache (set_tlb h tlb2) ic1) None in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (retire_to (write_xreg h1 rd (Z_to_bv 64 1)) (bv_add_Z (hart_pc h) len))

  | Step_AMO h txns1 txns2 len raw tlb1 ic1 aw op aq rl rd rs1 rs2 pa tlb2 attrs old_v :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_AMO aw op aq rl rd rs1 rs2)) tlb1 ic1) ->
      hart_sbuf h = [] ->
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv (hart_csr h) (hart_priv h) AccAMO in
      is_aligned va w = true ->
      translate_addr cfg (hart_csr h) tlb1 (hart_priv h) AccAMO va txns2 (TransOk pa tlb2) ->
      pmp_check (csr_pmp (hart_csr h)) eff pa w AccAMO = true ->
      pma_check_access cfg pa w AccAMO false false = Some attrs ->
      let ret_v := match aw with AW4 => sext64 (bv_extract 0 32 old_v) | AW8 => old_v end in
      let h1 := set_icache (set_tlb h tlb2) ic1 in
      hart_step cfg irqs mtime h
        (HBus (txns1 ++ txns2 ++ [(BusAMO pa w op (read_xreg h rs2), BusOk old_v)]))
        (retire_to (write_xreg h1 rd ret_v) (bv_add_Z (hart_pc h) len))

  | Step_AtomicMisaligned h txns1 len raw tlb1 ic1 ins aw rs1 exc :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((exists aq rl rd, ins = I_LR aw aq rl rd rs1 /\ exc = ExcLoadAccessFault) \/
       (exists aq rl rd rs2, ins = I_SC aw aq rl rd rs1 rs2 /\ exc = ExcStoreAccessFault) \/
       (exists op aq rl rd rs2, ins = I_AMO aw op aq rl rd rs1 rs2 /\ exc = ExcStoreAccessFault)) ->
      is_aligned (read_xreg h rs1) (atomic_width_to_access aw) = false ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns1)
        (apply_trap h1 false (exception_code exc) (read_xreg h rs1))

  | Step_AtomicTransOrProtFault h txns1 txns2 len raw tlb1 ic1 ins aw rs1 acc is_lrsc exc :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some ins) tlb1 ic1) ->
      hart_sbuf h = [] ->
      ((exists aq rl rd, ins = I_LR aw aq rl rd rs1 /\ acc = AccLoad /\ is_lrsc = true) \/
       (exists aq rl rd rs2, ins = I_SC aw aq rl rd rs1 rs2 /\ acc = AccStore /\ is_lrsc = true) \/
       (exists op aq rl rd rs2, ins = I_AMO aw op aq rl rd rs1 rs2 /\ acc = AccAMO /\ is_lrsc = false)) ->
      let w := atomic_width_to_access aw in
      let va := read_xreg h rs1 in
      let eff := effective_priv (hart_csr h) (hart_priv h) acc in
      is_aligned va w = true ->
      (translate_addr cfg (hart_csr h) tlb1 (hart_priv h) acc va txns2 (TransFault exc) \/
       (exists pa tlb2,
          translate_addr cfg (hart_csr h) tlb1 (hart_priv h) acc va txns2 (TransOk pa tlb2) /\
          (pmp_check (csr_pmp (hart_csr h)) eff pa w acc = false \/
           pma_check_access cfg pa w acc is_lrsc false = None) /\
          exc = access_fault_exc acc)) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (apply_trap h1 false (exception_code exc) va)

  (** --- Floating-Point Family (F & D) --- *)

  | Step_FP_Disabled h txns len raw tlb1 ic1 ins :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      is_fp_instr ins = true ->
      fp_enabled (hart_csr h) = false ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  | Step_FP_Load h txns1 txns2 len raw tlb1 ic1 fw frd rs1 imm bs tlb2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_FLoad fw frd rs1 imm)) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      let w := match fw with Fp32 => W4 | Fp64 => W8 end in
      let va := bv_add (read_xreg h rs1) imm in
      load_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) txns2 (LoadOk bs tlb2) ->
      let raw_v := le_bytes_to_word64 bs in
      let val := match fw with Fp32 => box_f32 (bv_extract 0 32 raw_v) | Fp64 => raw_v end in
      let h1 := set_icache (set_tlb h tlb2) ic1 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (retire_to (write_freg h1 frd val) (bv_add_Z (hart_pc h) len))

  | Step_FP_LoadFault h txns1 txns2 len raw tlb1 ic1 fw frd rs1 imm exc fva :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_FLoad fw frd rs1 imm)) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      let w := match fw with Fp32 => W4 | Fp64 => W8 end in
      let va := bv_add (read_xreg h rs1) imm in
      load_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) txns2 (LoadFault exc fva) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (apply_trap h1 false (exception_code exc) fva)

  | Step_FP_Store h txns1 txns2 len raw tlb1 ic1 fw rs1 frs2 imm sbuf2 tlb2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_FStore fw rs1 frs2 imm)) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      let w := match fw with Fp32 => W4 | Fp64 => W8 end in
      let va := bv_add (read_xreg h rs1) imm in
      let bs := word_to_le_bytes w (read_freg h frs2) in
      store_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) bs txns2 (StoreOk sbuf2 tlb2) ->
      let h1 := set_sbuf (set_icache (set_tlb h tlb2) ic1) sbuf2 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (retire_to h1 (bv_add_Z (hart_pc h) len))

  | Step_FP_StoreFault h txns1 txns2 len raw tlb1 ic1 fw rs1 frs2 imm exc fva sbuf2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns1 (FetchOk len raw (Some (I_FStore fw rs1 frs2 imm)) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      let w := match fw with Fp32 => W4 | Fp64 => W8 end in
      let va := bv_add (read_xreg h rs1) imm in
      let bs := word_to_le_bytes w (read_freg h frs2) in
      store_chunks cfg (hart_csr h) (hart_priv h) (hart_sbuf h) tlb1
        (split_access_chunks va w) bs txns2 (StoreFault exc fva sbuf2) ->
      let h1 := set_sbuf (set_icache (set_tlb h tlb1) ic1) sbuf2 in
      hart_step cfg irqs mtime h (HBus (txns1 ++ txns2))
        (apply_trap h1 false (exception_code exc) fva)

  | Step_FP_WriteFreg h txns len raw tlb1 ic1 ins frd fl res :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      fp_dst_freg ins = Some frd ->
      (eval_fp_arith_instr h ins = Some (fl, res) \/
       eval_fp_from_int_instr h ins = Some (fl, res)) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      let h2 := set_csr (write_freg h1 frd res) (accrue_fflags (hart_csr (write_freg h1 frd res)) fl) in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to h2 (bv_add_Z (hart_pc h) len))

  | Step_FP_WriteXreg h txns len raw tlb1 ic1 ins rd fl res :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      fp_dst_xreg ins = Some rd ->
      eval_fp_to_int_instr h ins = Some (fl, res) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      let h2 := set_csr (write_xreg h1 rd res) (accrue_fflags (hart_csr h1) fl) in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to h2 (bv_add_Z (hart_pc h) len))

  | Step_FP_IllegalRM h txns len raw tlb1 ic1 ins :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      fp_enabled (hart_csr h) = true ->
      (fp_dst_freg ins <> None \/ fp_dst_xreg ins <> None) ->
      eval_fp_arith_instr h ins = None ->
      eval_fp_from_int_instr h ins = None ->
      eval_fp_to_int_instr h ins = None ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  (** --- Zicsr --- *)

  | Step_CSR h txns len raw tlb1 ic1 ins op rd csr src_v do_write old_v cs' :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((exists rs1, ins = I_CSRReg op rd rs1 csr /\
          src_v = read_xreg h rs1 /\
          do_write = match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned rs1 = 0)) end) \/
       (exists uimm, ins = I_CSRImm op rd uimm csr /\
          src_v = zext64 uimm /\
          do_write = match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned uimm = 0)) end)) ->
      let do_read := match op with CsrRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end in
      (if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr = Some old_v
       else old_v = Z_to_bv 64 0) ->
      let new_v :=
        match op with
        | CsrRW => src_v
        | CsrRS => bv_or old_v src_v
        | CsrRC => bv_and old_v (bv_not src_v)
        end
      in
      (if do_write then csr_write (hart_csr h) (hart_priv h) csr new_v = Some cs'
       else cs' = hart_csr h) ->
      let h1 := set_csr (set_icache (set_tlb h tlb1) ic1) cs' in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_csr_to (hart_csr h) csr do_write
           (write_xreg h1 rd old_v) (bv_add_Z (hart_pc h) len))

  | Step_CSRFault h txns len raw tlb1 ic1 ins op rd csr src_v do_write :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((exists rs1, ins = I_CSRReg op rd rs1 csr /\
          src_v = read_xreg h rs1 /\
          do_write = match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned rs1 = 0)) end) \/
       (exists uimm, ins = I_CSRImm op rd uimm csr /\
          src_v = zext64 uimm /\
          do_write = match op with CsrRW => true | _ => negb (bool_decide (bv_unsigned uimm = 0)) end)) ->
      let do_read := match op with CsrRW => negb (bool_decide (bv_unsigned rd = 0)) | _ => true end in
      ((do_read = true /\ csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr = None) \/
       (do_write = true /\
        (exists old_v,
          (if do_read then csr_read cfg (hart_csr h) (hart_priv h) irqs mtime csr = Some old_v
           else old_v = Z_to_bv 64 0) /\
          let new_v :=
            match op with
            | CsrRW => src_v
            | CsrRS => bv_or old_v src_v
            | CsrRC => bv_and old_v (bv_not src_v)
            end
          in
          csr_write (hart_csr h) (hart_priv h) csr new_v = None))) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  (** --- System & Privileged Instructions --- *)

  | Step_ECall h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_ECall) tlb1 ic1) ->
      let exc :=
        match hart_priv h with
        | PrivU => ExcECallU
        | PrivS => ExcECallS
        | PrivM => ExcECallM
        end
      in
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code exc) (Z_to_bv 64 0))

  | Step_EBreak h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_EBreak) tlb1 ic1) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcBreakpoint) (hart_pc h))

  | Step_MRET h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_MRet) tlb1 ic1) ->
      hart_priv h = PrivM ->
      let '(priv', pc', cs') := exec_mret (hart_csr h) in
      hart_step cfg irqs mtime h (HBus txns)
        (mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
           (hart_reservation h) false (hart_sbuf h) tlb1 ic1)

  | Step_SRET h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_SRet) tlb1 ic1) ->
      (hart_priv h = PrivM \/
       (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = false)) ->
      let '(priv', pc', cs') := exec_sret (hart_csr h) in
      hart_step cfg irqs mtime h (HBus txns)
        (mkHartState priv' pc' (hart_xregs h) (hart_fregs h) (bump_counters true cs')
           (hart_reservation h) false (hart_sbuf h) tlb1 ic1)

  | Step_XRetFault h txns len raw tlb1 ic1 ins :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some ins) tlb1 ic1) ->
      ((ins = I_MRet /\ hart_priv h <> PrivM) \/
       (ins = I_SRet /\
        (hart_priv h = PrivU \/
         (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TSR_bit = true)))) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  | Step_WFI h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1) ->
      (hart_priv h = PrivM \/
       (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = false)) ->
      let h1 := retire_to (set_icache (set_tlb h tlb1) ic1) (bv_add_Z (hart_pc h) len) in
      let enter_wait := negb (cfg_wfi_is_nop cfg) &&
                        bool_decide (pending_interrupts (hart_csr h) irqs mtime = Z_to_bv 64 0) in
      hart_step cfg irqs mtime h (HBus txns) (set_wait h1 enter_wait)

  | Step_WFIFault h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_WFI) tlb1 ic1) ->
      (hart_priv h = PrivU \/
       (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TW_bit = true)) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw))

  (** --- Memory, Instruction, and TLB Fences --- *)

  | Step_Fence h txns len raw tlb1 ic1 fm pred succ :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some (I_Fence fm pred succ)) tlb1 ic1) ->
      (* Under Ztso, drain Store Buffer when pred includes W (bit 0) and succ includes R/W/O *)
      let needs_drain :=
        bv_bit pred 0 && (bv_bit succ 0 || bv_bit succ 1 || bv_bit succ 2)
      in
      (needs_drain = false \/ hart_sbuf h = []) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to h1 (bv_add_Z (hart_pc h) len))

  | Step_FenceI h txns len raw tlb1 ic1 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some I_FenceI) tlb1 ic1) ->
      hart_sbuf h = [] ->
      let h1 := set_icache (set_tlb h tlb1) ∅ in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to h1 (bv_add_Z (hart_pc h) len))

  | Step_SFenceVMA h txns len raw tlb1 ic1 rs1 rs2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1) ->
      (hart_priv h = PrivM \/
       (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = false)) ->
      hart_sbuf h = [] ->
      let va_opt := if bool_decide (bv_unsigned rs1 = 0) then None else Some (read_xreg h rs1) in
      let asid_opt := if bool_decide (bv_unsigned rs2 = 0) then None else Some (bv_extract 0 16 (read_xreg h rs2)) in
      let tlb2 := sfence_vma_filter va_opt asid_opt tlb1 in
      let h1 := set_icache (set_tlb h tlb2) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (retire_to h1 (bv_add_Z (hart_pc h) len))

  | Step_SFenceVMAFault h txns len raw tlb1 ic1 rs1 rs2 :
      hart_wait h = false ->
      select_pending_interrupt (hart_csr h) (hart_priv h) irqs mtime = None ->
      fetch_instr cfg h txns (FetchOk len raw (Some (I_SFenceVMA rs1 rs2)) tlb1 ic1) ->
      (hart_priv h = PrivU \/
       (hart_priv h = PrivS /\ bv_bit (csr_mstatus (hart_csr h)) mstatus_TVM_bit = true)) ->
      let h1 := set_icache (set_tlb h tlb1) ic1 in
      hart_step cfg irqs mtime h (HBus txns)
        (apply_trap h1 false (exception_code ExcIllegalInstr) (zext64 raw)).

End FpExec.
