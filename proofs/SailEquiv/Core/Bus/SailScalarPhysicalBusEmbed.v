(** * Embedding the scalar physical handler into the legacy board handler *)
From Stdlib Require Import List ZArith Lia Bool.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.ISA Require Import CSR PMP.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter
  RamWriteAdapter MemComposition SailPhysicalBus SailScalarPhysicalBus SailPhysicalBusEmbed
  PmpEquiv HartStateEquiv ScalarAccessPmpScan Sv39EquivPmpScan ScalarAccessPmpTable
  Sv39EquivPteRead.

Open Scope Z_scope.

Local Lemma scalar_bus_width_size n w :
  bus_width n = Some w -> n = N.of_nat (width_bytes w).
Proof.
  destruct n as [|n]; cbn [bus_width]; intro H; [discriminate H|].
  repeat match type of H with
  | context [match ?p with _ => _ end] => destruct p; cbn in H; try discriminate H
  end; inversion H; reflexivity.
Qed.

Local Lemma scalar_odd_bytes_absent req w :
  sail_physical_width req = Some w ->
  sail_nonstandard_scalar_read_bytes req = None /\
  sail_nonstandard_scalar_write_bytes req = None.
Proof.
  intro Hwidth. unfold sail_physical_width in Hwidth.
  destruct (N.eqb (SI.MemReq.num_tag req) 0) eqn:Htag; [|discriminate].
  destruct (bus_width (SI.MemReq.size req)) as [width|] eqn:Hbus; [|discriminate].
  inversion Hwidth; subst width.
  pose proof (scalar_bus_width_size _ _ Hbus) as Hsize.
  assert (Hodd : sail_nonstandard_scalar_bytes (SI.MemReq.size req) = None).
  { rewrite Hsize. destruct w; reflexivity. }
  split.
  - unfold sail_nonstandard_scalar_read_bytes. rewrite Htag.
    destruct (SI.MemReq.access_kind req) as [[wk access]|[rk access]];
      [reflexivity|].
    destruct rk; try reflexivity.
    destruct access; try reflexivity.
    destruct m; simpl; try reflexivity.
    exact Hodd.
  - unfold sail_nonstandard_scalar_write_bytes. rewrite Htag.
    destruct (SI.MemReq.access_kind req) as [[wk access]|[rk access]];
      [|reflexivity].
    destruct wk; try reflexivity.
    destruct access; try reflexivity.
    destruct m; simpl; try reflexivity.
    exact Hodd.
Qed.

(** Every successful old-handler data effect has a standard bus width, so
    the added 3/5/6/7-byte dispatch is inactive on it. *)
Lemma sail_physical_effect_in_scalar cfg T (oc : SailOutcome T) state answer state' :
  sail_physical_effects cfg T oc state = Some (answer, state') ->
  sail_scalar_physical_effects cfg T oc state = Some (answer, state').
Proof.
  destruct state as [s mem]. destruct oc;
    cbn [sail_physical_effects sail_scalar_physical_effects with_registers_and_bus] in *;
    intro H; try exact H.
  - destruct (sail_physical_width mr) as [w|] eqn:Hwidth; [|discriminate].
    destruct (scalar_odd_bytes_absent mr w Hwidth) as [Hodd _].
    rewrite Hodd. exact H.
  - destruct (sail_physical_width mr) as [w|] eqn:Hwidth; [|discriminate].
    destruct (scalar_odd_bytes_absent mr w Hwidth) as [_ Hodd].
    rewrite Hodd. exact H.
  - destruct (sail_physical_width mr) as [w|] eqn:Hwidth; [|discriminate].
    destruct (scalar_odd_bytes_absent mr w Hwidth) as [_ Hodd].
    rewrite Hodd. exact H.
Qed.

Theorem sail_physical_run_embeds_into_scalar cfg A (m : ST.M A) state answer state' tr :
  sail_run (sail_physical_effects cfg) m state answer state' tr ->
  sail_run (sail_scalar_physical_effects cfg) m state answer state' tr.
Proof.
  apply (sail_run_embed (sail_physical_effects cfg)
    (sail_scalar_physical_effects cfg) (fun x => x)).
  intros U oc st v st' H. now apply sail_physical_effect_in_scalar.
Qed.

(** Compose the existing RAM-read inclusions with the board handler and then
    activate the odd-width extension. *)
Theorem ram_read_run_embeds_into_scalar_board cfg rom A (m : ST.M A) sr answer sr' tr :
  sail_run (registers_and_ram_reads (vb_ram_base cfg) (vb_ram_size cfg))
    m sr answer sr' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (board_ram_embedding rom sr)
    answer (board_ram_embedding rom sr') tr.
Proof.
  intro Hrun.
  apply sail_physical_run_embeds_into_scalar.
  apply plain_ram_run_embeds_into_sail_board.
  apply ram_reads_embeds_into_ram.
  exact Hrun.
Qed.

Corollary sail_scalar_pmp_scan_from_table_on_board cfg rom cs s ram pa bytes priv acc :
  R_pmp cs s ->
  sv39_pmp_addresses_legal (csr_pmp cs) ->
  0 <= bytes < bv_modulus 64 ->
  exists tr, sail_run (sail_scalar_physical_effects cfg)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (s, mkSailPhysicalMemory rom ram)
    (scalar_pmp_result acc
      (pmp_check_loop (csr_pmp cs) priv (bv_unsigned pa) bytes acc all_pmp_indices))
    (s, mkSailPhysicalMemory rom ram) tr.
Proof.
  intros Hpmp Hlegal Hbytes.
  destruct (sail_scalar_pmp_scan_from_r_pmp (vb_ram_base cfg) (vb_ram_size cfg)
    cs s ram pa bytes priv acc Hpmp Hlegal Hbytes) as [tr Hrun].
  exists tr.
  assert (Hphysical : sail_run (sail_scalar_physical_effects cfg)
    (Sail.pmpCheck (ST.Physaddr pa) bytes (pmp_sail_access acc) (pmp_sail_priv priv))
    (board_ram_embedding rom (s, ram))
    (scalar_pmp_result acc
      (pmp_check_loop (csr_pmp cs) priv (bv_unsigned pa) bytes acc all_pmp_indices))
    (board_ram_embedding rom (s, ram)) tr).
  { eapply ram_read_run_embeds_into_scalar_board. exact Hrun. }
  cbn [board_ram_embedding] in Hphysical. exact Hphysical.
Qed.

Local Lemma scalar_pte_read_access_is_ram cfg req pa w kind :
  pte_ram_read_access (vb_ram_base cfg) (vb_ram_size cfg) req = Some (pa, w, kind) ->
  pa = ram_address req /\ sail_physical_width req = Some w /\
  sail_physical_read_kind req = Some (kind, false) /\ sail_physical_ram cfg pa w = true.
Proof.
  unfold pte_ram_read_access.
  destruct (SI.MemReq.access_kind req) as [[wk wa]|[rk ra]] eqn:Haccess; try discriminate.
  destruct rk; try discriminate. destruct ra; try discriminate.
  destruct m; try discriminate.
  destruct (bus_width (SI.MemReq.size req)) as [width|] eqn:Hwidth; try discriminate.
  destruct width; try discriminate.
  destruct (N.eqb (SI.MemReq.num_tag req) 0 &&
    range_contains (vb_ram_base cfg) (vb_ram_size cfg) (ram_address req) W8)%bool
    eqn:Hvalid; [|discriminate].
  intro H. inversion H; subst. apply andb_true_iff in Hvalid as [Htag Hram].
  split; [reflexivity|]. split.
  - unfold sail_physical_width. now rewrite Htag.
  - split; [now unfold sail_physical_read_kind; rewrite Haccess | exact Hram].
Qed.

(** The existing checked page-walk runs use an isolated PTE/RAM handler.
    Its accepted PTE reads, along with its register and ordinary RAM reads,
    have the same transitions in the scalar physical board. *)
Theorem pte_read_run_embeds_into_scalar_board cfg rom A (m : ST.M A) sr answer sr' tr :
  sail_run (registers_and_pte_reads (vb_ram_base cfg) (vb_ram_size cfg)) m sr answer sr' tr ->
  sail_run (sail_scalar_physical_effects cfg) m (board_ram_embedding rom sr)
    answer (board_ram_embedding rom sr') tr.
Proof.
  apply sail_run_embed. intros T oc [s ram] value after H.
  apply sail_physical_effect_in_scalar.
  destruct oc; cbn [registers_and_pte_reads with_pte_ram_reads] in H.
  all: try solve [eapply plain_ram_effect_embeds;
    cbn [registers_and_ram_reads registers_and_ram mem_ram_fallback
      with_plain_ram_reads with_plain_ram_writes with_registers_and_bus reject_effects] in H |- *;
    first [exact H | discriminate H]].
  all: try solve [cbn [registers_and_ram_reads with_plain_ram_reads with_registers_and_bus
    reject_effects] in H; discriminate H].
  destruct (pte_ram_read_access (vb_ram_base cfg) (vb_ram_size cfg) mr)
    as [[[pa w] kind]|] eqn:Hpte.
  - destruct (scalar_pte_read_access_is_ram _ _ _ _ _ Hpte) as (-> & Hwidth & Hkind & Hram).
    inversion H; subst. cbn [board_ram_embedding].
    now apply sail_physical_load_ram with (kind := kind) (ram_only := false).
  - eapply plain_ram_effect_embeds. exact H.
Qed.
