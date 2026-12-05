(** * Reuse the checked plain RAM macros with the board physical handler *)
From Stdlib Require Import List ZArith Bool.
From RocqVM.Base Require Import Types.
From RocqVM.Bus Require Import Interface RAM.
From RocqVM.Machine Require Import Virt.
From RocqVMProofs.SailEquiv Require Import SailBridge SailRun RamReadAdapter
  RamWriteAdapter MemComposition SailPhysicalBus SailMacro.

Open Scope Z_scope.

Local Lemma plain_read_kind_is_physical_read req kind :
  plain_read_kind req = Some kind -> sail_physical_read_kind req = Some (kind, false).
Proof.
  unfold plain_read_kind, sail_physical_read_kind.
  intro H. repeat match type of H with
  | context [match ?x with _ => _ end] => destruct x; cbn in H; try discriminate
  end; now inversion H.
Qed.

Local Lemma plain_read_access_is_ram cfg req pa w kind :
  plain_ram_read_access (vb_ram_base cfg) (vb_ram_size cfg) req = Some (pa, w, kind) ->
  pa = ram_address req /\ sail_physical_width req = Some w /\
  sail_physical_read_kind req = Some (kind, false) /\ sail_physical_ram cfg pa w = true.
Proof.
  unfold plain_ram_read_access.
  destruct (plain_read_kind req) as [k |] eqn:Hkind;
    destruct (bus_width (SI.MemReq.size req)) as [width |] eqn:Hwidth; try discriminate.
  destruct (N.eqb (SI.MemReq.num_tag req) 0 &&
    range_contains (vb_ram_base cfg) (vb_ram_size cfg) (ram_address req) width)%bool
    eqn:Hvalid; [|discriminate].
  intros H. inversion H; subst. apply andb_true_iff in Hvalid as [Htag Hram].
  split; [reflexivity |]. split.
  - unfold sail_physical_width. now rewrite Htag.
  - split; [now apply plain_read_kind_is_physical_read | exact Hram].
Qed.

Local Lemma plain_write_access_is_ram cfg req pa w :
  plain_ram_access (vb_ram_base cfg) (vb_ram_size cfg) req = Some (pa, w) ->
  pa = ram_address req /\ sail_physical_width req = Some w /\
  sail_physical_write_kind req = Some None /\ sail_physical_ram cfg pa w = true.
Proof.
  unfold plain_ram_access.
  destruct (bus_width (SI.MemReq.size req)) as [width |] eqn:Hwidth; [|discriminate].
  destruct (is_plain_write req &&
    range_contains (vb_ram_base cfg) (vb_ram_size cfg) (ram_address req) width)%bool
    eqn:Hvalid; [|discriminate].
  intros H. inversion H; subst. apply andb_true_iff in Hvalid as [Hplain Hram].
  unfold is_plain_write in Hplain. unfold sail_physical_write_kind.
  repeat match type of Hplain with
  | context [match ?x with _ => _ end] => destruct x; cbn in Hplain; try discriminate
  end.
  split; [reflexivity |]. split.
  - unfold sail_physical_width. now rewrite Hplain.
  - split; [reflexivity | exact Hram].
Qed.

Definition board_ram_embedding (rom : RomState) (sr : ST.regstate * RamState) :=
  let '(s, ram) := sr in (s, mkSailPhysicalMemory rom ram).

Lemma plain_ram_effect_embeds cfg rom T (oc : SailOutcome T) sr answer sr' :
  registers_and_ram (vb_ram_base cfg) (vb_ram_size cfg) T oc sr = Some (answer, sr') ->
  sail_physical_effects cfg T oc (board_ram_embedding rom sr) =
    Some (answer, board_ram_embedding rom sr').
Proof.
  destruct sr as [s ram]. destruct oc; cbn [registers_and_ram mem_ram_fallback
    with_plain_ram_reads with_plain_ram_writes with_registers_and_bus reject_effects] in *;
    intro H; try discriminate; try solve [inversion H; reflexivity].
  - destruct (plain_ram_read_access (vb_ram_base cfg) (vb_ram_size cfg) mr)
      as [[[pa w] kind] |] eqn:Haccess; [|discriminate].
    destruct (plain_read_access_is_ram _ _ _ _ _ Haccess) as (-> & Hwidth & Hkind & Hram).
    inversion H; subst. cbn [board_ram_embedding].
    eapply sail_physical_load_ram; eassumption.
  - cbn [plain_ram_write] in H.
    destruct (plain_ram_access (vb_ram_base cfg) (vb_ram_size cfg) mr)
      as [[pa w] |] eqn:Haccess; [|discriminate].
    destruct (plain_write_access_is_ram _ _ _ _ Haccess) as (-> & Hwidth & Hkind & Hram).
    inversion H; subst. cbn [board_ram_embedding sail_physical_effects with_registers_and_bus].
    now rewrite Hwidth, Hkind, Hram.
  - destruct (plain_ram_access (vb_ram_base cfg) (vb_ram_size cfg) mr)
      as [[pa w] |] eqn:Haccess; [|discriminate].
    destruct (plain_write_access_is_ram _ _ _ _ Haccess) as (_ & Hwidth & Hkind & _).
    inversion H; subst. cbn [board_ram_embedding sail_physical_effects with_registers_and_bus].
    now rewrite Hwidth, Hkind.
Qed.

Theorem plain_ram_run_embeds_into_sail_board cfg rom A (m : ST.M A) sr answer sr' trace :
  sail_run (registers_and_ram (vb_ram_base cfg) (vb_ram_size cfg)) m sr answer sr' trace ->
  sail_run (sail_physical_effects cfg) m (board_ram_embedding rom sr) answer
    (board_ram_embedding rom sr') trace.
Proof. apply sail_run_embed, plain_ram_effect_embeds. Qed.

Corollary plain_ram_macro_embeds_into_sail_board cfg rom step_no exit_wait tick
    s ram waiting s' ram' trace :
  sail_macro_step (registers_and_ram (vb_ram_base cfg) (vb_ram_size cfg))
    step_no exit_wait tick s ram waiting s' ram' trace ->
  sail_macro_step (sail_physical_effects cfg) step_no exit_wait tick
    s (mkSailPhysicalMemory rom ram) waiting s' (mkSailPhysicalMemory rom ram') trace.
Proof. exact (plain_ram_run_embeds_into_sail_board cfg rom _ _ _ _ _ _). Qed.
