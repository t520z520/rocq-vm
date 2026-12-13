(** * A concrete reset program for the TOR setup and User PMP CSR trap *)
From Stdlib Require Import ZArith.
From stdpp Require Import bitvector.definitions.
From RocqVM.Base Require Import Types BitOps.
From RocqVM.Bus Require Import RAM.
From RocqVM.ISA Require Import CSR.
From RocqVMProofs.SailEquiv Require Import SailBridge BareFetch ScalarAccessPrivPmpDenied
  ScalarAccessExactBoardResetAuipc ScalarAccessExactBoardPmpTorPreludePhases
  ScalarAccessExactBoardResetPmpTorSetup.

Open Scope Z_scope.

Definition scalar_reset_pmp_user_probe : word32 :=
  scalar_priv_pmp_word (PrivPmpCfg false) (Z_to_bv 5 0) (Z_to_bv 5 0) false ST.CSRRS.

Local Definition load_word (addr : paddr) (word : word32) (ram : RamState) : RamState :=
  mem_write_bytes ram addr (word_to_le_bytes W4 (Z_to_bv 64 (bv_unsigned word))).

Definition scalar_reset_pmp_tor_image : RamState :=
  load_word scalar_reset_pmp_user_entry scalar_reset_pmp_user_probe
    (load_word (Z_to_bv 64 0x80000010) (Z_to_bv 32 0x30200073)
      (load_word (Z_to_bv 64 0x8000000c) (scalar_tor_prelude_word TorPreludeTarget)
        (load_word (Z_to_bv 64 0x80000008) (scalar_tor_prelude_word TorPreludeConfig)
          (load_word (Z_to_bv 64 0x80000004) (scalar_tor_prelude_word TorPreludeAddress)
            (load_word (Z_to_bv 64 0x80000000) (scalar_reset_auipc_word_for true) empty_ram))))).

Lemma scalar_reset_pmp_tor_image_fetches :
  let ram := scalar_reset_pmp_tor_image in
  ram_word32 ram (Z_to_bv 64 0x80000000) = scalar_reset_auipc_word_for true /\
  ram_word32 ram (Z_to_bv 64 0x80000004) = scalar_tor_prelude_word TorPreludeAddress /\
  ram_word32 ram (Z_to_bv 64 0x80000008) = scalar_tor_prelude_word TorPreludeConfig /\
  ram_word32 ram (Z_to_bv 64 0x8000000c) = scalar_tor_prelude_word TorPreludeTarget /\
  ram_word32 ram (Z_to_bv 64 0x80000010) = Z_to_bv 32 0x30200073 /\
  ram_word32 ram scalar_reset_pmp_user_entry = scalar_reset_pmp_user_probe.
Proof.
  cbv zeta.
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _)))));
    apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma scalar_reset_pmp_user_probe_denied :
  scalar_priv_pmp_denied (PrivPmpCfg false) PrivU.
Proof. split; [discriminate|exact I]. Qed.
