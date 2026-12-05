From RocqVM.Base Require Import Types.
From RocqVM.ISA Require Import FloatOps.
From RocqVMProofs.SailEquiv Require Import RvcEquiv_WordOps RvcEquiv_AluMacro.

(** Partial applications of the full Bare macro theorem to the symbolic
    Sail/RocqVM encoding certificates.  Their remaining function arguments
    are exactly the shared quiescence, fetch, PMA and PMP premises from
    [RvcEquiv_AluMacro]. *)

Definition rvc_c_addiw_bare_macro_aligned `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait (raw : word16) r
    Hq Hf Hnz :=
  @rvc_encoded_alu_bare_quiescent_macro_full H cfg irqs mtime h s
    base size ram step_no exit_wait raw _ _ _ r
    (rvc_c_addiw_encoding raw Hq Hf Hnz).

Definition rvc_c_addiw_bare_macro_halfword `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait (raw : word16) r
    Hq Hf Hnz :=
  @rvc_encoded_alu_bare_quiescent_macro_full_halfword H cfg irqs mtime h s
    base size ram step_no exit_wait raw _ _ _ r
    (rvc_c_addiw_encoding raw Hq Hf Hnz).

Definition rvc_c_reg_word_bare_macro_aligned `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait (raw : word16) r subop
    Hcase Hq Hf Hsub Htop Hfun :=
  @rvc_encoded_alu_bare_quiescent_macro_full H cfg irqs mtime h s
    base size ram step_no exit_wait raw _ _ _ r
    (rvc_c_reg_word_encoding raw subop Hcase Hq Hf Hsub Htop Hfun).

Definition rvc_c_reg_word_bare_macro_halfword `{FloatOps}
    cfg irqs mtime h s base size ram step_no exit_wait (raw : word16) r subop
    Hcase Hq Hf Hsub Htop Hfun :=
  @rvc_encoded_alu_bare_quiescent_macro_full_halfword H cfg irqs mtime h s
    base size ram step_no exit_wait raw _ _ _ r
    (rvc_c_reg_word_encoding raw subop Hcase Hq Hf Hsub Htop Hfun).
