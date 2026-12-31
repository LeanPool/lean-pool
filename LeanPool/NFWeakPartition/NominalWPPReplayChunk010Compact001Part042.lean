/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NominalWPPReplayChunk010Compact001Block013

/-! NF weak partition development: NominalWPPReplayChunk010Compact001Part042. -/


public section


namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gSetconslem2`, deriving `fresh_t_ne_x` through `fresh_y_ne_z`. -/
@[expose]
noncomputable def gSetconslem2Stage1 (x : Var) (A B : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var := ({ x } : Finset Var) ∪ A.fv ∪ B.fv
  let t : Var := freshVar proofSupport 0
  let y : Var := freshVar proofSupport 1
  let z : Var := freshVar proofSupport 2
  have fresh_t : t ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_y : y ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_z : z ∉ proofSupport :=
    by
    change freshVar proofSupport 2 ∉ proofSupport
    exact freshVar_not_mem proofSupport 2
  have fresh_t_ne_x : t ≠ x := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have fresh_t_not_A : t ∉ A.fv := by
    intro h
    exact fresh_t (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_t_not_B : t ∉ B.fv := by
    intro h
    exact fresh_t (Finset.mem_union_right _ (h))
  have fresh_y_ne_x : y ≠ x := by
    intro h
    exact
      fresh_y
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have fresh_y_not_A : y ∉ A.fv := by
    intro h
    exact fresh_y (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_z_ne_x : z ≠ x := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have fresh_t_ne_y : t ≠ y :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  have fresh_y_ne_z : y ≠ z :=
    by
    change freshVar proofSupport 1 ≠ freshVar proofSupport 2
    exact freshVar_injective proofSupport (i := 1) (j := 2) (by decide)
  exact continuation fresh_t_ne_x fresh_t_not_A fresh_t_not_B fresh_y_ne_x fresh_y_not_A
      fresh_z_ne_x fresh_t_ne_y fresh_y_ne_z

/-- Stage 2 of the certificate `gSetconslem2`, deriving `fresh_x_ne_t` through `dv_cache_0005`. -/
@[expose]
noncomputable def gSetconslem2Stage2 (x : Var) (A B : Class) (dv_A_x : x ∉ A.fv) (dv_B_x : x ∉ B.fv)
    (t y z : Var) (fresh_t_ne_x : t ≠ x) (fresh_t_not_A : t ∉ A.fv) (fresh_t_not_B : t ∉ B.fv)
    (fresh_t_ne_y : t ≠ y) (fresh_y_ne_z : y ≠ z) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_x_ne_t : x ≠ t := Ne.symm fresh_t_ne_x
  have fresh_y_ne_t : y ≠ t := Ne.symm fresh_t_ne_y
  have fresh_z_ne_y : z ≠ y := Ne.symm fresh_y_ne_z
  have dv_cache_0001 : x ∉ ((Class.cv t)).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_x_ne_t, not_false_eq_true])
  have dv_cache_0002 :
    x ∉
      ((Wff.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c)))))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          Finset.mem_singleton, fresh_x_ne_t, dv_A_x, dv_B_x, compact_fv_not_mem_empty,
          or_false, not_false_eq_true])
  have dv_cache_0003 : t ∉ ((synCsn (synCsn (synCsn (.cv x))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton, fresh_t_ne_x,
          not_false_eq_true])
  have dv_cache_0004 :
    t ∉
      ((Wff.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c)))))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          Finset.mem_singleton, fresh_t_ne_x, fresh_t_not_A, fresh_t_not_B,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0005 :
    t ∉
      ((synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                  (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  exact continuation fresh_y_ne_t fresh_z_ne_y dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005

/-- Stage 3 of the certificate `gSetconslem2`, deriving `dv_cache_0006` through `dv_cache_0013`. -/
@[expose]
noncomputable def gSetconslem2Stage3 (x : Var) (A : Class) (t y z : Var) (fresh_t_ne_x : t ≠ x)
    (fresh_t_not_A : t ∉ A.fv) (fresh_y_ne_x : y ≠ x) (fresh_y_not_A : y ∉ A.fv)
    (fresh_z_ne_x : z ≠ x) (fresh_t_ne_y : t ≠ y) (fresh_y_ne_t : y ≠ t) (fresh_z_ne_y : z ≠ y)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0006 : t ∉ ((synCpw1 (synCpw1 (synC1c)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c, compact_fv_not_mem_empty,
          not_false_eq_true])
  have dv_cache_0007 : t ∉ ((synCopk (.cv x) A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_t_ne_x, fresh_t_not_A, or_false, not_false_eq_true])
  have dv_cache_0008 : y ∉ ((Class.cv t)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_y_ne_t, not_false_eq_true])
  have dv_cache_0009 :
    y ∉
      ((Wff.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          Finset.mem_singleton, fresh_y_ne_t, fresh_y_ne_x, fresh_y_not_A,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0010 : t ∉ ((synCsn (synCsn (synCsn (.cv y))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton, fresh_t_ne_y,
          not_false_eq_true])
  have dv_cache_0011 :
    t ∉
      ((Wff.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          Finset.mem_singleton, fresh_t_ne_y, fresh_t_ne_x, fresh_t_not_A,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0012 : z ∉ ((synCsn (.cv y))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton, fresh_z_ne_y,
          not_false_eq_true])
  have dv_cache_0013 : z ∉ ((Class.cv x)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_x, not_false_eq_true])
  exact continuation dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013

/-- Stage 4 of the certificate `gSetconslem2`, deriving `dv_cache_0014` through `p0001`. -/
@[expose]
noncomputable def gSetconslem2Stage4 (x : Var) (A B : Class) (t y z : Var)
    (fresh_t_not_A : t ∉ A.fv) (fresh_t_not_B : t ∉ B.fv) (fresh_y_ne_x : y ≠ x)
    (fresh_y_not_A : y ∉ A.fv) (fresh_z_ne_x : z ≠ x) (fresh_z_ne_y : z ≠ y)
    (dv_cache_0001 : x ∉ ((Class.cv t)).fv) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0014 :
    z ∉
      ((synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                        (synCcompl (synCimak
                            (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                            (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                        (synCsymdif (synCins2k (synCins2k (synCssetk)))
                          (synCun (synCins2k (synCins3k (synCssetk)))
                            (synCins3k (synCsik (synCsik (synCssetk))))))
                        (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                    (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
              (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk, Finset.mem_union,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0015 : z ∉ ((synCssetk)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          compact_fv_not_mem_empty, not_false_eq_true])
  have dv_cache_0016 : z ∉ ((Class.cv y)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_y, not_false_eq_true])
  have dv_cache_0017 : z ∉ ((synCphi (.cv x))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cphi,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton, fresh_z_ne_x,
          not_false_eq_true])
  have dv_cache_0018 : y ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_y_not_A, not_false_eq_true])
  have dv_cache_0019 : y ∉ ((synCun (synCphi (.cv x)) (synCsn (synC0c)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cphi,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          Finset.mem_singleton, fresh_y_ne_x, compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have dv_cache_0020 :
    t ∉
      ((synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                  (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                          (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                      (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c))))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins2k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cssetk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cins3k,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csik,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccompl,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimak,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csymdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cun,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccomk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnvk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cimagek,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cpw1,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1c,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cxpk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cnnc,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cidk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0c, Finset.mem_union,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0021 : t ∉ ((synCopk (synCsn A) B)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_copk,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn, Finset.mem_union,
          fresh_t_not_A, fresh_t_not_B, or_false, not_false_eq_true])
  have p0000 := @gElpw121c x (.cv t) dv_cache_0001
  have p0001 :=
    @gAnbi1i (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
      (synWex x (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x))))))
      (.classMem (synCopk (.cv t) (synCopk (synCsn A) B)) (synCin (synCins2k (synCssetk))
          (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                    (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                  (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      p0000
  exact continuation dv_cache_0014 dv_cache_0015 dv_cache_0016 dv_cache_0017 dv_cache_0018
      dv_cache_0019 dv_cache_0020 dv_cache_0021 p0001

/-- Stage 5 of the certificate `gSetconslem2`, deriving `p0002` through `p0006`. -/
@[expose]
noncomputable def gSetconslem2Stage5 (x : Var) (A B : Class) (t : Var) (dv_cache_0002 : _)
    (p0001 : _) {Result : Type} (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0002 :=
    @gN1941v (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
      (.classMem (synCopk (.cv t) (synCopk (synCsn A) B)) (synCin (synCins2k (synCssetk))
          (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                    (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                  (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      x dv_cache_0002
  have p0003 :=
    @gBitr4i
      (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWa (synWex x (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x))))))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWex x (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
          (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
            (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))))))
      p0001 p0002
  have p0004 :=
    @gExbii
      (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWex x (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
          (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
            (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))))))
      t p0003
  have p0005 :=
    (Nominal.biimpRefl (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c)))))))))))
  have p0006 :=
    @gExcom
      (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      x t
  exact continuation p0004 p0005 p0006

/-- Stage 6 of the certificate `gSetconslem2`, deriving `p0007` through `p0019`. -/
@[expose]
noncomputable def gSetconslem2Stage6 (x : Var) (A B : Class)
    (hyp_setconslem1_2 : Nominal.NPrf (.classMem B (synCvv))) (t : Var)
    (dv_cache_0003 : t ∉ ((synCsn (synCsn (synCsn (.cv x))))).fv) (dv_cache_0004 : _) (p0004 : _)
    (p0005 : _) (p0006 : _) {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0007 :=
    @gN3bitr4i
      (synWex t (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
          (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
            (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))))))
      (synWex t (synWex x (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
            (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
              (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                                (synCcnvk (synCimagek (synCun (synCin (synCimagek
        (synCimak (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                        (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                        (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                                (synCssetk))
                              (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                        (synCpw1 (synCpw1 (synC1c))))))))))))
      (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWex x (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
            (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
              (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                                (synCcnvk (synCimagek (synCun (synCin (synCimagek
        (synCimak (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                        (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                        (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                                (synCssetk))
                              (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                        (synCpw1 (synCpw1 (synC1c))))))))))))
      p0004 p0005 p0006
  have p0008 := @gSnex (synCsn (synCsn (.cv x)))
  have p0009 :=
    @gOpkeq1 (.cv t) (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B)
  have p0010 :=
    @gEleq1d (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
      (synCopk (.cv t) (synCopk (synCsn A) B))
      (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
      (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                        (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                    (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                      (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                (synCpw1 (synCpw1 (synC1c))))))))
      p0009
  have p0011 :=
    @gCeqsexv
      (.classMem (synCopk (.cv t) (synCopk (synCsn A) B)) (synCin (synCins2k (synCssetk))
          (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                    (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                  (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                  (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                          (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                      (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      t (synCsn (synCsn (synCsn (.cv x)))) dv_cache_0003 dv_cache_0004 p0008 p0010
  have p0012 :=
    @gElin (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
      (synCins2k (synCssetk))
      (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                              (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                                        (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
              (synCpw1 (synCpw1 (synC1c)))))))
  have p0013 := @gSnex (.cv x)
  have p0014 := @gSnex A
  have p0015 :=
    @gOtkelins2k (synCsn (.cv x)) (synCsn A) B (synCssetk) p0013 p0014
      hyp_setconslem1_2
  have p0016 := @gVex x
  have p0017 := @gElssetk (.cv x) B p0016 hyp_setconslem1_2
  have p0018 :=
    @gBitri
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCins2k (synCssetk)))
      (.classMem (synCopk (synCsn (.cv x)) B) (synCssetk)) (.classMem (.cv x) B) p0015
      p0017
  have p0019 :=
    @gOtkelins3k (synCsn (.cv x)) (synCsn A) B
      (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk)) (synCins3k
                (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                              (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
            (synCpw1 (synCpw1 (synC1c))))))
      p0013 p0014 hyp_setconslem1_2
  exact continuation p0007 p0011 p0012 p0016 p0018 p0019

/-- Stage 7 of the certificate `gSetconslem2`, deriving `p0020` through `p0028`. -/
@[expose]
noncomputable def gSetconslem2Stage7 (x : Var) (A : Class)
    (hyp_setconslem1_1 : Nominal.NPrf (.classMem A (synCvv))) (t y : Var) (dv_cache_0005 : _)
    (dv_cache_0006 : t ∉ ((synCpw1 (synCpw1 (synC1c)))).fv)
    (dv_cache_0007 : t ∉ ((synCopk (.cv x) A)).fv) (dv_cache_0008 : y ∉ ((Class.cv t)).fv)
    (dv_cache_0009 : _) (p0016 : _) {Result : Type} (continuation : _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0020 :=
    @gOpksnelsik (.cv x) A
      (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun
                (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                              (synCdif (synCins3k (synCcompl (synCimak
                                      (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
          (synCpw1 (synCpw1 (synC1c)))))
      p0016 hyp_setconslem1_1
  have p0021 := @gOpkex (.cv x) A
  have p0022 :=
    @gElimak t
      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                              (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                    (synCins2k (synCssetk)))
                                  (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                              (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                (synCun (synCins2k (synCins3k (synCssetk)))
                                  (synCins3k (synCsik (synCsik (synCssetk))))))
                              (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                          (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                    (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
              (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
      (synCpw1 (synCpw1 (synC1c))) (synCopk (.cv x) A) dv_cache_0005 dv_cache_0006
      dv_cache_0007 p0021
  have p0023 := @gElpw121c y (.cv t) dv_cache_0008
  have p0024 :=
    @gAnbi1i (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
      (synWex y (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y))))))
      (.classMem (synCopk (.cv t) (synCopk (.cv x) A)) (synCsymdif (synCins2k (synCssetk))
          (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                          (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                    (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      p0023
  have p0025 :=
    @gN1941v (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
      (.classMem (synCopk (.cv t) (synCopk (.cv x) A)) (synCsymdif (synCins2k (synCssetk))
          (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                          (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                    (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      y dv_cache_0009
  have p0026 :=
    @gBitr4i
      (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      (synWa (synWex y (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y))))))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      (synWex y (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
          (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
      p0024 p0025
  have p0027 :=
    @gExbii
      (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      (synWex y (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
          (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
      t p0026
  have p0028 :=
    (Nominal.biimpRefl (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
  exact continuation p0020 p0021 p0022 p0027 p0028

/-- Stage 8 of the certificate `gSetconslem2`, deriving `p0029` through `p0035`. -/
@[expose]
noncomputable def gSetconslem2Stage8 (x : Var) (A : Class) (t y : Var)
    (dv_cache_0010 : t ∉ ((synCsn (synCsn (synCsn (.cv y))))).fv) (dv_cache_0011 : _) (p0022 : _)
    (p0027 : _) (p0028 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0029 :=
    @gExcom
      (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      y t
  have p0030 :=
    @gN3bitr4i
      (synWex t (synWa (.classMem (.cv t) (synCpw1 (synCpw1 (synC1c))))
          (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
      (synWex t (synWex y (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
            (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
              (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                        (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                    (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))))
      (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      (synWex y (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
            (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
              (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                        (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                    (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))))
      p0027 p0028 p0029
  have p0031 :=
    @gBitri
      (.classMem (synCopk (.cv x) A) (synCimak (synCsymdif (synCins2k (synCssetk))
            (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                          (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                      (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
          (synCpw1 (synCpw1 (synC1c)))))
      (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
          (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                    (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                  (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))
      (synWex y (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
            (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
              (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                        (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                    (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))))
      p0022 p0030
  have p0032 := @gSnex (synCsn (synCsn (.cv y)))
  have p0033 :=
    @gOpkeq1 (.cv t) (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A)
  have p0034 :=
    @gEleq1d (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
      (synCopk (.cv t) (synCopk (.cv x) A))
      (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                              (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                    (synCins2k (synCssetk)))
                                  (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                              (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                (synCun (synCins2k (synCins3k (synCssetk)))
                                  (synCins3k (synCsik (synCsik (synCssetk))))))
                              (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                          (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                    (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
              (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
      p0033
  have p0035 :=
    @gCeqsexv
      (.classMem (synCopk (.cv t) (synCopk (.cv x) A)) (synCsymdif (synCins2k (synCssetk))
          (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                          (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                    (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                  (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      t (synCsn (synCsn (synCsn (.cv y)))) dv_cache_0010 dv_cache_0011 p0032 p0034
  exact continuation p0031 p0035

/-- Stage 9 of the certificate `gSetconslem2`, deriving `p0036` through `p0053`. -/
@[expose]
noncomputable def gSetconslem2Stage9 (x : Var) (A : Class)
    (hyp_setconslem1_1 : Nominal.NPrf (.classMem A (synCvv))) (y z : Var) (p0016 : _)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0036 :=
    @gElsymdif (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
      (synCins2k (synCssetk))
      (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                      (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                                (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                            (synCsymdif (synCins2k (synCins2k (synCssetk)))
                              (synCun (synCins2k (synCins3k (synCssetk)))
                                (synCins3k (synCsik (synCsik (synCssetk))))))
                            (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                        (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                  (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))
  have p0037 := @gSnex (.cv y)
  have p0038 :=
    @gOtkelins2k (synCsn (.cv y)) (.cv x) A (synCssetk) p0037 p0016 hyp_setconslem1_1
  have p0039 := @gVex y
  have p0040 := @gElssetk (.cv y) A p0039 hyp_setconslem1_1
  have p0041 :=
    @gBitri
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCins2k (synCssetk)))
      (.classMem (synCopk (synCsn (.cv y)) A) (synCssetk)) (.classMem (.cv y) A) p0038
      p0040
  have p0042 :=
    @gOtkelins3k (synCsn (.cv y)) (.cv x) A
      (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                      (synCdif (synCins3k (synCcompl (synCimak
                              (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                              (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                          (synCsymdif (synCins2k (synCins2k (synCssetk)))
                            (synCun (synCins2k (synCins3k (synCssetk)))
                              (synCins3k (synCsik (synCsik (synCssetk))))))
                          (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                      (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
          (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))
      p0037 p0016 hyp_setconslem1_1
  have p0043 := @gVex z
  have p0044 := @gElssetk (.cv y) (.cv z) p0039 p0043
  have p0045 :=
    @gOpkelimagek (.cv x) (.cv z)
      (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                      (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                    (synCun (synCins2k (synCins3k (synCssetk)))
                      (synCins3k (synCsik (synCsik (synCssetk))))))
                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))
      p0016 p0043
  have p0046 :=
    @gOpkelcnvk (.cv z) (.cv x)
      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                      (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                      (synCun (synCins2k (synCins3k (synCssetk)))
                        (synCins3k (synCsik (synCsik (synCssetk))))))
                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
          (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))))
      p0043 p0016
  have p0047 := @gDfphi2 (.cv x)
  have p0048 :=
    @gEqeq2i (synCphi (.cv x))
      (synCimak (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                      (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                      (synCun (synCins2k (synCins3k (synCssetk)))
                        (synCins3k (synCsik (synCsik (synCssetk))))))
                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
          (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))) (.cv x))
      (.cv z) p0047
  have p0049 :=
    @gN3bitr4i
      (.classMem (synCopk (.cv x) (.cv z)) (synCimagek (synCun (synCin (synCimagek
                (synCimak (synCdif (synCins3k (synCcompl (synCimak
                          (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                          (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                        (synCun (synCins2k (synCins3k (synCssetk)))
                          (synCins3k (synCsik (synCsik (synCssetk))))))
                      (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                  (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
            (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
      (.classEq (.cv z) (synCimak (synCun (synCin (synCimagek (synCimak (synCdif
                    (synCins3k (synCcompl (synCimak
                          (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                          (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                        (synCun (synCins2k (synCins3k (synCssetk)))
                          (synCins3k (synCsik (synCsik (synCssetk))))))
                      (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                  (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
            (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))) (.cv x)))
      (.classMem (synCopk (.cv z) (.cv x)) (synCcnvk (synCimagek (synCun (synCin
                (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                            (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                            (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                        (synCsymdif (synCins2k (synCins2k (synCssetk)))
                          (synCun (synCins2k (synCins3k (synCssetk)))
                            (synCins3k (synCsik (synCsik (synCssetk))))))
                        (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                    (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
              (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))))))
      (.classEq (.cv z) (synCphi (.cv x))) p0045 p0046 p0048
  have p0050_e00_recanon :
    Nominal.NPrf
      (synWb (.classMem (synCopk (synCsn (.cv y)) (.cv z)) (synCssetk)) (.objMem y z)) :=
    Nominal.RecanonTransportDev.transport
      (by
        unfold synWb synCopk synCpr synCun synCnin synWnan synWa synCcompl synCsn
          synCssetk synWex
        simp (config :=
          { failIfUnchanged := false }) only [NFChoice.Compiler.CoreFVSimp.fv_class_cv]
        apply Nominal.RecanonTransportDev.TRecanonWff.neg
        apply Nominal.RecanonTransportDev.TRecanonWff.imp
        · apply Nominal.RecanonTransportDev.TRecanonWff.imp
          · exact Nominal.RecanonTransportDev.TRecanonWff.same _
          · exact Nominal.RecanonTransportDev.TRecanonWff.classMem_objMem _ _
        · apply Nominal.RecanonTransportDev.TRecanonWff.neg
          apply Nominal.RecanonTransportDev.TRecanonWff.imp
          · exact Nominal.RecanonTransportDev.TRecanonWff.classMem_objMem _ _
          · exact Nominal.RecanonTransportDev.TRecanonWff.same _)
      p0044
  have p0050 :=
    @gAnbi12i (.classMem (synCopk (synCsn (.cv y)) (.cv z)) (synCssetk)) (.objMem y z)
      (.classMem (synCopk (.cv z) (.cv x)) (synCcnvk (synCimagek (synCun (synCin
                (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                            (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                            (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                        (synCsymdif (synCins2k (synCins2k (synCssetk)))
                          (synCun (synCins2k (synCins3k (synCssetk)))
                            (synCins3k (synCsik (synCsik (synCssetk))))))
                        (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                    (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
              (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))))))
      (.classEq (.cv z) (synCphi (.cv x))) p0050_e00_recanon p0049
  have p0051 := @gAncom (.objMem y z) (.classEq (.cv z) (synCphi (.cv x)))
  have p0052 :=
    @gBitri
      (synWa (.classMem (synCopk (synCsn (.cv y)) (.cv z)) (synCssetk))
        (.classMem (synCopk (.cv z) (.cv x)) (synCcnvk (synCimagek (synCun (synCin
                  (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                              (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                              (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                          (synCsymdif (synCins2k (synCins2k (synCssetk)))
                            (synCun (synCins2k (synCins3k (synCssetk)))
                              (synCins3k (synCsik (synCsik (synCssetk))))))
                          (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                      (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))))
      (synWa (.objMem y z) (.classEq (.cv z) (synCphi (.cv x))))
      (synWa (.classEq (.cv z) (synCphi (.cv x))) (.objMem y z)) p0050 p0051
  have p0053 :=
    @gExbii
      (synWa (.classMem (synCopk (synCsn (.cv y)) (.cv z)) (synCssetk))
        (.classMem (synCopk (.cv z) (.cv x)) (synCcnvk (synCimagek (synCun (synCin
                  (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                              (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                              (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                          (synCsymdif (synCins2k (synCins2k (synCssetk)))
                            (synCun (synCins2k (synCins3k (synCssetk)))
                              (synCins3k (synCsik (synCsik (synCssetk))))))
                          (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                      (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))))
      (synWa (.classEq (.cv z) (synCphi (.cv x))) (.objMem y z)) z p0052
  exact continuation p0036 p0037 p0039 p0041 p0042 p0053

/-- Stage 10 of the certificate `gSetconslem2`, deriving `p0054` through `p0068`. -/
@[expose]
noncomputable def gSetconslem2Stage10 (x y z : Var) (dv_cache_0012 : z ∉ ((synCsn (.cv y))).fv)
    (dv_cache_0013 : z ∉ ((Class.cv x)).fv) (dv_cache_0014 : _)
    (dv_cache_0015 : z ∉ ((synCssetk)).fv) (dv_cache_0016 : z ∉ ((Class.cv y)).fv)
    (dv_cache_0017 : z ∉ ((synCphi (.cv x))).fv) (p0016 : _) (p0037 : _) (p0039 : _) (p0053 : _)
    {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0054 :=
    @gOpkelcok z (synCsn (.cv y)) (.cv x)
      (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                      (synCcompl (synCimak
                          (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                          (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                        (synCun (synCins2k (synCins3k (synCssetk)))
                          (synCins3k (synCsik (synCsik (synCssetk))))))
                      (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                  (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
            (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
      (synCssetk) dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0037 p0016
  have p0055 := @gPhiex (.cv x) p0016
  have p0056 := @gClel3 z (.cv y) (synCphi (.cv x)) dv_cache_0016 dv_cache_0017 p0055
  have p0057_e02_recanon :
    Nominal.NPrf
      (synWb (.classMem (.cv y) (synCphi (.cv x)))
        (synWex z (synWa (.classEq (.cv z) (synCphi (.cv x))) (.objMem y z)))) :=
    Nominal.RecanonTransportDev.transport
      (by
        unfold synWb synCphi synWrex synWex synWa synCif synWo synCnnc synCint
          synCplc synC1c
        simp (config :=
          {
            failIfUnchanged :=
              false }) only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv]
        apply Nominal.RecanonTransportDev.TRecanonWff.neg
        apply Nominal.RecanonTransportDev.TRecanonWff.imp
        · apply Nominal.RecanonTransportDev.TRecanonWff.imp
          · exact Nominal.RecanonTransportDev.TRecanonWff.same _
          · apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.all
            apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.imp
            · exact Nominal.RecanonTransportDev.TRecanonWff.same _
            · apply Nominal.RecanonTransportDev.TRecanonWff.neg
              exact Nominal.RecanonTransportDev.TRecanonWff.classMem_objMem _ _
        · apply Nominal.RecanonTransportDev.TRecanonWff.neg
          apply Nominal.RecanonTransportDev.TRecanonWff.imp
          · apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.all
            apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.imp
            · exact Nominal.RecanonTransportDev.TRecanonWff.same _
            · apply Nominal.RecanonTransportDev.TRecanonWff.neg
              exact Nominal.RecanonTransportDev.TRecanonWff.classMem_objMem _ _
          · exact Nominal.RecanonTransportDev.TRecanonWff.same _)
      p0056
  have p0057 :=
    @gN3bitr4i
      (synWex z (synWa (.classMem (synCopk (synCsn (.cv y)) (.cv z)) (synCssetk))
          (.classMem (synCopk (.cv z) (.cv x)) (synCcnvk (synCimagek (synCun (synCin
                    (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                                (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                            (synCsymdif (synCins2k (synCins2k (synCssetk)))
                              (synCun (synCins2k (synCins3k (synCssetk)))
                                (synCins3k (synCsik (synCsik (synCssetk))))))
                            (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                        (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                  (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))))))))
      (synWex z (synWa (.classEq (.cv z) (synCphi (.cv x))) (.objMem y z)))
      (.classMem (synCopk (synCsn (.cv y)) (.cv x)) (synCcomk (synCcnvk (synCimagek
              (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                            (synCimak (synCin (synCins3k (synCssetk))
                                (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c))))))
                        (synCimak (synCsymdif (synCins2k (synCins2k (synCssetk)))
                            (synCun (synCins2k (synCins3k (synCssetk)))
                              (synCins3k (synCsik (synCsik (synCssetk))))))
                          (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                      (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
          (synCssetk)))
      (.classMem (.cv y) (synCphi (.cv x))) p0053 p0054 p0057_e02_recanon
  have p0058 :=
    @gOpkelxpk (synCsn (.cv y)) (.cv x) (synCsn (synCsn (synC0c))) (synCvv) p0037
      p0016
  have p0059 :=
    @gMpbiran2
      (.classMem (synCopk (synCsn (.cv y)) (.cv x))
        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))
      (.classMem (synCsn (.cv y)) (synCsn (synCsn (synC0c))))
      (.classMem (.cv x) (synCvv)) p0016 p0058
  have p0060 := @gSneqb (.cv y) (synC0c) p0039
  have p0061 := @gElsnc (synCsn (.cv y)) (synCsn (synC0c)) p0037
  have p0062 := @gElsnc (.cv y) (synC0c) p0039
  have p0063 :=
    @gN3bitr4i (.classEq (synCsn (.cv y)) (synCsn (synC0c)))
      (.classEq (.cv y) (synC0c))
      (.classMem (synCsn (.cv y)) (synCsn (synCsn (synC0c))))
      (.classMem (.cv y) (synCsn (synC0c))) p0060 p0061 p0062
  have p0064 :=
    @gBitri
      (.classMem (synCopk (synCsn (.cv y)) (.cv x))
        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))
      (.classMem (synCsn (.cv y)) (synCsn (synCsn (synC0c))))
      (.classMem (.cv y) (synCsn (synC0c))) p0059 p0063
  have p0065 :=
    @gOrbi12i
      (.classMem (synCopk (synCsn (.cv y)) (.cv x)) (synCcomk (synCcnvk (synCimagek
              (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                            (synCimak (synCin (synCins3k (synCssetk))
                                (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c))))))
                        (synCimak (synCsymdif (synCins2k (synCins2k (synCssetk)))
                            (synCun (synCins2k (synCins3k (synCssetk)))
                              (synCins3k (synCsik (synCsik (synCssetk))))))
                          (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                      (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
          (synCssetk)))
      (.classMem (.cv y) (synCphi (.cv x)))
      (.classMem (synCopk (synCsn (.cv y)) (.cv x))
        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))
      (.classMem (.cv y) (synCsn (synC0c))) p0057 p0064
  have p0066 :=
    @gElun (synCopk (synCsn (.cv y)) (.cv x))
      (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                      (synCins3k (synCcompl (synCimak
                            (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                            (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                        (synCsymdif (synCins2k (synCins2k (synCssetk)))
                          (synCun (synCins2k (synCins3k (synCssetk)))
                            (synCins3k (synCsik (synCsik (synCssetk))))))
                        (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                    (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
              (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
      (synCxpk (synCsn (synCsn (synC0c))) (synCvv))
  have p0067 := @gElun (.cv y) (synCphi (.cv x)) (synCsn (synC0c))
  have p0068 :=
    @gN3bitr4i
      (synWo (.classMem (synCopk (synCsn (.cv y)) (.cv x)) (synCcomk (synCcnvk (synCimagek
                (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k (synCcompl
                              (synCimak (synCin (synCins3k (synCssetk))
                                  (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c))))))
                          (synCimak (synCsymdif (synCins2k (synCins2k (synCssetk)))
                              (synCun (synCins2k (synCins3k (synCssetk)))
                                (synCins3k (synCsik (synCsik (synCssetk))))))
                            (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                        (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                  (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
            (synCssetk))) (.classMem (synCopk (synCsn (.cv y)) (.cv x))
          (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))
      (synWo (.classMem (.cv y) (synCphi (.cv x))) (.classMem (.cv y) (synCsn (synC0c))))
      (.classMem (synCopk (synCsn (.cv y)) (.cv x)) (synCun (synCcomk (synCcnvk
              (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                            (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                  (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c))))))
                          (synCimak (synCsymdif (synCins2k (synCins2k (synCssetk)))
                              (synCun (synCins2k (synCins3k (synCssetk)))
                                (synCins3k (synCsik (synCsik (synCssetk))))))
                            (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                        (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                  (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))
      (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))) p0065 p0066
      p0067
  exact continuation p0068

/-- Stage 11 of the certificate `gSetconslem2`, deriving `p0069` through `p0075`. -/
@[expose]
noncomputable def gSetconslem2Stage11 (x : Var) (A : Class) (t y : Var) (p0031 : _) (p0035 : _)
    (p0036 : _) (p0041 : _) (p0042 : _) (p0068 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0069 :=
    @gBitri
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                        (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                  (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                                  (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                              (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                (synCun (synCins2k (synCins3k (synCssetk)))
                                  (synCins3k (synCsik (synCsik (synCssetk))))))
                              (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                          (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                    (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
              (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
      (.classMem (synCopk (synCsn (.cv y)) (.cv x)) (synCun (synCcomk (synCcnvk
              (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                            (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                  (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c))))))
                          (synCimak (synCsymdif (synCins2k (synCins2k (synCssetk)))
                              (synCun (synCins2k (synCins3k (synCssetk)))
                                (synCins3k (synCsik (synCsik (synCssetk))))))
                            (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                        (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                  (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))
      (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))) p0042 p0068
  have p0070 :=
    @gBibi12i
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCins2k (synCssetk)))
      (.classMem (.cv y) A)
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                        (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                  (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
                                  (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                              (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                (synCun (synCins2k (synCins3k (synCssetk)))
                                  (synCins3k (synCsik (synCsik (synCssetk))))))
                              (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                          (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                    (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
              (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
      (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))) p0041 p0069
  have p0071 :=
    @gXchbinx
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                  (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      (synWb (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
          (synCins2k (synCssetk)))
        (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
          (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                          (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                    (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      (synWb (.classMem (.cv y) A)
        (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))))
      p0036 p0070
  have p0072 :=
    @gBitri
      (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
          (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv y)))) (synCopk (.cv x) A))
        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                  (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif (synCins3k
                                (synCcompl (synCimak (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))
      (.neg (synWb (.classMem (.cv y) A)
          (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      p0035 p0071
  have p0073 :=
    @gExbii
      (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
          (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv))))))))
      (.neg (synWb (.classMem (.cv y) A)
          (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      y p0072
  have p0074 :=
    @gExnal
      (synWb (.classMem (.cv y) A)
        (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))))
      y
  have p0075 :=
    @gN3bitri
      (.classMem (synCopk (.cv x) A) (synCimak (synCsymdif (synCins2k (synCssetk))
            (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                          (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                      (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
          (synCpw1 (synCpw1 (synC1c)))))
      (synWex y (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv y)))))
            (.classMem (synCopk (.cv t) (synCopk (.cv x) A))
              (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                        (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                    (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))))))
      (synWex y (.neg (synWb (.classMem (.cv y) A)
            (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))))))
      (.neg (.all y (synWb (.classMem (.cv y) A)
            (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c)))))))
      p0031 p0073 p0074
  exact continuation p0075

/-- Stage 12 of the certificate `gSetconslem2`, deriving `p0076` through `p0081`. -/
@[expose]
noncomputable def gSetconslem2Stage12 (x : Var) (A B : Class) (y : Var) (dv_cache_0018 : y ∉ (A).fv)
    (dv_cache_0019 : y ∉ ((synCun (synCphi (.cv x)) (synCsn (synC0c)))).fv) (p0018 : _) (p0019 : _)
    (p0020 : _) (p0021 : _) (p0075 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0076 :=
    @gCon2bii
      (.classMem (synCopk (.cv x) A) (synCimak (synCsymdif (synCins2k (synCssetk))
            (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                          (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                      (synCin (synCins3k (synCssetk))
                                        (synCins2k (synCssetk)))
                                      (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                  (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                    (synCun (synCins2k (synCins3k (synCssetk)))
                                      (synCins3k (synCsik (synCsik (synCssetk))))))
                                  (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                              (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                        (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                  (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
          (synCpw1 (synCpw1 (synC1c)))))
      (.all y (synWb (.classMem (.cv y) A)
          (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      p0075
  have p0077 :=
    @gDfcleq y A (synCun (synCphi (.cv x)) (synCsn (synC0c))) dv_cache_0018
      dv_cache_0019
  have p0078 :=
    @gElcompl (synCopk (.cv x) A)
      (synCimak (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                              (synCins3k (synCcompl (synCimak
                                    (synCin (synCins3k (synCssetk))
                                      (synCins2k (synCssetk)))
                                    (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                  (synCun (synCins2k (synCins3k (synCssetk)))
                                    (synCins3k (synCsik (synCsik (synCssetk))))))
                                (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                            (synCpw1 (synCpw1 (synC1c))))) (synCxpk (synCnnc) (synCvv)))
                      (synCin (synCidk) (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
        (synCpw1 (synCpw1 (synC1c))))
      p0021
  have p0079 :=
    @gN3bitr4ri
      (.all y (synWb (.classMem (.cv y) A)
          (.classMem (.cv y) (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      (.neg (.classMem (synCopk (.cv x) A) (synCimak (synCsymdif (synCins2k (synCssetk))
              (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                            (synCimagek (synCimak (synCdif (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
            (synCpw1 (synCpw1 (synC1c))))))
      (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c))))
      (.classMem (synCopk (.cv x) A) (synCcompl (synCimak
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
            (synCpw1 (synCpw1 (synC1c))))))
      p0076 p0077 p0078
  have p0080 :=
    @gN3bitri
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                  (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                      (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                (synCpw1 (synCpw1 (synC1c))))))))
      (.classMem (synCopk (synCsn (.cv x)) (synCsn A)) (synCsik (synCcompl (synCimak
              (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                        (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                    (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                      (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                        (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
                                        (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                  (synCpw1 (synCpw1 (synC1c)))))
                              (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                              (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                    (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
              (synCpw1 (synCpw1 (synC1c)))))))
      (.classMem (synCopk (.cv x) A) (synCcompl (synCimak
            (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk (synCcnvk
                      (synCimagek (synCun (synCin (synCimagek (synCimak (synCdif
                                  (synCins3k (synCcompl (synCimak
                                        (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak
                                    (synCsymdif (synCins2k (synCins2k (synCssetk)))
                                      (synCun (synCins2k (synCins3k (synCssetk)))
                                        (synCins3k (synCsik (synCsik (synCssetk))))))
                                    (synCpw1 (synCpw1 (synCpw1 (synCpw1 (synC1c)))))))
                                (synCpw1 (synCpw1 (synC1c)))))
                            (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                            (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                  (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
            (synCpw1 (synCpw1 (synC1c))))))
      (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c)))) p0019 p0020 p0079
  have p0081 :=
    @gAnbi12i
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCins2k (synCssetk)))
      (.classMem (.cv x) B)
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                  (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                      (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                (synCpw1 (synCpw1 (synC1c))))))))
      (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c)))) p0018 p0080
  exact continuation p0081

/-- Stage 13 of the certificate `gSetconslem2`, deriving `p0082` through `p0088`. -/
@[expose]
noncomputable def gSetconslem2Stage13 (x : Var) (A B : Class) (t : Var)
    (dv_cache_0006 : t ∉ ((synCpw1 (synCpw1 (synC1c)))).fv) (dv_cache_0020 : _)
    (dv_cache_0021 : t ∉ ((synCopk (synCsn A) B)).fv) (p0007 : _) (p0011 : _) (p0012 : _)
    (p0081 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0082 :=
    @gN3bitri
      (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
          (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
            (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))))))
      (.classMem (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
        (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                  (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                          (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                      (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      (synWa (.classMem
          (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B))
          (synCins2k (synCssetk))) (.classMem
          (synCopk (synCsn (synCsn (synCsn (.cv x)))) (synCopk (synCsn A) B)) (synCins3k
            (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk)) (synCins3k
                      (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin (synCimagek
                                    (synCimak (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                  (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                  (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                        (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                  (synCpw1 (synCpw1 (synC1c)))))))))
      (synWa (.classMem (.cv x) B)
        (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c)))))
      p0011 p0012 p0081
  have p0083 :=
    @gExbii
      (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
          (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
            (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))))))
      (synWa (.classMem (.cv x) B)
        (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c)))))
      x p0082
  have p0084 :=
    @gBitri
      (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWex x (synWex t (synWa (.classEq (.cv t) (synCsn (synCsn (synCsn (.cv x)))))
            (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
              (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                        (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                                (synCcnvk (synCimagek (synCun (synCin (synCimagek
        (synCimak (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                        (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                        (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                                (synCssetk))
                              (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                        (synCpw1 (synCpw1 (synC1c))))))))))))
      (synWex x (synWa (.classMem (.cv x) B)
          (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      p0007 p0083
  have p0085 := @gOpkex (synCsn A) B
  have p0086 :=
    @gElimak t
      (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                        (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                    (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1
        (synCpw1 (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                (synCxpk (synCcompl (synCnnc)) (synCvv)))))) (synCssetk))
                      (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                (synCpw1 (synCpw1 (synC1c))))))))
      (synCpw1 (synCpw1 (synC1c))) (synCopk (synCsn A) B) dv_cache_0020 dv_cache_0006
      dv_cache_0021 p0085
  have p0087 :=
    (Nominal.biimpRefl
      (synWrex x B (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
  have p0088 :=
    @gN3bitr4i
      (synWrex t (synCpw1 (synCpw1 (synC1c)))
        (.classMem (synCopk (.cv t) (synCopk (synCsn A) B))
          (synCin (synCins2k (synCssetk)) (synCins3k (synCsik (synCcompl (synCimak
                    (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                            (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
                                        (synCdif (synCins3k (synCcompl (synCimak
        (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c))))))))))
      (synWex x (synWa (.classMem (.cv x) B)
          (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c))))))
      (.classMem (synCopk (synCsn A) B) (synCimak (synCin (synCins2k (synCssetk))
            (synCins3k (synCsik (synCcompl (synCimak (synCsymdif (synCins2k (synCssetk))
                      (synCins3k (synCun (synCcomk (synCcnvk (synCimagek (synCun (synCin
                                    (synCimagek (synCimak (synCdif (synCins3k (synCcompl
        (synCimak (synCin (synCins3k (synCssetk)) (synCins2k (synCssetk)))
        (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                    (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                    (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                            (synCssetk)) (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                    (synCpw1 (synCpw1 (synC1c)))))))) (synCpw1 (synCpw1 (synC1c)))))
      (synWrex x B (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c))))) p0084
      p0086 p0087
  exact continuation p0088

/-- Checked nominal proof certificate identified upstream as `g_setconslem2`. -/
@[expose]
noncomputable def gSetconslem2 (x : Var) (A : Class) (B : Class) (dv_A_x : x ∉ A.fv)
    (dv_B_x : x ∉ B.fv) (hyp_setconslem1_1 : Nominal.NPrf (.classMem A (synCvv)))
    (hyp_setconslem1_2 : Nominal.NPrf (.classMem B (synCvv))) :
    Nominal.NPrf
      (synWb (.classMem (synCopk (synCsn A) B) (synCimak (synCin (synCins2k (synCssetk))
              (synCins3k (synCsik (synCcompl (synCimak
                      (synCsymdif (synCins2k (synCssetk)) (synCins3k (synCun (synCcomk
                              (synCcnvk (synCimagek (synCun (synCin (synCimagek (synCimak
        (synCdif (synCins3k (synCcompl (synCimak (synCin (synCins3k (synCssetk))
        (synCins2k (synCssetk))) (synCpw1 (synCpw1 (synC1c)))))) (synCimak (synCsymdif
        (synCins2k (synCins2k (synCssetk))) (synCun (synCins2k (synCins3k (synCssetk)))
        (synCins3k (synCsik (synCsik (synCssetk)))))) (synCpw1 (synCpw1
        (synCpw1 (synCpw1 (synC1c))))))) (synCpw1 (synCpw1 (synC1c)))))
                                      (synCxpk (synCnnc) (synCvv))) (synCin (synCidk)
                                      (synCxpk (synCcompl (synCnnc)) (synCvv))))))
                              (synCssetk))
                            (synCxpk (synCsn (synCsn (synC0c))) (synCvv)))))
                      (synCpw1 (synCpw1 (synC1c)))))))) (synCpw1 (synCpw1 (synC1c)))))
        (synWrex x B (.classEq A (synCun (synCphi (.cv x)) (synCsn (synC0c)))))) :=
  by
  let proofSupport : Finset Var := ({ x } : Finset Var) ∪ A.fv ∪ B.fv
  let t : Var := freshVar proofSupport 0
  let y : Var := freshVar proofSupport 1
  let z : Var := freshVar proofSupport 2
  refine gSetconslem2Stage1 x A B fun fresh_t_ne_x fresh_t_not_A fresh_t_not_B fresh_y_ne_x
      fresh_y_not_A fresh_z_ne_x fresh_t_ne_y fresh_y_ne_z ↦ ?_
  refine gSetconslem2Stage2 x A B dv_A_x dv_B_x t y z fresh_t_ne_x fresh_t_not_A fresh_t_not_B
      fresh_t_ne_y fresh_y_ne_z fun fresh_y_ne_t fresh_z_ne_y dv_cache_0001 dv_cache_0002
      dv_cache_0003 dv_cache_0004 dv_cache_0005 ↦ ?_
  refine gSetconslem2Stage3 x A t y z fresh_t_ne_x fresh_t_not_A fresh_y_ne_x fresh_y_not_A
      fresh_z_ne_x fresh_t_ne_y fresh_y_ne_t fresh_z_ne_y fun dv_cache_0006 dv_cache_0007
      dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013 ↦ ?_
  refine gSetconslem2Stage4 x A B t y z fresh_t_not_A fresh_t_not_B fresh_y_ne_x fresh_y_not_A
      fresh_z_ne_x fresh_z_ne_y dv_cache_0001 fun dv_cache_0014 dv_cache_0015 dv_cache_0016
      dv_cache_0017 dv_cache_0018 dv_cache_0019 dv_cache_0020 dv_cache_0021 p0001 ↦ ?_
  refine gSetconslem2Stage5 x A B t dv_cache_0002 p0001 fun p0004 p0005 p0006 ↦ ?_
  refine gSetconslem2Stage6 x A B hyp_setconslem1_2 t dv_cache_0003 dv_cache_0004 p0004 p0005 p0006
      fun p0007 p0011 p0012 p0016 p0018 p0019 ↦ ?_
  refine gSetconslem2Stage7 x A hyp_setconslem1_1 t y dv_cache_0005 dv_cache_0006 dv_cache_0007
      dv_cache_0008 dv_cache_0009 p0016 fun p0020 p0021 p0022 p0027 p0028 ↦ ?_
  refine gSetconslem2Stage8 x A t y dv_cache_0010 dv_cache_0011 p0022 p0027 p0028 fun p0031
      p0035 ↦ ?_
  refine gSetconslem2Stage9 x A hyp_setconslem1_1 y z p0016 fun p0036 p0037 p0039 p0041 p0042
      p0053 ↦ ?_
  refine gSetconslem2Stage10 x y z dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015
      dv_cache_0016 dv_cache_0017 p0016 p0037 p0039 p0053 fun p0068 ↦ ?_
  refine gSetconslem2Stage11 x A t y p0031 p0035 p0036 p0041 p0042 p0068 fun p0075 ↦ ?_
  refine gSetconslem2Stage12 x A B y dv_cache_0018 dv_cache_0019 p0018 p0019 p0020 p0021 p0075 fun
      p0081 ↦ ?_
  refine gSetconslem2Stage13 x A B t dv_cache_0006 dv_cache_0020 dv_cache_0021 p0007 p0011 p0012
      p0081 fun p0088 ↦ ?_
  exact p0088


end NFChoice.DirectNominalPrf.WPPReplay
