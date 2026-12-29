/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NominalWPPReplayChunk017Compact001Block009

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NominalWPPReplayChunk017Compact001Part043`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodepredstrictdescentndv`, deriving `fresh_t_ne_x` through
`fresh_t_not_A`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage1 (x y z v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ z } : Finset Var) ∪
          ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let t : Var := freshVar proofSupport 0
  have fresh_t : t ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_t :
    t ∉ proofSupport :=
    fresh_t
  have fresh_t_ne_x : t ≠ x := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))))
  have fresh_t_ne_y : t ≠ y := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))))
  have fresh_t_ne_z : t ≠ z := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_t_ne_v : t ≠ v := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_t_ne_u : t ≠ u := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_t_not_A : t ∉ A.fv := by
    intro h
    exact fresh_t (Finset.mem_union_right _ (h))
  exact continuation fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z fresh_t_ne_v fresh_t_ne_u fresh_t_not_A

/-- Stage 2 of the certificate `gHncodepredstrictdescentndv`, deriving `fresh_y_ne_t` through
`dv_cache_0015`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage2 (x y z v u : Var) (A : Class)
    (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_u_y : u ≠ y)
    (dv_u_z : u ≠ z) (dv_v_z : v ≠ z) (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) (t : Var)
    (fresh_t_ne_x : t ≠ x) (fresh_t_ne_y : t ≠ y) (fresh_t_ne_z : t ≠ z) (fresh_t_ne_v : t ≠ v)
    (fresh_t_ne_u : t ≠ u) (fresh_t_not_A : t ∉ A.fv) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_y_ne_t : y ≠ t := Ne.symm fresh_t_ne_y
  have fresh_z_ne_t : z ≠ t := Ne.symm fresh_t_ne_z
  have fresh_u_ne_t : u ≠ t := Ne.symm fresh_t_ne_u
  have dv_cache_0001 : y ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_y, not_false_eq_true])
  have dv_cache_0002 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0003 : t ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_t_not_A, not_false_eq_true])
  have dv_cache_0004 : y ≠ u :=
    by
    exact (show y ≠ u from (by exact Ne.symm dv_u_y))
  have dv_cache_0005 : y ≠ t :=
    by
    exact (show y ≠ t from (by exact fresh_y_ne_t))
  have dv_cache_0006 : u ≠ t :=
    by
    exact (show u ≠ t from (by exact fresh_u_ne_t))
  have dv_cache_0007 : v ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0008 : z ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_z, not_false_eq_true])
  have dv_cache_0009 : u ≠ z :=
    by
    exact (show u ≠ z from (by exact dv_u_z))
  have dv_cache_0010 : v ≠ z :=
    by
    exact (show v ≠ z from (by exact dv_v_z))
  have dv_cache_0011 : t ≠ z :=
    by
    exact (show t ≠ z from (by exact fresh_t_ne_z))
  have dv_cache_0012 : x ≠ z :=
    by
    exact (show x ≠ z from (by exact dv_x_z))
  have dv_cache_0013 :
    z ∉
      ((synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t)))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_singleton, dv_A_z, (Ne.symm dv_u_z), (Ne.symm dv_v_z),
          (Ne.symm dv_y_z), (Ne.symm dv_x_z), fresh_z_ne_t, compact_fv_not_mem_empty,
          or_false, not_false_eq_true])
  have dv_cache_0014 :
    t ∉
      ((synWrex z (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x)))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cin,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cima,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cid,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_csn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, fresh_t_ne_v,
          fresh_t_ne_x, fresh_t_ne_y, fresh_t_ne_z, fresh_t_not_A,
          compact_fv_not_mem_empty, or_false, and_false, not_false_eq_true])
  have dv_cache_0015 :
    t ∉
      ((synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
              (.cv u))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_singleton, fresh_t_not_A, fresh_t_ne_u, fresh_t_ne_v, fresh_t_ne_y,
          fresh_t_ne_x, compact_fv_not_mem_empty, or_false, not_false_eq_true])
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015

/-- Stage 3 of the certificate `gHncodepredstrictdescentndv`, deriving `p0000` through `p0016`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage3 (x y v u : Var) (A : Class) (t : Var)
    (dv_cache_0001 : y ∉ (A).fv) (dv_cache_0002 : u ∉ (A).fv) (dv_cache_0003 : t ∉ (A).fv)
    (dv_cache_0004 : y ≠ u) (dv_cache_0005 : y ≠ t) (dv_cache_0006 : u ≠ t) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0000 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv y) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x))))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
  have p0001 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
      p0000
  have p0002 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv y) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x))))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
  have p0003 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv y) (synChwcn A)))
      p0002
  have p0005 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv y) (synChwcn A)))
      p0002
  have p0006 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv y) (synChwcn A)) p0005
  have p0009 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv y) (synChwcn A)) p0005
  have p0010 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0009
  have p0011 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv y) (synChwcn A)) (.classMem (.cv u) (synChwcn A)) p0006 p0010
  have p0012 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem A (synCvv))
      (synWa (.classMem (.cv y) (synChwcn A)) (.classMem (.cv u) (synChwcn A))) p0003
      p0011
  have p0013 :=
    @gHncodecmpstrictbrndv t u y A dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006
  have p0014 :=
    @gSyl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem A (synCvv))
        (synWa (.classMem (.cv y) (synChwcn A)) (.classMem (.cv u) (synChwcn A))))
      (synWb (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)) (synWrex t (synCfv (synC2nd) (.cv u)) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      p0012 p0013
  have p0015 :=
    @gMpbid
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
      (synWrex t (synCfv (synC2nd) (.cv u)) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))))
      p0001 p0014
  have p0016 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))))
  exact continuation p0000 p0003 p0006 p0009 p0010 p0015 p0016

/-- Stage 4 of the certificate `gHncodepredstrictdescentndv`, deriving `p0021` through `p0038`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage4 (x y v u : Var) (A : Class) (t : Var)
    (p0000 : _) (p0009 : _) (p0010 : _) (p0016 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have p0021 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv u) (synChwcn A)) p0016 p0010
  have p0026 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0009
  have p0027 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv v) (synChwcn A)) p0016 p0026
  have p0028 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0021 p0027
  have p0031 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
      p0000
  have p0032 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0031
  have p0033 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0016 p0032
  have p0034 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0028 p0033
  have p0038 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0031
  exact continuation p0021 p0027 p0034 p0038

/-- Stage 5 of the certificate `gHncodepredstrictdescentndv`, deriving `p0039` through `p0050`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage5 (x y z v u : Var) (A : Class) (t : Var)
    (dv_cache_0002 : u ∉ (A).fv) (dv_cache_0007 : v ∉ (A).fv) (dv_cache_0008 : z ∉ (A).fv)
    (dv_cache_0009 : u ≠ z) (dv_cache_0010 : v ≠ z) (dv_cache_0011 : t ≠ z) (dv_cache_0012 : x ≠ z)
    (p0003 : _) (p0016 : _) (p0034 : _) (p0038 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0039 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0016 p0038
  have p0040 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))))
  have p0041 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t)))
      p0040
  have p0042 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv u))) p0039 p0041
  have p0043 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv v))))
      (synWa (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
        (.classMem (.cv t) (synCfv (synC2nd) (.cv u))))
      p0034 p0042
  have p0044 :=
    @gHnwcutcodetransportintocutsegndv t x z v u A dv_cache_0002 dv_cache_0007
      dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012
  have p0045 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))) (synWa
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
          (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))))
      (synWrex z (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
      p0043 p0044
  have p0046 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x))))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
  have p0050 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem A (synCvv)) p0016 p0003
  exact continuation p0040 p0041 p0045 p0046 p0050

/-- Stage 6 of the certificate `gHncodepredstrictdescentndv`, deriving `p0051` through `p0070`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage6 (x y z v u : Var) (A : Class) (t : Var)
    (p0006 : _) (p0016 : _) (p0021 : _) (p0046 : _) (p0050 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0051 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem A (synCvv)) p0046 p0050
  have p0052 := @gHwnisoerv A
  have p0053 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem A (synCvv)) (synWbr (synChwniso A) (synCer) (synCvv)) p0051 p0052
  have p0059 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (.classMem (.cv y) (synChwcn A)) p0016 p0006
  have p0060 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv y) (synChwcn A)) p0046 p0059
  have p0061 := @gElex (.cv y) (synChwcn A)
  have p0062 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv y) (synChwcn A)) (.classMem (.cv y) (synCvv)) p0060 p0061
  have p0070 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv u) (synChwcn A)) p0046 p0021
  exact continuation p0053 p0062 p0070

/-- Stage 7 of the certificate `gHncodepredstrictdescentndv`, deriving `p0074` through `p0088`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage7 (x y z v u : Var) (A : Class) (t : Var)
    (dv_cache_0002 : u ∉ (A).fv) (p0027 : _) (p0041 : _) (p0046 : _) (p0070 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0074 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv u))) p0046 p0041
  have p0075 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
      p0070 p0074
  have p0076 := @gHnwcutcodeambientndv t u A dv_cache_0002
  have p0077 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv t) (synCfv (synC2nd) (.cv u))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwcn A))
      p0075 p0076
  have p0078 :=
    @gElex
      (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
      (synChwcn A)
  have p0079 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwcn A))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synCvv))
      p0077 p0078
  have p0087 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv v) (synChwcn A)) p0046 p0027
  have p0088 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x))))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
  exact continuation p0079 p0087 p0088

/-- Stage 8 of the certificate `gHncodepredstrictdescentndv`, deriving `p0089` through `p0100`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage8 (x y z v u : Var) (A : Class) (t : Var)
    (dv_cache_0007 : v ∉ (A).fv) (p0040 : _) (p0087 : _) (p0088 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0089 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      p0088
  have p0090 :=
    @gInss1 (synCfv (synC2nd) (.cv v))
      (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid))) (synCsn (.cv x)))
  have p0091 :=
    @gSseli
      (synCin (synCfv (synC2nd) (.cv v))
        (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
          (synCsn (.cv x))))
      (synCfv (synC2nd) (.cv v)) (.cv z) p0090
  have p0092 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (.classMem (.cv z) (synCfv (synC2nd) (.cv v))) p0089 p0091
  have p0093 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv v) (synChwcn A)) (.classMem (.cv z) (synCfv (synC2nd) (.cv v)))
      p0087 p0092
  have p0094 := @gHnwcutcodeambientndv z v A dv_cache_0007
  have p0095 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (.classMem (.cv v) (synChwcn A))
        (.classMem (.cv z) (synCfv (synC2nd) (.cv v))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv z)) (synChwcn A))
      p0093 p0094
  have p0096 :=
    @gElex
      (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))
      (synChwcn A)
  have p0097 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv z)) (synChwcn A))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv z)) (synCvv))
      p0095 p0096
  have p0100 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t)))
      p0040
  exact continuation p0097 p0100

/-- Stage 9 of the certificate `gHncodepredstrictdescentndv`, deriving `p0101` through `p0107`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage9 (x y z v u : Var) (A : Class) (t : Var)
    (dv_cache_0013 : _) (p0046 : _) (p0053 : _) (p0062 : _) (p0079 : _) (p0088 : _) (p0097 : _)
    (p0100 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0101 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t)))
      p0046 p0100
  have p0103 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      p0088
  have p0104 :=
    @gErtrd
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (synWa (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z)))))
      (synCvv) (synChwniso A) (.cv y)
      (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
      (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))
      p0053 p0062 p0079 p0097 p0101 p0103
  have p0105 :=
    @gAnassrs
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      p0104
  have p0106 :=
    @gEx
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv y) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
                (synWbr (.cv u) (synChwniso A) (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))) (synWbr (.cv y)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
          (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
            (synWbr (.cv y) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv t))))) (.classMem (.cv z) (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x))))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      p0105
  have p0107 :=
    @gReximdva
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv t)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z)))
      z
      (synCin (synCfv (synC2nd) (.cv v))
        (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
          (synCsn (.cv x))))
      dv_cache_0013 p0106
  exact continuation p0107

/-- Stage 10 of the certificate `gHncodepredstrictdescentndv`, deriving `p0108` through `p0109`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndvStage10 (x y z v u : Var) (A : Class) (t : Var)
    (dv_cache_0014 : _) (dv_cache_0015 : _) (p0015 : _) (p0045 : _) (p0107 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0108 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv u)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv t)))))
      (synWrex z (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
      (synWrex z (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
      p0045 p0107
  have p0109 :=
    @gRexlimddv
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv t)))
      (synWrex z (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv z))))
      t (synCfv (synC2nd) (.cv u)) dv_cache_0014 dv_cache_0015 p0015 p0108
  exact continuation p0109

/-- Checked nominal proof certificate identified upstream as `g_hncodepredstrictdescentndv`. -/
@[expose]
noncomputable def gHncodepredstrictdescentndv (x : Var) (y : Var) (z : Var) (v : Var)
    (u : Var) (A : Class) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_y : y ∉ A.fv)
    (dv_A_z : z ∉ A.fv) (dv_u_y : u ≠ y) (dv_u_z : u ≠ z) (dv_v_z : v ≠ z)
    (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.imp (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv y) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))) (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
        (synWrex z (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x)))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv z))))) :=
  by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ z } : Finset Var) ∪
          ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let t : Var := freshVar proofSupport 0
  refine gHncodepredstrictdescentndvStage1 x y z v u A fun fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z
      fresh_t_ne_v fresh_t_ne_u fresh_t_not_A ↦ ?_
  refine gHncodepredstrictdescentndvStage2 x y z v u A dv_A_u dv_A_v dv_A_y dv_A_z dv_u_y dv_u_z
      dv_v_z dv_x_z dv_y_z t fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z fresh_t_ne_v fresh_t_ne_u
      fresh_t_not_A fun dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 ↦ ?_
  refine gHncodepredstrictdescentndvStage3 x y v u A t dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 fun p0000 p0003 p0006 p0009 p0010 p0015 p0016 ↦ ?_
  refine gHncodepredstrictdescentndvStage4 x y v u A t p0000 p0009 p0010 p0016 fun p0021 p0027 p0034
      p0038 ↦ ?_
  refine gHncodepredstrictdescentndvStage5 x y z v u A t dv_cache_0002 dv_cache_0007 dv_cache_0008
      dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012 p0003 p0016 p0034 p0038 fun p0040
      p0041 p0045 p0046 p0050 ↦ ?_
  refine gHncodepredstrictdescentndvStage6 x y z v u A t p0006 p0016 p0021 p0046 p0050 fun p0053
      p0062 p0070 ↦ ?_
  refine gHncodepredstrictdescentndvStage7 x y z v u A t dv_cache_0002 p0027 p0041 p0046 p0070 fun
      p0079 p0087 p0088 ↦ ?_
  refine gHncodepredstrictdescentndvStage8 x y z v u A t dv_cache_0007 p0040 p0087 p0088 fun p0097
      p0100 ↦ ?_
  refine gHncodepredstrictdescentndvStage9 x y z v u A t dv_cache_0013 p0046 p0053 p0062 p0079 p0088
      p0097 p0100 fun p0107 ↦ ?_
  refine gHncodepredstrictdescentndvStage10 x y z v u A t dv_cache_0014 dv_cache_0015 p0015 p0045
      p0107 fun p0109 ↦ ?_
  exact p0109


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part044`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodepredrepminimalndv`, deriving `fresh_t_ne_x` through
`fresh_t_ne_a`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage1 (x y z v u : Var) (A X : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ z } : Finset Var) ∪
            ({ v } : Finset Var) ∪
          ({ u } : Finset Var) ∪
        A.fv ∪
      X.fv
  let t : Var := freshVar proofSupport 0
  let a : Var := freshVar proofSupport 1
  have fresh_t : t ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_a : a ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_t :
    t ∉ proofSupport :=
    fresh_t
  have fresh_a :
    a ∉ proofSupport :=
    fresh_a
  have fresh_t_ne_x : t ≠ x := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))))
  have fresh_t_ne_y : t ≠ y := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))))
  have fresh_t_ne_z : t ≠ z := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))))
  have fresh_t_ne_v : t ≠ v := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_t_ne_u : t ≠ u := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_t_not_A : t ∉ A.fv := by
    intro h
    exact fresh_t (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_t_not_X : t ∉ X.fv := by
    intro h
    exact fresh_t (Finset.mem_union_right _ (h))
  have fresh_a_ne_y : a ≠ y := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))))
  have fresh_a_ne_v : a ≠ v := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_a_not_A : a ∉ A.fv := by
    intro h
    exact fresh_a (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_a_not_X : a ∉ X.fv := by
    intro h
    exact fresh_a (Finset.mem_union_right _ (h))
  have fresh_t_ne_a : t ≠ a :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  exact continuation fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z fresh_t_ne_v fresh_t_ne_u fresh_t_not_A
      fresh_t_not_X fresh_a_ne_y fresh_a_ne_v fresh_a_not_A fresh_a_not_X fresh_t_ne_a

/-- Stage 2 of the certificate `gHncodepredrepminimalndv`, deriving `fresh_x_ne_t` through
`dv_cache_0019`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage2 (x y z v u : Var) (A X : Class) (dv_A_u : u ∉ A.fv)
    (dv_A_v : v ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_X_z : z ∉ X.fv) (dv_u_y : u ≠ y)
    (dv_v_z : v ≠ z) (dv_x_z : x ≠ z) (t a : Var) (fresh_t_ne_x : t ≠ x) (fresh_t_ne_y : t ≠ y)
    (fresh_t_ne_z : t ≠ z) (fresh_t_ne_v : t ≠ v) (fresh_t_ne_u : t ≠ u) (fresh_t_not_A : t ∉ A.fv)
    (fresh_a_ne_y : a ≠ y) (fresh_a_ne_v : a ≠ v) (fresh_a_not_A : a ∉ A.fv)
    (fresh_a_not_X : a ∉ X.fv) (fresh_t_ne_a : t ≠ a) {Result : Type} (continuation : _ → _ → _ → _
    → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_x_ne_t : x ≠ t := Ne.symm fresh_t_ne_x
  have fresh_y_ne_t : y ≠ t := Ne.symm fresh_t_ne_y
  have fresh_z_ne_t : z ≠ t := Ne.symm fresh_t_ne_z
  have fresh_v_ne_t : v ≠ t := Ne.symm fresh_t_ne_v
  have fresh_u_ne_t : u ≠ t := Ne.symm fresh_t_ne_u
  have fresh_a_ne_t : a ≠ t := Ne.symm fresh_t_ne_a
  have dv_cache_0001 : v ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0002 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0003 : y ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_y, not_false_eq_true])
  have dv_cache_0004 : t ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_t_not_A, not_false_eq_true])
  have dv_cache_0005 : u ≠ y :=
    by
    exact (show u ≠ y from (by exact dv_u_y))
  have dv_cache_0006 : u ≠ t :=
    by
    exact (show u ≠ t from (by exact fresh_u_ne_t))
  have dv_cache_0007 : v ≠ t :=
    by
    exact (show v ≠ t from (by exact fresh_v_ne_t))
  have dv_cache_0008 : x ≠ t :=
    by
    exact (show x ≠ t from (by exact fresh_x_ne_t))
  have dv_cache_0009 : y ≠ t :=
    by
    exact (show y ≠ t from (by exact fresh_y_ne_t))
  have dv_cache_0010 : a ∉ ((Class.cv y)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_a_ne_y, not_false_eq_true])
  have dv_cache_0011 : a ∉ (X).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_X, not_false_eq_true])
  have dv_cache_0012 :
    a ∉
      ((synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
            (.cv t)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd, Finset.mem_union,
          Finset.mem_singleton, fresh_a_ne_y, fresh_a_ne_t, fresh_a_ne_v, fresh_a_not_A,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0013 : a ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_A, not_false_eq_true])
  have dv_cache_0014 : a ≠ v :=
    by
    exact (show a ≠ v from (by exact fresh_a_ne_v))
  have dv_cache_0015 : a ≠ t :=
    by
    exact (show a ≠ t from (by exact fresh_a_ne_t))
  have dv_cache_0016 : z ∉ ((Class.cv t)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_t, not_false_eq_true])
  have dv_cache_0017 : z ∉ ((synChncodepredends A X v)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          Finset.mem_union, Finset.mem_singleton, dv_A_z, dv_X_z, (Ne.symm dv_v_z),
          or_false, not_false_eq_true])
  have dv_cache_0018 :
    z ∉
      ((Wff.imp (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv t) (.cv x)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq, Finset.mem_union,
          Finset.mem_singleton, fresh_z_ne_t, (Ne.symm dv_x_z), (Ne.symm dv_v_z),
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0019 : t ∉ ((Wff.classEq (.cv y) (.cv u))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_t_ne_y, fresh_t_ne_u, or_false, not_false_eq_true])
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 dv_cache_0017
      dv_cache_0018 dv_cache_0019

/-- Stage 3 of the certificate `gHncodepredrepminimalndv`, deriving `dv_cache_0020` through `p0005`.
-/
@[expose]
noncomputable def gHncodepredrepminimalndvStage3 (x y z v u : Var) (A X : Class) (dv_A_y : y ∉ A.fv)
    (dv_X_y : y ∉ X.fv) (dv_u_y : u ≠ y) (dv_v_y : v ≠ y) (dv_x_y : x ≠ y) (dv_y_z : y ≠ z)
    (t : Var) (fresh_t_ne_x : t ≠ x) (fresh_t_ne_y : t ≠ y) (fresh_t_ne_z : t ≠ z)
    (fresh_t_ne_v : t ≠ v) (fresh_t_ne_u : t ≠ u) (fresh_t_not_A : t ∉ A.fv)
    (fresh_t_not_X : t ∉ X.fv) {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0020 :
    t ∉
      ((synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wral,
          NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, fresh_t_not_A, fresh_t_not_X,
          fresh_t_ne_v, fresh_t_ne_x, fresh_t_ne_u, fresh_t_ne_z, fresh_t_ne_y,
          compact_fv_not_mem_empty, or_false, and_false, not_false_eq_true])
  have dv_cache_0021 :
    y ∉
      ((synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wral,
          NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton, dv_A_y, dv_X_y, (Ne.symm dv_v_y), (Ne.symm dv_x_y),
          (Ne.symm dv_u_y), dv_y_z, compact_fv_not_mem_empty, or_false, and_false,
          not_false_eq_true])
  have p0000 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
  have p0001 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv y) X)
  have p0002 :=
    @gSimpl
      (synWa (.classMem A (synCvv))
        (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWral z (synChncodepredends A X v)
          (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv z) (.cv x)))))
  have p0003 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem A (synCvv))
      (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))) p0002
  have p0004 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem A (synCvv)) p0001 p0003
  have p0005 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem A (synCvv)) p0000 p0004
  exact continuation dv_cache_0020 dv_cache_0021 p0000 p0001 p0002 p0005

/-- Stage 4 of the certificate `gHncodepredrepminimalndv`, deriving `p0009` through `p0023`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage4 (x y z v u : Var) (A X : Class) (p0000 : _)
    (p0001 : _) (p0002 : _) {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0009 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem A (synCvv))
      (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))) p0002
  have p0010 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0009
  have p0011 :=
    @gSimpr
      (synWa (.classMem A (synCvv))
        (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWral z (synChncodepredends A X v)
          (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv z) (.cv x)))))
  have p0012 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      p0011
  have p0013 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0012
  have p0014 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv u) X)
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0013
  have p0015 :=
    @gSseldd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      X (synChwcn A) (.cv u) p0010 p0014
  have p0016 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv u) (synChwcn A)) p0001 p0015
  have p0017 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem (.cv u) (synChwcn A)) p0000 p0016
  have p0022 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0009
  have p0023 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv v) (synChwcn A)) p0001 p0022
  exact continuation p0010 p0011 p0012 p0013 p0017 p0022 p0023

/-- Stage 5 of the certificate `gHncodepredrepminimalndv`, deriving `p0024` through `p0047`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage5 (x y z v u : Var) (A X : Class)
    (dv_cache_0001 : v ∉ (A).fv) (p0000 : _) (p0001 : _) (p0005 : _) (p0010 : _) (p0012 : _)
    (p0017 : _) (p0022 : _) (p0023 : _) {Result : Type} (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have p0024 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem (.cv v) (synChwcn A)) p0000 p0023
  have p0025 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0017 p0024
  have p0031 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWss X (synChwcn A)) p0001 p0010
  have p0032 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv y) X)
  have p0033 :=
    @gSseldd
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      X (synChwcn A) (.cv y) p0031 p0032
  have p0034 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem (.cv y) (synChwcn A)) p0000 p0033
  have p0035 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv y) (synChwcn A)) p0025 p0034
  have p0036 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv y) (synChwcn A)))
      p0005 p0035
  have p0042 := @gHncodepredendsssndv v A X dv_cache_0001
  have p0043 :=
    @gSyl
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv v) (synChwcn A))
      (synWss (synChncodepredends A X v) (synCfv (synC2nd) (.cv v))) p0022 p0042
  have p0046 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0012
  have p0047 :=
    @gSseldd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synChncodepredends A X v) (synCfv (synC2nd) (.cv v)) (.cv x) p0043 p0046
  exact continuation p0024 p0032 p0036 p0047

/-- Stage 6 of the certificate `gHncodepredrepminimalndv`, deriving `p0048` through `p0061`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage6 (x y z v u : Var) (A X : Class) (p0000 : _)
    (p0001 : _) (p0013 : _) (p0036 : _) (p0047 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0048 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0001 p0047
  have p0049 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0000 p0048
  have p0055 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.classMem (.cv u) X)
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0013
  have p0056 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0001 p0055
  have p0057 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0000 p0056
  have p0058 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0049 p0057
  have p0059 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
  have p0060 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
      p0058 p0059
  have p0061 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv y) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x))))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      p0036 p0060
  exact continuation p0061

/-- Stage 7 of the certificate `gHncodepredrepminimalndv`, deriving `p0062` through `p0071`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage7 (x y z v u : Var) (A X : Class) (t : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0002 : u ∉ (A).fv) (dv_cache_0003 : y ∉ (A).fv)
    (dv_cache_0004 : t ∉ (A).fv) (dv_cache_0005 : u ≠ y) (dv_cache_0006 : u ≠ t)
    (dv_cache_0007 : v ≠ t) (dv_cache_0008 : x ≠ t) (dv_cache_0009 : y ≠ t) (p0061 : _)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0062 :=
    @gHncodepredstrictdescentndv x y t v u A dv_cache_0002 dv_cache_0001 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
  have p0063 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv y) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))))
      (synWrex t (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0061 p0062
  have p0064 :=
    @gSimpr
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
  have p0065 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0064
  have p0066 :=
    @gElstrictseg x t (synCfv (synC2nd) (.cv v)) (synCfv (synC1st) (.cv v))
  have p0067 :=
    @gBiimpi
      (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
        (synWa (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x))
          (synWne (.cv t) (.cv x))))
      p0066
  have p0068 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
        (synWa (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x))
          (synWne (.cv t) (.cv x))))
      p0065 p0067
  have p0069 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWa (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (synWne (.cv t) (.cv x)))
      p0068
  have p0070 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (synWne (.cv t) (.cv x))
      p0069
  have p0071 :=
    @gSimpl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
              (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
  exact continuation p0063 p0064 p0068 p0069 p0070 p0071

/-- Stage 8 of the certificate `gHncodepredrepminimalndv`, deriving `p0075` through `p0089`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage8 (x y z v u : Var) (A X : Class) (t : Var)
    (p0000 : _) (p0001 : _) (p0011 : _) (p0032 : _) (p0068 : _) (p0071 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0075 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      p0011
  have p0076 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      p0001 p0075
  have p0077 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      p0000 p0076
  have p0078 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      p0071 p0077
  have p0084 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWa (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (synWne (.cv t) (.cv x)))
      p0068
  have p0088 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (.classMem (.cv y) X) p0000 p0032
  have p0089 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (.classMem (.cv y) X) p0071 p0088
  exact continuation p0078 p0084 p0089

/-- Stage 9 of the certificate `gHncodepredrepminimalndv`, deriving `p0091` through `p0107`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage9 (x y z v u : Var) (A X : Class) (t a : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0010 : a ∉ ((Class.cv y)).fv)
    (dv_cache_0011 : a ∉ (X).fv) (dv_cache_0012 : _) (dv_cache_0013 : a ∉ (A).fv)
    (dv_cache_0014 : a ≠ v) (dv_cache_0015 : a ≠ t) (p0024 : _) (p0064 : _) (p0071 : _) (p0084 : _)
    (p0089 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0091 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
            (synCsn (.cv x)))))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0064
  have p0092 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv y) X)
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0089 p0091
  have p0093 :=
    @gBreq1 (.cv a) (.cv y)
      (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))
      (synChwniso A)
  have p0094 :=
    @gRspcev
      (synWbr (.cv a) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      a (.cv y) X dv_cache_0010 dv_cache_0011 dv_cache_0012 p0093
  have p0095 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (.classMem (.cv y) X) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      (synWrex a X (synWbr (.cv a) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0092 p0094
  have p0096 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWrex a X (synWbr (.cv a) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0084 p0095
  have p0105 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (.classMem (.cv v) (synChwcn A)) p0071 p0024
  have p0106 :=
    @gHncodepredendsmemndv t v a A X dv_cache_0013 dv_cache_0001 dv_cache_0011
      dv_cache_0014 dv_cache_0015
  have p0107 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv v) (synChwcn A))
      (synWb (.classMem (.cv t) (synChncodepredends A X v))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWrex a X
            (synWbr (.cv a) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv t))))))
      p0105 p0106
  exact continuation p0096 p0107

/-- Stage 10 of the certificate `gHncodepredrepminimalndv`, deriving `p0108` through `p0125`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage10 (x y z v u : Var) (A X : Class) (t a : Var)
    (dv_cache_0016 : z ∉ ((Class.cv t)).fv) (dv_cache_0017 : z ∉ ((synChncodepredends A X v)).fv)
    (dv_cache_0018 : _) (dv_cache_0019 : t ∉ ((Wff.classEq (.cv y) (.cv u))).fv) (dv_cache_0020 : _)
    (p0063 : _) (p0069 : _) (p0070 : _) (p0078 : _) (p0096 : _) (p0107 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0108 :=
    @gMpbird
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synChncodepredends A X v))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWrex a X
          (synWbr (.cv a) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      p0096 p0107
  have p0109 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWral z (synChncodepredends A X v)
        (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv z) (.cv x))))
      (.classMem (.cv t) (synChncodepredends A X v)) p0078 p0108
  have p0110 := @gBreq1 (.cv z) (.cv t) (.cv x) (synCfv (synC1st) (.cv v))
  have p0111 := @gEqeq1 (.cv z) (.cv t) (.cv x)
  have p0112 :=
    @gImbi12d (.classEq (.cv z) (.cv t))
      (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
      (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (.classEq (.cv z) (.cv x))
      (.classEq (.cv t) (.cv x)) p0110 p0111
  have p0113 :=
    @gRspccva
      (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x)) (.classEq (.cv z) (.cv x)))
      (.imp (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (.classEq (.cv t) (.cv x)))
      z (.cv t) (synChncodepredends A X v) dv_cache_0016 dv_cache_0017 dv_cache_0018
      p0112
  have p0114 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWral z (synChncodepredends A X v)
          (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv z) (.cv x)))) (.classMem (.cv t) (synChncodepredends A X v)))
      (.imp (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (.classEq (.cv t) (.cv x)))
      p0109 p0113
  have p0115 :=
    @gMpd
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (.classEq (.cv t) (.cv x))
      p0070 p0114
  have p0122 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWbr (.cv t) (synCfv (synC1st) (.cv v)) (.cv x)) (synWne (.cv t) (.cv x))
      p0069
  have p0123 :=
    @gPm221ddne
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
                (synWa (.classMem (.cv x) (synChncodepredends A X v))
                  (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                      (synChnwcutcode (synCfv (synC1st) (.cv v))
                        (synCfv (synC2nd) (.cv v)) (.cv x)))))
                (synWral z (synChncodepredends A X v)
                  (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                    (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X)) (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))) (synWa
          (.classMem (.cv t) (synCin (synCfv (synC2nd) (.cv v))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
                (synCsn (.cv x))))) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classEq (.cv y) (.cv u)) (.cv t) (.cv x) p0115 p0122
  have p0124 :=
    @gRexlimddv
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
              (synWa (.classMem (.cv x) (synChncodepredends A X v))
                (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                    (synChnwcutcode (synCfv (synC1st) (.cv v))
                      (synCfv (synC2nd) (.cv v)) (.cv x)))))
              (synWral z (synChncodepredends A X v)
                (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      (.classEq (.cv y) (.cv u)) t
      (synCin (synCfv (synC2nd) (.cv v))
        (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv v)) (synCid)))
          (synCsn (.cv x))))
      dv_cache_0019 dv_cache_0020 p0063 p0123
  have p0125 :=
    @gEx
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv u))
      (.classEq (.cv y) (.cv u)) p0124
  exact continuation p0125

/-- Stage 11 of the certificate `gHncodepredrepminimalndv`, deriving `p0126`. -/
@[expose]
noncomputable def gHncodepredrepminimalndvStage11 (x y z v u : Var) (A X : Class)
    (dv_cache_0021 : _) (p0125 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0126 :=
    @gRalrimiva
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral z (synChncodepredends A X v)
            (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv z) (.cv x))))))
      (.imp (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv u)) (.classEq (.cv y) (.cv u)))
      y X dv_cache_0021 p0125
  exact continuation p0126

/-- Checked nominal proof certificate identified upstream as `g_hncodepredrepminimalndv`. -/
@[expose]
noncomputable def gHncodepredrepminimalndv (x : Var) (y : Var) (z : Var) (v : Var)
    (u : Var) (A : Class) (X : Class) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_X_y : y ∉ X.fv) (dv_X_z : z ∉ X.fv)
    (dv_u_y : u ≠ y) (_dv_u_z : u ≠ z) (dv_v_y : v ≠ y) (dv_v_z : v ≠ z) (dv_x_y : x ≠ y)
    (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.imp (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
                  (synChnwcutcode (synCfv (synC1st) (.cv v))
                    (synCfv (synC2nd) (.cv v)) (.cv x)))))
            (synWral z (synChncodepredends A X v)
              (.imp (synWbr (.cv z) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv z) (.cv x)))))) (synWral y X (.imp (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
            (.classEq (.cv y) (.cv u))))) :=
  by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ z } : Finset Var) ∪
            ({ v } : Finset Var) ∪
          ({ u } : Finset Var) ∪
        A.fv ∪
      X.fv
  let t : Var := freshVar proofSupport 0
  let a : Var := freshVar proofSupport 1
  refine gHncodepredrepminimalndvStage1 x y z v u A X fun fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z
      fresh_t_ne_v fresh_t_ne_u fresh_t_not_A fresh_t_not_X fresh_a_ne_y fresh_a_ne_v fresh_a_not_A
      fresh_a_not_X fresh_t_ne_a ↦ ?_
  refine gHncodepredrepminimalndvStage2 x y z v u A X dv_A_u dv_A_v dv_A_y dv_A_z dv_X_z dv_u_y
      dv_v_z dv_x_z t a fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z fresh_t_ne_v fresh_t_ne_u
      fresh_t_not_A fresh_a_ne_y fresh_a_ne_v fresh_a_not_A fresh_a_not_X fresh_t_ne_a fun
      dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005 dv_cache_0006
      dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012
      dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 dv_cache_0017 dv_cache_0018
      dv_cache_0019 ↦ ?_
  refine gHncodepredrepminimalndvStage3 x y z v u A X dv_A_y dv_X_y dv_u_y dv_v_y dv_x_y dv_y_z t
      fresh_t_ne_x fresh_t_ne_y fresh_t_ne_z fresh_t_ne_v fresh_t_ne_u fresh_t_not_A fresh_t_not_X
      fun dv_cache_0020 dv_cache_0021 p0000 p0001 p0002 p0005 ↦ ?_
  refine gHncodepredrepminimalndvStage4 x y z v u A X p0000 p0001 p0002 fun p0010 p0011 p0012 p0013
      p0017 p0022 p0023 ↦ ?_
  refine gHncodepredrepminimalndvStage5 x y z v u A X dv_cache_0001 p0000 p0001 p0005 p0010 p0012
      p0017 p0022 p0023 fun p0024 p0032 p0036 p0047 ↦ ?_
  refine gHncodepredrepminimalndvStage6 x y z v u A X p0000 p0001 p0013 p0036 p0047 fun p0061 ↦ ?_
  refine gHncodepredrepminimalndvStage7 x y z v u A X t dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 p0061 fun
      p0063 p0064 p0068 p0069 p0070 p0071 ↦ ?_
  refine gHncodepredrepminimalndvStage8 x y z v u A X t p0000 p0001 p0011 p0032 p0068 p0071 fun
      p0078 p0084 p0089 ↦ ?_
  refine gHncodepredrepminimalndvStage9 x y z v u A X t a dv_cache_0001 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0024 p0064 p0071 p0084 p0089 fun
      p0096 p0107 ↦ ?_
  refine gHncodepredrepminimalndvStage10 x y z v u A X t a dv_cache_0016 dv_cache_0017 dv_cache_0018
      dv_cache_0019 dv_cache_0020 p0063 p0069 p0070 p0078 p0096 p0107 fun p0125 ↦ ?_
  refine gHncodepredrepminimalndvStage11 x y z v u A X dv_cache_0021 p0125 fun p0126 ↦ ?_
  exact p0126


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part045`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodepredemptyminimalndv`, deriving `fresh_t_ne_y` through
`fresh_t_ne_a`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndvStage1 (y v : Var) (A X : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ y } : Finset Var) ∪ ({ v } : Finset Var) ∪ A.fv ∪ X.fv
  let t : Var := freshVar proofSupport 0
  let a : Var := freshVar proofSupport 1
  have fresh_t : t ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_a : a ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_t :
    t ∉ proofSupport :=
    fresh_t
  have fresh_a :
    a ∉ proofSupport :=
    fresh_a
  have fresh_t_ne_y : t ≠ y := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have fresh_t_ne_v : t ≠ v := by
    intro h
    exact
      fresh_t
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_t_not_A : t ∉ A.fv := by
    intro h
    exact fresh_t (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_t_not_X : t ∉ X.fv := by
    intro h
    exact fresh_t (Finset.mem_union_right _ (h))
  have fresh_a_ne_y : a ≠ y := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have fresh_a_ne_v : a ≠ v := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_a_not_A : a ∉ A.fv := by
    intro h
    exact fresh_a (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_a_not_X : a ∉ X.fv := by
    intro h
    exact fresh_a (Finset.mem_union_right _ (h))
  have fresh_t_ne_a : t ≠ a :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  exact continuation fresh_t_ne_y fresh_t_ne_v fresh_t_not_A fresh_t_not_X fresh_a_ne_y fresh_a_ne_v
      fresh_a_not_A fresh_a_not_X fresh_t_ne_a

/-- Stage 2 of the certificate `gHncodepredemptyminimalndv`, deriving `fresh_y_ne_t` through
`p0001`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndvStage2 (y v : Var) (A X : Class) (dv_A_v : v ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_X_y : y ∉ X.fv) (dv_v_y : v ≠ y) (t a : Var) (fresh_t_ne_y : t ≠ y)
    (fresh_t_ne_v : t ≠ v) (fresh_t_not_A : t ∉ A.fv) (fresh_t_not_X : t ∉ X.fv)
    (fresh_a_ne_y : a ≠ y) (fresh_a_ne_v : a ≠ v) (fresh_a_not_A : a ∉ A.fv)
    (fresh_a_not_X : a ∉ X.fv) (fresh_t_ne_a : t ≠ a) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_y_ne_t : y ≠ t := Ne.symm fresh_t_ne_y
  have fresh_v_ne_t : v ≠ t := Ne.symm fresh_t_ne_v
  have fresh_a_ne_t : a ≠ t := Ne.symm fresh_t_ne_a
  have dv_cache_0001 : y ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_y, not_false_eq_true])
  have dv_cache_0002 : v ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0003 : t ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_t_not_A, not_false_eq_true])
  have dv_cache_0004 : y ≠ v :=
    by
    exact (show y ≠ v from (by exact Ne.symm dv_v_y))
  have dv_cache_0005 : y ≠ t :=
    by
    exact (show y ≠ t from (by exact fresh_y_ne_t))
  have dv_cache_0006 : v ≠ t :=
    by
    exact (show v ≠ t from (by exact fresh_v_ne_t))
  have dv_cache_0007 : a ∉ ((Class.cv y)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_a_ne_y, not_false_eq_true])
  have dv_cache_0008 : a ∉ (X).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_X, not_false_eq_true])
  have dv_cache_0009 :
    a ∉
      ((synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
            (.cv t)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd, Finset.mem_union,
          Finset.mem_singleton, fresh_a_ne_y, fresh_a_ne_t, fresh_a_ne_v, fresh_a_not_A,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0010 : a ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_A, not_false_eq_true])
  have dv_cache_0011 : a ≠ v :=
    by
    exact (show a ≠ v from (by exact fresh_a_ne_v))
  have dv_cache_0012 : a ≠ t :=
    by
    exact (show a ≠ t from (by exact fresh_a_ne_t))
  have dv_cache_0013 : t ∉ ((Wff.classEq (.cv y) (.cv v))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_t_ne_y, fresh_t_ne_v, or_false, not_false_eq_true])
  have dv_cache_0014 :
    t ∉
      ((synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
            (.cv v)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : t ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv, Finset.mem_union,
          Finset.mem_singleton, fresh_t_not_A, fresh_t_not_X, fresh_t_ne_v, fresh_t_ne_y,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0015 :
    y ∉
      ((synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0, Finset.mem_union,
          Finset.mem_singleton, dv_A_y, dv_X_y, (Ne.symm dv_v_y),
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have p0000 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv v))
  have p0001 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv v))
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0000 p0001

/-- Stage 3 of the certificate `gHncodepredemptyminimalndv`, deriving `p0002` through `p0035`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndvStage3 (y v : Var) (A X : Class) (t : Var)
    (dv_cache_0001 : y ∉ (A).fv) (dv_cache_0002 : v ∉ (A).fv) (dv_cache_0003 : t ∉ (A).fv)
    (dv_cache_0004 : y ≠ v) (dv_cache_0005 : y ≠ t) (dv_cache_0006 : v ≠ t) (p0000 : _) (p0001 : _)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0002 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem (.cv y) X)
  have p0003 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
      (.classEq (synChncodepredends A X v) (synC0))
  have p0004 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X))
      p0003
  have p0005 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) p0002 p0004
  have p0006 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (.classMem A (synCvv)) p0001 p0005
  have p0010 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X))
      p0003
  have p0011 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) (.classMem (.cv v) X) p0010
  have p0012 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) p0002 p0011
  have p0013 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem (.cv y) X)
  have p0014 :=
    @gSseldd
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      X (synChwcn A) (.cv y) p0012 p0013
  have p0015 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (.classMem (.cv y) (synChwcn A)) p0001 p0014
  have p0023 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) (.classMem (.cv v) X) p0010
  have p0024 :=
    @gSseldd
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      X (synChwcn A) (.cv v) p0011 p0023
  have p0025 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classMem (.cv v) (synChwcn A)) p0002 p0024
  have p0026 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (.classMem (.cv v) (synChwcn A)) p0001 p0025
  have p0027 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (.classMem (.cv y) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0015 p0026
  have p0028 :=
    @gJca
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (.classMem A (synCvv))
      (synWa (.classMem (.cv y) (synChwcn A)) (.classMem (.cv v) (synChwcn A))) p0006
      p0027
  have p0029 :=
    @gHncodecmpstrictbrndv t v y A dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006
  have p0030 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (.classMem A (synCvv))
        (synWa (.classMem (.cv y) (synChwcn A)) (.classMem (.cv v) (synChwcn A))))
      (synWb (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)) (synWrex t (synCfv (synC2nd) (.cv v)) (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      p0028 p0029
  have p0031 :=
    @gMpbid
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv v))
      (synWrex t (synCfv (synC2nd) (.cv v)) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0000 p0030
  have p0032 :=
    @gSimpl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
  have p0035 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
      (.classEq (synChncodepredends A X v) (synC0))
  exact continuation p0002 p0013 p0026 p0031 p0032 p0035

/-- Stage 4 of the certificate `gHncodepredemptyminimalndv`, deriving `p0036` through `p0052`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndvStage4 (y v : Var) (A X : Class) (t a : Var)
    (dv_cache_0007 : a ∉ ((Class.cv y)).fv) (dv_cache_0008 : a ∉ (X).fv) (dv_cache_0009 : _)
    (p0001 : _) (p0002 : _) (p0013 : _) (p0032 : _) (p0035 : _) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have p0036 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.classEq (synChncodepredends A X v) (synC0)) p0002 p0035
  have p0037 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (.classEq (synChncodepredends A X v) (synC0)) p0001 p0036
  have p0038 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (.classEq (synChncodepredends A X v) (synC0)) p0032 p0037
  have p0039 :=
    @gSimpr
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
  have p0040 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0039
  have p0044 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (.classMem (.cv y) X) p0001 p0013
  have p0045 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (.classMem (.cv y) X) p0032 p0044
  have p0047 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0039
  have p0048 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv y) X)
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      p0045 p0047
  have p0049 :=
    @gBreq1 (.cv a) (.cv y)
      (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))
      (synChwniso A)
  have p0050 :=
    @gRspcev
      (synWbr (.cv a) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      a (.cv y) X dv_cache_0007 dv_cache_0008 dv_cache_0009 p0049
  have p0051 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (.classMem (.cv y) X) (synWbr (.cv y) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      (synWrex a X (synWbr (.cv a) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0048 p0050
  have p0052 :=
    @gJca
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
      (synWrex a X (synWbr (.cv a) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t))))
      p0040 p0051
  exact continuation p0038 p0052

/-- Stage 5 of the certificate `gHncodepredemptyminimalndv`, deriving `p0065` through `p0074`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndvStage5 (y v : Var) (A X : Class) (t a : Var)
    (dv_cache_0002 : v ∉ (A).fv) (dv_cache_0008 : a ∉ (X).fv) (dv_cache_0010 : a ∉ (A).fv)
    (dv_cache_0011 : a ≠ v) (dv_cache_0012 : a ≠ t)
    (dv_cache_0013 : t ∉ ((Wff.classEq (.cv y) (.cv v))).fv) (dv_cache_0014 : _) (dv_cache_0015 : _)
    (p0026 : _) (p0031 : _) (p0032 : _) (p0038 : _) (p0052 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0065 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (.classMem (.cv v) (synChwcn A)) p0032 p0026
  have p0066 :=
    @gHncodepredendsmemndv t v a A X dv_cache_0010 dv_cache_0002 dv_cache_0008
      dv_cache_0011 dv_cache_0012
  have p0067 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv v) (synChwcn A))
      (synWb (.classMem (.cv t) (synChncodepredends A X v))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWrex a X
            (synWbr (.cv a) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv t))))))
      p0065 p0066
  have p0068 :=
    @gMpbird
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synChncodepredends A X v))
      (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v))) (synWrex a X
          (synWbr (.cv a) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      p0052 p0067
  have p0069 := @gNe0i (synChncodepredends A X v) (.cv t)
  have p0070 :=
    @gSyl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classMem (.cv t) (synChncodepredends A X v))
      (synWne (synChncodepredends A X v) (synC0)) p0068 p0069
  have p0071 :=
    @gPm221ddne
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
          (synWbr (.cv y)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v)))
        (synWa (.classMem (.cv t) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv y) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv t)))))
      (.classEq (.cv y) (.cv v)) (synChncodepredends A X v) (synC0) p0038 p0070
  have p0072 :=
    @gRexlimddv
      (synWa (synWa (synWa (synWa (.classMem A (synCvv))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
        (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)))
      (synWbr (.cv y) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv t)))
      (.classEq (.cv y) (.cv v)) t (synCfv (synC2nd) (.cv v)) dv_cache_0013
      dv_cache_0014 p0031 p0071
  have p0073 :=
    @gEx
      (synWa (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (.classMem (.cv y) X))
      (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
        (.cv v))
      (.classEq (.cv y) (.cv v)) p0072
  have p0074 :=
    @gRalrimiva
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (.classEq (synChncodepredends A X v) (synC0)))
      (.imp (synWbr (.cv y) (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A)))
          (.cv v)) (.classEq (.cv y) (.cv v)))
      y X dv_cache_0015 p0073
  exact continuation p0074

/-- Checked nominal proof certificate identified upstream as `g_hncodepredemptyminimalndv`. -/
@[expose]
noncomputable def gHncodepredemptyminimalndv (y : Var) (v : Var) (A : Class) (X : Class)
    (dv_A_v : v ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_X_y : y ∉ X.fv) (dv_v_y : v ≠ y) :
    Nominal.NPrf
      (.imp (synWa (synWa (.classMem A (synCvv))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (.classEq (synChncodepredends A X v) (synC0))) (synWral y X (.imp (synWbr (.cv y)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv v))
            (.classEq (.cv y) (.cv v))))) :=
  by
  let proofSupport : Finset Var :=
    ({ y } : Finset Var) ∪ ({ v } : Finset Var) ∪ A.fv ∪ X.fv
  let t : Var := freshVar proofSupport 0
  let a : Var := freshVar proofSupport 1
  refine gHncodepredemptyminimalndvStage1 y v A X fun fresh_t_ne_y fresh_t_ne_v fresh_t_not_A
      fresh_t_not_X fresh_a_ne_y fresh_a_ne_v fresh_a_not_A fresh_a_not_X fresh_t_ne_a ↦ ?_
  refine gHncodepredemptyminimalndvStage2 y v A X dv_A_v dv_A_y dv_X_y dv_v_y t a fresh_t_ne_y
      fresh_t_ne_v fresh_t_not_A fresh_t_not_X fresh_a_ne_y fresh_a_ne_v fresh_a_not_A fresh_a_not_X
      fresh_t_ne_a fun dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0000 p0001 ↦ ?_
  refine gHncodepredemptyminimalndvStage3 y v A X t dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 p0000 p0001 fun p0002 p0013 p0026 p0031 p0032
      p0035 ↦ ?_
  refine gHncodepredemptyminimalndvStage4 y v A X t a dv_cache_0007 dv_cache_0008 dv_cache_0009
      p0001 p0002 p0013 p0032 p0035 fun p0038 p0052 ↦ ?_
  refine gHncodepredemptyminimalndvStage5 y v A X t a dv_cache_0002 dv_cache_0008 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0026 p0031 p0032 p0038
      p0052 fun p0074 ↦ ?_
  exact p0074

/-- Checked nominal proof certificate identified upstream as `g_wefrndv`. -/
@[expose]
noncomputable def gWefrndv (D : Class) (R : Class) :
    Nominal.NPrf (.imp (synWbr R (synCwe) D) (synWbr R (synCfound) D)) :=
  by
  have p0000 := (Nominal.classEqRefl (synCwe))
  have p0001 := @gBreqi R D (synCwe) (synCin (synCstrict) (synCfound)) p0000
  have p0002 := @gBrin R D (synCstrict) (synCfound)
  have p0003 :=
    @gBitri (synWbr R (synCwe) D) (synWbr R (synCin (synCstrict) (synCfound)) D)
      (synWa (synWbr R (synCstrict) D) (synWbr R (synCfound) D)) p0001 p0002
  have p0004 :=
    @gSimprbi (synWbr R (synCwe) D) (synWbr R (synCstrict) D)
      (synWbr R (synCfound) D) p0003
  exact p0004


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part046`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodeprednonemptyminimalndv`, deriving `fresh_a_ne_z` through
`fresh_a_ne_x`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage1 (z v u : Var) (A X : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ z } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv ∪ X.fv
  let a : Var := freshVar proofSupport 0
  let x : Var := freshVar proofSupport 1
  have fresh_a : a ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_x : x ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_a :
    a ∉ proofSupport :=
    fresh_a
  have fresh_x :
    x ∉ proofSupport :=
    fresh_x
  have fresh_a_ne_z : a ≠ z := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))
  have fresh_a_ne_v : a ≠ v := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_a_ne_u : a ≠ u := by
    intro h
    exact
      fresh_a
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_a_not_A : a ∉ A.fv := by
    intro h
    exact fresh_a (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_a_not_X : a ∉ X.fv := by
    intro h
    exact fresh_a (Finset.mem_union_right _ (h))
  have fresh_x_ne_z : x ≠ z := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))
  have fresh_x_ne_v : x ≠ v := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_x_ne_u : x ≠ u := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_x_not_A : x ∉ A.fv := by
    intro h
    exact fresh_x (Finset.mem_union_left _ (Finset.mem_union_right _ (h)))
  have fresh_x_not_X : x ∉ X.fv := by
    intro h
    exact fresh_x (Finset.mem_union_right _ (h))
  have fresh_a_ne_x : a ≠ x :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  exact continuation fresh_a_ne_z fresh_a_ne_v fresh_a_ne_u fresh_a_not_A fresh_a_not_X fresh_x_ne_z
      fresh_x_ne_v fresh_x_ne_u fresh_x_not_A fresh_x_not_X fresh_a_ne_x

/-- Stage 2 of the certificate `gHncodeprednonemptyminimalndv`, deriving `fresh_z_ne_a` through
`dv_cache_0020`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage2 (z v u : Var) (A X : Class)
    (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_X_u : u ∉ X.fv)
    (dv_X_z : z ∉ X.fv) (dv_u_v : u ≠ v) (dv_u_z : u ≠ z) (dv_v_z : v ≠ z) (a x : Var)
    (fresh_a_ne_z : a ≠ z) (fresh_a_ne_v : a ≠ v) (fresh_a_ne_u : a ≠ u) (fresh_a_not_A : a ∉ A.fv)
    (fresh_a_not_X : a ∉ X.fv) (fresh_x_ne_z : x ≠ z) (fresh_x_ne_v : x ≠ v) (fresh_x_ne_u : x ≠ u)
    (fresh_x_not_A : x ∉ A.fv) (fresh_x_not_X : x ∉ X.fv) (fresh_a_ne_x : a ≠ x) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
    _ → _ → Result) :=
  show Result from by
  have fresh_z_ne_a : z ≠ a := Ne.symm fresh_a_ne_z
  have fresh_v_ne_a : v ≠ a := Ne.symm fresh_a_ne_v
  have fresh_u_ne_a : u ≠ a := Ne.symm fresh_a_ne_u
  have fresh_u_ne_x : u ≠ x := Ne.symm fresh_x_ne_u
  have fresh_x_ne_a : x ≠ a := Ne.symm fresh_a_ne_x
  have dv_cache_0001 : v ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0002 : x ∉ ((synCfv (synC1st) (.cv v))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_x_ne_v, compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have dv_cache_0003 : a ∉ ((synCfv (synC1st) (.cv v))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_a_ne_v, compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have dv_cache_0004 : x ∉ ((synChncodepredends A X v)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          Finset.mem_union, Finset.mem_singleton, fresh_x_not_A, fresh_x_not_X,
          fresh_x_ne_v, or_false, not_false_eq_true])
  have dv_cache_0005 : a ∉ ((synChncodepredends A X v)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          Finset.mem_union, Finset.mem_singleton, fresh_a_not_A, fresh_a_not_X,
          fresh_a_ne_v, or_false, not_false_eq_true])
  have dv_cache_0006 : x ≠ a :=
    by
    exact (show x ≠ a from (by exact fresh_x_ne_a))
  have dv_cache_0007 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0008 : u ∉ (X).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_X_u, not_false_eq_true])
  have dv_cache_0009 : u ≠ v :=
    by
    exact (show u ≠ v from (by exact dv_u_v))
  have dv_cache_0010 : u ≠ x :=
    by
    exact (show u ≠ x from (by exact fresh_u_ne_x))
  have dv_cache_0011 : z ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_z, not_false_eq_true])
  have dv_cache_0012 : a ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_A, not_false_eq_true])
  have dv_cache_0013 : z ∉ (X).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_X_z, not_false_eq_true])
  have dv_cache_0014 : a ∉ (X).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : a ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_a_not_X, not_false_eq_true])
  have dv_cache_0015 : u ≠ z :=
    by
    exact (show u ≠ z from (by exact dv_u_z))
  have dv_cache_0016 : u ≠ a :=
    by
    exact (show u ≠ a from (by exact fresh_u_ne_a))
  have dv_cache_0017 : v ≠ z :=
    by
    exact (show v ≠ z from (by exact dv_v_z))
  have dv_cache_0018 : v ≠ a :=
    by
    exact (show v ≠ a from (by exact fresh_v_ne_a))
  have dv_cache_0019 : x ≠ z :=
    by
    exact (show x ≠ z from (by exact fresh_x_ne_z))
  have dv_cache_0020 : z ≠ a :=
    by
    exact (show z ≠ a from (by exact fresh_z_ne_a))
  exact continuation fresh_u_ne_a fresh_u_ne_x dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015
      dv_cache_0016 dv_cache_0017 dv_cache_0018 dv_cache_0019 dv_cache_0020

/-- Stage 3 of the certificate `gHncodeprednonemptyminimalndv`, deriving `dv_cache_0021` through
`p0029`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage3 (z v u : Var) (A X : Class)
    (dv_A_u : u ∉ A.fv) (dv_X_u : u ∉ X.fv) (dv_u_v : u ≠ v) (a x : Var) (fresh_u_ne_a : u ≠ a)
    (fresh_x_ne_z : x ≠ z) (fresh_x_ne_v : x ≠ v) (fresh_x_ne_u : x ≠ u) (fresh_u_ne_x : u ≠ x)
    (fresh_x_not_A : x ∉ A.fv) (fresh_x_not_X : x ∉ X.fv) (dv_cache_0001 : v ∉ (A).fv)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0021 :
    u ∉
      ((synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (synWne (synChncodepredends A X v) (synC0)))
          (synWa (.classMem (.cv x) (synChncodepredends A X v))
            (synWral a (synChncodepredends A X v)
              (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv a) (.cv x))))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wne,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wral,
          NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton, dv_A_u, dv_X_u, dv_u_v, fresh_u_ne_x, fresh_u_ne_a,
          compact_fv_not_mem_empty, or_false, and_false, not_false_eq_true])
  have dv_cache_0022 :
    x ∉
      ((synWrex u X (synWral z X (.imp (synWbr (.cv z)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
              (.classEq (.cv z) (.cv u)))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wral,
          NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cdif,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_ccnv,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classEq, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton, fresh_x_not_X, fresh_x_ne_z, fresh_x_ne_u, fresh_x_not_A,
          or_false, and_false, not_false_eq_true])
  have dv_cache_0023 :
    x ∉
      ((synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wss,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wne,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodepredends,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c0, Finset.mem_union,
          Finset.mem_singleton, fresh_x_not_A, fresh_x_not_X, fresh_x_ne_v,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have p0000 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
        (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
      (synWne (synChncodepredends A X v) (synC0))
  have p0001 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
      (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)) p0000
  have p0002 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) (.classMem (.cv v) X) p0001
  have p0005 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) (.classMem (.cv v) X) p0001
  have p0006 :=
    @gSseldd
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      X (synChwcn A) (.cv v) p0002 p0005
  have p0007 := @gHwcnwendv v A dv_cache_0001
  have p0008 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem (.cv v) (synChwcn A))
      (synWbr (synCfv (synC1st) (.cv v)) (synCwe) (synCfv (synC2nd) (.cv v))) p0006
      p0007
  have p0009 := @gWefrndv (synCfv (synC2nd) (.cv v)) (synCfv (synC1st) (.cv v))
  have p0010 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWbr (synCfv (synC1st) (.cv v)) (synCwe) (synCfv (synC2nd) (.cv v)))
      (synWbr (synCfv (synC1st) (.cv v)) (synCfound) (synCfv (synC2nd) (.cv v)))
      p0008 p0009
  have p0012 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
      (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)) p0000
  have p0013 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) (.classMem X (synCvv)) p0012
  have p0016 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) (.classMem X (synCvv)) p0012
  have p0017 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) (.classMem X (synCvv)) p0013 p0016
  have p0018 := @gHncodepredendsexg v A X dv_cache_0001
  have p0019 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
      (.classMem (synChncodepredends A X v) (synCvv)) p0017 p0018
  have p0027 := @gHncodepredendsssndv v A X dv_cache_0001
  have p0028 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem (.cv v) (synChwcn A))
      (synWss (synChncodepredends A X v) (synCfv (synC2nd) (.cv v))) p0006 p0027
  have p0029 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
        (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
      (synWne (synChncodepredends A X v) (synC0))
  exact continuation dv_cache_0021 dv_cache_0022 dv_cache_0023 p0002 p0006 p0010 p0013 p0019 p0028
      p0029

/-- Stage 4 of the certificate `gHncodeprednonemptyminimalndv`, deriving `p0030` through `p0053`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage4 (v u : Var) (A X : Class) (a x : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0002 : x ∉ ((synCfv (synC1st) (.cv v))).fv)
    (dv_cache_0003 : a ∉ ((synCfv (synC1st) (.cv v))).fv)
    (dv_cache_0004 : x ∉ ((synChncodepredends A X v)).fv)
    (dv_cache_0005 : a ∉ ((synChncodepredends A X v)).fv) (dv_cache_0006 : x ≠ a)
    (dv_cache_0007 : u ∉ (A).fv) (dv_cache_0008 : u ∉ (X).fv) (dv_cache_0009 : u ≠ v)
    (dv_cache_0010 : u ≠ x) (p0006 : _) (p0010 : _) (p0013 : _) (p0019 : _) (p0028 : _) (p0029 : _)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0030 :=
    @gFrd
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      x a (synCfv (synC2nd) (.cv v)) (synCfv (synC1st) (.cv v)) (synCvv)
      (synChncodepredends A X v) dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 p0010 p0019 p0028 p0029
  have p0031 :=
    @gSimpr
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWa (.classMem (.cv x) (synChncodepredends A X v))
        (synWral a (synChncodepredends A X v)
          (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv a) (.cv x)))))
  have p0032 :=
    @gSimpld
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWral a (synChncodepredends A X v)
        (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv a) (.cv x))))
      p0031
  have p0033 :=
    @gSimpl
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWa (.classMem (.cv x) (synChncodepredends A X v))
        (synWral a (synChncodepredends A X v)
          (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv a) (.cv x)))))
  have p0041 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem (.cv v) (synChwcn A)) p0033 p0006
  have p0042 :=
    @gHncodepredendsmemndv x v u A X dv_cache_0007 dv_cache_0001 dv_cache_0008
      dv_cache_0009 dv_cache_0010
  have p0043 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv v) (synChwcn A))
      (synWb (.classMem (.cv x) (synChncodepredends A X v))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWrex u X
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))))
      p0041 p0042
  have p0044 :=
    @gMpbid
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWrex u X
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      p0032 p0043
  have p0045 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWrex u X (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0044
  have p0046 :=
    @gSimpl
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (synWne (synChncodepredends A X v) (synC0)))
          (synWa (.classMem (.cv x) (synChncodepredends A X v))
            (synWral a (synChncodepredends A X v)
              (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
  have p0047 :=
    @gSimpld
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv u) X) p0046
  have p0052 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (.classMem A (synCvv)) p0033 p0013
  have p0053 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem A (synCvv)) p0047 p0052
  exact continuation p0030 p0031 p0032 p0033 p0041 p0045 p0046 p0047 p0053

/-- Stage 5 of the certificate `gHncodeprednonemptyminimalndv`, deriving `p0060` through `p0085`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage5 (v u : Var) (A X : Class) (a x : Var)
    (p0002 : _) (p0032 : _) (p0033 : _) (p0041 : _) (p0046 : _) (p0047 : _) (p0053 : _)
    {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0060 :=
    @gSyl
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWss X (synChwcn A)) p0033 p0002
  have p0061 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWss X (synChwcn A)) p0047 p0060
  have p0073 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv v) (synChwcn A)) p0047 p0041
  have p0074 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0061 p0073
  have p0075 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (.classMem A (synCvv))
      (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))) p0053 p0074
  have p0080 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v)) p0047 p0032
  have p0082 :=
    @gSimprd
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv u) X) p0046
  have p0083 :=
    @gSimpr
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (synWne (synChncodepredends A X v) (synC0)))
          (synWa (.classMem (.cv x) (synChncodepredends A X v))
            (synWral a (synChncodepredends A X v)
              (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
  have p0084 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (.classMem (.cv u) X)
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0082 p0083
  have p0085 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0080 p0084
  exact continuation p0075 p0085

/-- Stage 6 of the certificate `gHncodeprednonemptyminimalndv`, deriving `p0089` through `p0097`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage6 (z v u : Var) (A X : Class) (a x : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0006 : x ≠ a) (dv_cache_0007 : u ∉ (A).fv)
    (dv_cache_0011 : z ∉ (A).fv) (dv_cache_0012 : a ∉ (A).fv) (dv_cache_0013 : z ∉ (X).fv)
    (dv_cache_0014 : a ∉ (X).fv) (dv_cache_0015 : u ≠ z) (dv_cache_0016 : u ≠ a)
    (dv_cache_0017 : v ≠ z) (dv_cache_0018 : v ≠ a) (dv_cache_0019 : x ≠ z) (dv_cache_0020 : z ≠ a)
    (dv_cache_0021 : _) (p0031 : _) (p0045 : _) (p0047 : _) (p0075 : _) (p0085 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0089 :=
    @gSimprd
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (.classMem (.cv x) (synChncodepredends A X v))
      (synWral a (synChncodepredends A X v)
        (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv a) (.cv x))))
      p0031
  have p0090 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWral a (synChncodepredends A X v)
        (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv a) (.cv x))))
      p0047 p0089
  have p0091 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWral a (synChncodepredends A X v)
        (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv a) (.cv x))))
      p0085 p0090
  have p0092 :=
    @gJca
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (.classMem A (synCvv))
        (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A))))
      (synWa (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWa (.classMem (.cv u) X) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWral a (synChncodepredends A X v)
          (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
            (.classEq (.cv a) (.cv x)))))
      p0075 p0091
  have p0093 :=
    @gHncodepredrepminimalndv x z a v u A X dv_cache_0007 dv_cache_0001 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 dv_cache_0017
      dv_cache_0018 dv_cache_0019 dv_cache_0006 dv_cache_0020
  have p0094 :=
    @gSyl
      (synWa (synWa (synWa (synWa
              (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
                (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
              (synWne (synChncodepredends A X v) (synC0)))
            (synWa (.classMem (.cv x) (synChncodepredends A X v))
              (synWral a (synChncodepredends A X v)
                (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                  (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
        (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWa (synWa (.classMem A (synCvv))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) (synChwcn A)))) (synWa
          (synWa (.classMem (.cv x) (synChncodepredends A X v)) (synWa (.classMem (.cv u) X)
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWral z X (.imp (synWbr (.cv z)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
          (.classEq (.cv z) (.cv u))))
      p0092 p0093
  have p0095 :=
    @gEx
      (synWa (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
              (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
            (synWne (synChncodepredends A X v) (synC0)))
          (synWa (.classMem (.cv x) (synChncodepredends A X v))
            (synWral a (synChncodepredends A X v)
              (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
                (.classEq (.cv a) (.cv x)))))) (.classMem (.cv u) X))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (synWral z X (.imp (synWbr (.cv z)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
          (.classEq (.cv z) (.cv u))))
      p0094
  have p0096 :=
    @gReximdva
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (synWral z X (.imp (synWbr (.cv z)
            (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
          (.classEq (.cv z) (.cv u))))
      u X dv_cache_0021 p0095
  have p0097 :=
    @gMpd
      (synWa (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWa (.classMem (.cv x) (synChncodepredends A X v))
          (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x))))))
      (synWrex u X (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWrex u X (synWral z X (.imp (synWbr (.cv z)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
            (.classEq (.cv z) (.cv u)))))
      p0045 p0096
  exact continuation p0097

/-- Stage 7 of the certificate `gHncodeprednonemptyminimalndv`, deriving `p0098_e00_recanon` through
`p0098`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndvStage7 (z v u : Var) (A X : Class) (a x : Var)
    (dv_cache_0022 : _) (dv_cache_0023 : _) (p0030 : Nominal.NPrf (.imp (synWa (synWa (synWa
    (.classMem A (synCvv)) (.classMem X (synCvv))) (synWa (synWss X (synChwcn A)) (.classMem (.cv v)
    X))) (synWne (synChncodepredends A X v) (synC0))) (synWrex x (synChncodepredends A X v) (synWral
    a (synChncodepredends A X v) (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x)) (.objEq a
    x)))))) (p0097 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0098_e00_recanon :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0)))
        (synWrex x (synChncodepredends A X v) (synWral a (synChncodepredends A X v)
            (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
              (.classEq (.cv a) (.cv x)))))) :=
    Nominal.RecanonTransportDev.transport
      (by
        unfold synWa synWne synChncodepredends synCuni synWex synCima synWrex
          synWbr synCop synCun synCnin synWnan synCcompl synC2nd synCopab
          synChncodepredinputs synCin synCxp synCsn synCpw1 synCfv synCio synC0
          synCdif synCvv
        simp (config :=
          { failIfUnchanged := false }) only [NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st]
        apply Nominal.RecanonTransportDev.TRecanonWff.imp
        · exact Nominal.RecanonTransportDev.TRecanonWff.same _
        · apply Nominal.RecanonTransportDev.TRecanonWff.neg
          apply Nominal.RecanonTransportDev.TRecanonWff.all
          apply Nominal.RecanonTransportDev.TRecanonWff.neg
          apply Nominal.RecanonTransportDev.TRecanonWff.neg
          apply Nominal.RecanonTransportDev.TRecanonWff.imp
          · exact Nominal.RecanonTransportDev.TRecanonWff.same _
          · apply Nominal.RecanonTransportDev.TRecanonWff.neg
            apply Nominal.RecanonTransportDev.TRecanonWff.all
            apply Nominal.RecanonTransportDev.TRecanonWff.imp
            · exact Nominal.RecanonTransportDev.TRecanonWff.same _
            · apply Nominal.RecanonTransportDev.TRecanonWff.imp
              · exact Nominal.RecanonTransportDev.TRecanonWff.same _
              · exact Nominal.RecanonTransportDev.TRecanonWff.objEq_classEq _ _)
      p0030
  have p0098 :=
    @gRexlimddv
      (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
          (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
        (synWne (synChncodepredends A X v) (synC0)))
      (synWral a (synChncodepredends A X v)
        (.imp (synWbr (.cv a) (synCfv (synC1st) (.cv v)) (.cv x))
          (.classEq (.cv a) (.cv x))))
      (synWrex u X (synWral z X (.imp (synWbr (.cv z)
              (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
            (.classEq (.cv z) (.cv u)))))
      x (synChncodepredends A X v) dv_cache_0022 dv_cache_0023 p0098_e00_recanon p0097
  exact continuation p0098

/-- Checked nominal proof certificate identified upstream as `g_hncodeprednonemptyminimalndv`. -/
@[expose]
noncomputable def gHncodeprednonemptyminimalndv (z : Var) (v : Var) (u : Var) (A : Class)
    (X : Class) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_z : z ∉ A.fv)
    (dv_X_u : u ∉ X.fv) (dv_X_z : z ∉ X.fv) (dv_u_v : u ≠ v) (dv_u_z : u ≠ z)
    (dv_v_z : v ≠ z) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (.classMem X (synCvv)))
            (synWa (synWss X (synChwcn A)) (.classMem (.cv v) X)))
          (synWne (synChncodepredends A X v) (synC0))) (synWrex u X (synWral z X (.imp
              (synWbr (.cv z)
                (synCdif (synChncodecmpset A) (synCcnv (synChncodecmpset A))) (.cv u))
              (.classEq (.cv z) (.cv u)))))) :=
  by
  let proofSupport : Finset Var :=
    ({ z } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv ∪ X.fv
  let a : Var := freshVar proofSupport 0
  let x : Var := freshVar proofSupport 1
  refine gHncodeprednonemptyminimalndvStage1 z v u A X fun fresh_a_ne_z fresh_a_ne_v fresh_a_ne_u
      fresh_a_not_A fresh_a_not_X fresh_x_ne_z fresh_x_ne_v fresh_x_ne_u fresh_x_not_A fresh_x_not_X
      fresh_a_ne_x ↦ ?_
  refine gHncodeprednonemptyminimalndvStage2 z v u A X dv_A_u dv_A_v dv_A_z dv_X_u dv_X_z dv_u_v
      dv_u_z dv_v_z a x fresh_a_ne_z fresh_a_ne_v fresh_a_ne_u fresh_a_not_A fresh_a_not_X
      fresh_x_ne_z fresh_x_ne_v fresh_x_ne_u fresh_x_not_A fresh_x_not_X fresh_a_ne_x fun
      fresh_u_ne_a fresh_u_ne_x dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016
      dv_cache_0017 dv_cache_0018 dv_cache_0019 dv_cache_0020 ↦ ?_
  refine gHncodeprednonemptyminimalndvStage3 z v u A X dv_A_u dv_X_u dv_u_v a x fresh_u_ne_a
      fresh_x_ne_z fresh_x_ne_v fresh_x_ne_u fresh_u_ne_x fresh_x_not_A fresh_x_not_X dv_cache_0001
      fun dv_cache_0021 dv_cache_0022 dv_cache_0023 p0002 p0006 p0010 p0013 p0019 p0028 p0029 ↦ ?_
  refine gHncodeprednonemptyminimalndvStage4 v u A X a x dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0010 p0006 p0010 p0013 p0019 p0028 p0029 fun p0030 p0031 p0032 p0033 p0041 p0045
      p0046 p0047 p0053 ↦ ?_
  refine gHncodeprednonemptyminimalndvStage5 v u A X a x p0002 p0032 p0033 p0041 p0046 p0047 p0053
      fun p0075 p0085 ↦ ?_
  refine gHncodeprednonemptyminimalndvStage6 z v u A X a x dv_cache_0001 dv_cache_0006 dv_cache_0007
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016
      dv_cache_0017 dv_cache_0018 dv_cache_0019 dv_cache_0020 dv_cache_0021 p0031 p0045 p0047 p0075
      p0085 fun p0097 ↦ ?_
  refine gHncodeprednonemptyminimalndvStage7 z v u A X a x dv_cache_0022 dv_cache_0023 p0030 p0097
      fun p0098 ↦ ?_
  exact p0098


end NFChoice.DirectNominalPrf.WPPReplay

end
