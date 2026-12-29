/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NominalWPPReplayChunk017Compact001Block007

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NominalWPPReplayChunk017Compact001Part032`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHnwcutcodestrictextendndv`, deriving `dv_cache_0001` through
`p0011`. -/
@[expose]
noncomputable def gHnwcutcodestrictextendndvStage1 (x z w v u : Var) (A : Class) (dv_A_v : v ∉ A.fv)
    (dv_A_w : w ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_u_z : u ≠ z) (dv_v_z : v ≠ z) (dv_w_z : w ≠ z)
    (dv_x_z : x ≠ z) {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0001 : v ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0002 : w ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_w, not_false_eq_true])
  have dv_cache_0003 :
    z ∉
      ((synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))))).fv :=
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
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_singleton, dv_A_z, (Ne.symm dv_u_z), (Ne.symm dv_v_z),
          (Ne.symm dv_w_z), (Ne.symm dv_x_z), compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have p0000 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
  have p0001 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
  have p0002 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
  have p0003 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0004 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0003
  have p0005 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem A (synCvv)) p0002 p0004
  have p0006 := @gHwnisoer A
  have p0007 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (.classMem A (synCvv)) (synWbr (synChwniso A) (synCer) (synChwcn A)) p0005
      p0006
  have p0010 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0003
  have p0011 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0010
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 p0000 p0001 p0002 p0007 p0010 p0011

/-- Stage 2 of the certificate `gHnwcutcodestrictextendndv`, deriving `p0012` through `p0031`. -/
@[expose]
noncomputable def gHnwcutcodestrictextendndvStage2 (x z w v u : Var) (A : Class)
    (dv_cache_0001 : v ∉ (A).fv) (p0002 : _) (p0010 : _) (p0011 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have p0012 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0011
  have p0013 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) p0002 p0012
  have p0018 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0011
  have p0019 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv v) (synChwcn A)) p0002 p0018
  have p0021 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0022 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0021
  have p0023 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0002 p0022
  have p0024 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (.classMem (.cv v) (synChwcn A)) (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      p0019 p0023
  have p0025 := @gHnwcutcodeambientndv x v A dv_cache_0001
  have p0026 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (.classMem (.cv v) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv v))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv x)) (synChwcn A))
      p0024 p0025
  have p0030 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0010
  have p0031 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv w) (synChwcn A)) p0002 p0030
  exact continuation p0013 p0021 p0026 p0031

/-- Stage 3 of the certificate `gHnwcutcodestrictextendndv`, deriving `p0032` through `p0045`. -/
@[expose]
noncomputable def gHnwcutcodestrictextendndvStage3 (x z w v u : Var) (A : Class)
    (dv_cache_0002 : w ∉ (A).fv) (dv_cache_0003 : _) (p0002 : _) (p0007 : _) (p0013 : _) (p0021 : _)
    (p0026 : _) (p0031 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0032 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
  have p0033 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (.classMem (.cv z) (synCfv (synC2nd) (.cv w)))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv x)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      p0032
  have p0034 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (.classMem (.cv w) (synChwcn A)) (.classMem (.cv z) (synCfv (synC2nd) (.cv w)))
      p0031 p0033
  have p0035 := @gHnwcutcodeambientndv z w A dv_cache_0002
  have p0036 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (.classMem (.cv w) (synChwcn A))
        (.classMem (.cv z) (synCfv (synC2nd) (.cv w))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
          (.cv z)) (synChwcn A))
      p0034 p0035
  have p0039 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0021
  have p0040 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0002 p0039
  have p0042 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (.classMem (.cv z) (synCfv (synC2nd) (.cv w)))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv x)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      p0032
  have p0043 :=
    @gErtrd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv z) (synCfv (synC2nd) (.cv w))) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synChwcn A) (synChwniso A) (.cv u)
      (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
      (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))
      p0007 p0013 p0026 p0036 p0040 p0042
  have p0044 :=
    @gExp32
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv z) (synCfv (synC2nd) (.cv w)))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv x)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      p0043
  have p0045 :=
    @gReximdvai
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
          (.cv x)) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      z (synCfv (synC2nd) (.cv w)) dv_cache_0003 p0044
  exact continuation p0045

/-- Stage 4 of the certificate `gHnwcutcodestrictextendndv`, deriving `p0046` through `p0047`. -/
@[expose]
noncomputable def gHnwcutcodestrictextendndvStage4 (x z w v u : Var) (A : Class) (p0000 : _)
    (p0001 : _) (p0045 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0046 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.imp (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0001 p0045
  have p0047 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0000 p0046
  exact continuation p0047

/-- Checked nominal proof certificate identified upstream as `g_hnwcutcodestrictextendndv`. -/
@[expose]
noncomputable def gHnwcutcodestrictextendndv (x : Var) (z : Var) (w : Var) (v : Var)
    (u : Var) (A : Class) (_dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv)
    (dv_A_z : z ∉ A.fv) (dv_u_z : u ≠ z) (dv_v_z : v ≠ z) (dv_w_z : w ≠ z)
    (dv_x_z : x ≠ z) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A))))
            (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z))))) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z))))) :=
  by
  refine gHnwcutcodestrictextendndvStage1 x z w v u A dv_A_v dv_A_w dv_A_z dv_u_z dv_v_z dv_w_z
      dv_x_z fun dv_cache_0001 dv_cache_0002 dv_cache_0003 p0000 p0001 p0002 p0007 p0010 p0011 ↦ ?_
  refine gHnwcutcodestrictextendndvStage2 x z w v u A dv_cache_0001 p0002 p0010 p0011 fun p0013
      p0021 p0026 p0031 ↦ ?_
  refine gHnwcutcodestrictextendndvStage3 x z w v u A dv_cache_0002 dv_cache_0003 p0002 p0007 p0013
      p0021 p0026 p0031 fun p0045 ↦ ?_
  refine gHnwcutcodestrictextendndvStage4 x z w v u A p0000 p0001 p0045 fun p0047 ↦ ?_
  exact p0047

/-- Stage 1 of the certificate `gHncodecmptransisonisondv`, deriving `fresh_z_ne_w` through
`fresh_z_not_A`. -/
@[expose]
noncomputable def gHncodecmptransisonisondvStage1 (w v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let z : Var := freshVar proofSupport 0
  have fresh_z : z ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_z :
    z ∉ proofSupport :=
    fresh_z
  have fresh_z_ne_w : z ≠ w := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have fresh_z_ne_u : z ≠ u := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_z_not_A : z ∉ A.fv := by
    intro h
    exact fresh_z (Finset.mem_union_right _ (h))
  exact continuation fresh_z_ne_w fresh_z_ne_u fresh_z_not_A

/-- Stage 2 of the certificate `gHncodecmptransisonisondv`, deriving `dv_cache_0001` through
`p0036`. -/
@[expose]
noncomputable def gHncodecmptransisonisondvStage2 (w v u : Var) (A : Class) (z : Var)
    (fresh_z_ne_w : z ≠ w) (fresh_z_ne_u : z ≠ u) (fresh_z_not_A : z ∉ A.fv) {Result : Type}
    (continuation : _ → _ → Result) :=
  show Result from by
  have dv_cache_0001 : z ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_z_not_A, not_false_eq_true])
  have dv_cache_0002 : z ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_u, not_false_eq_true])
  have dv_cache_0003 : z ∉ ((Class.cv w)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_w, not_false_eq_true])
  have p0000 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWbr (.cv v) (synChwniso A) (.cv w))
  have p0001 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A) (.cv v)) p0000
  have p0002 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0001
  have p0003 := @gHwnisoer A
  have p0004 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem A (synCvv)) (synWbr (synChwniso A) (synCer) (synChwcn A)) p0002
      p0003
  have p0007 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0001
  have p0008 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0007
  have p0009 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0008
  have p0014 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0008
  have p0018 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0007
  have p0020 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A) (.cv v)) p0000
  have p0021 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWbr (.cv v) (synChwniso A) (.cv w))
  have p0022 :=
    @gErtrd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synChwcn A) (synChwniso A) (.cv u) (.cv v) (.cv w) p0004 p0009 p0014 p0018 p0020
      p0021
  have p0023 :=
    @gOrc (synWbr (.cv u) (synChwniso A) (.cv w))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
  have p0024 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWbr (.cv u) (synChwniso A) (.cv w))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0022 p0023
  have p0034 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0009 p0018
  have p0035 :=
    @gHncodecmpsetstrictcutsemclndv z A (.cv u) (.cv w) dv_cache_0001 dv_cache_0002
      dv_cache_0003
  have p0036 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWb (synWbr (.cv u) (synChncodecmpset A) (.cv w))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv w))
          (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z))))))
      p0034 p0035
  exact continuation p0024 p0036

/-- Stage 3 of the certificate `gHncodecmptransisonisondv`, deriving `p0037` through `p0038`. -/
@[expose]
noncomputable def gHncodecmptransisonisondvStage3 (w v u : Var) (A : Class) (z : Var) (p0024 : _)
    (p0036 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0037 :=
    @gBiimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0036
  have p0038 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0024 p0037
  exact continuation p0038

/-- Checked nominal proof certificate identified upstream as `g_hncodecmptransisonisondv`. -/
@[expose]
noncomputable def gHncodecmptransisonisondv (w : Var) (v : Var) (u : Var) (A : Class)
    (_dv_A_u : u ∉ A.fv) (_dv_A_v : v ∉ A.fv) (_dv_A_w : w ∉ A.fv) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
          (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWbr (.cv u) (synChncodecmpset A) (.cv w))) :=
  by
  let proofSupport : Finset Var :=
    ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let z : Var := freshVar proofSupport 0
  refine gHncodecmptransisonisondvStage1 w v u A fun fresh_z_ne_w fresh_z_ne_u fresh_z_not_A ↦ ?_
  refine gHncodecmptransisonisondvStage2 w v u A z fresh_z_ne_w fresh_z_ne_u fresh_z_not_A fun p0024
      p0036 ↦ ?_
  refine gHncodecmptransisonisondvStage3 w v u A z p0024 p0036 fun p0038 ↦ ?_
  exact p0038


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part033`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodecmptransisoncutndv`, deriving `fresh_z_ne_y` through
`fresh_z_not_A`. -/
@[expose]
noncomputable def gHncodecmptransisoncutndvStage1 (y w v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ y } : Finset Var) ∪ ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  have fresh_z : z ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_z :
    z ∉ proofSupport :=
    fresh_z
  have fresh_z_ne_y : z ≠ y := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))
  have fresh_z_ne_w : z ≠ w := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_z_ne_u : z ≠ u := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_z_not_A : z ∉ A.fv := by
    intro h
    exact fresh_z (Finset.mem_union_right _ (h))
  exact continuation fresh_z_ne_y fresh_z_ne_w fresh_z_ne_u fresh_z_not_A

/-- Stage 2 of the certificate `gHncodecmptransisoncutndv`, deriving `fresh_y_ne_z` through `p0000`.
-/
@[expose]
noncomputable def gHncodecmptransisoncutndvStage2 (y w v u : Var) (A : Class) (dv_A_w : w ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_u_y : u ≠ y) (dv_v_y : v ≠ y) (dv_w_y : w ≠ y) (z : Var)
    (fresh_z_ne_y : z ≠ y) (fresh_z_ne_w : z ≠ w) (fresh_z_ne_u : z ≠ u) (fresh_z_not_A : z ∉ A.fv)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_y_ne_z : y ≠ z := Ne.symm fresh_z_ne_y
  have dv_cache_0001 : w ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_w, not_false_eq_true])
  have dv_cache_0002 : Disjoint ((Class.cv z)).fv ((synCfv (synC1st) (.cv w))).fv :=
    by
    exact
      (show Disjoint ((Class.cv z)).fv ((synCfv (synC1st) (.cv w))).fv from (by
          rw [NFChoice.Compiler.CoreFVSimp.fv_class_cv,
            NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv];
          exact
            (show
              Disjoint (({ z } : Finset Var)) ((((Class.cv w)).fv) ∪ (((synC1st)).fv))
              from
              (Finset.disjoint_union_right.mpr
                ⟨(show Disjoint (({ z } : Finset Var)) (((Class.cv w)).fv) from
                    (by
                      rw [NFChoice.Compiler.CoreFVSimp.fv_class_cv];
                      exact
                        (show Disjoint (({ z } : Finset Var)) (({ w } : Finset Var)) from
                          (Finset.disjoint_singleton_left.mpr
                            (show z ∉ ({ w } : Finset Var) from
                              (by
                                simpa only [Finset.mem_singleton] using
                                  (show z ≠ w from (by exact fresh_z_ne_w)))))))),
                  (show Disjoint (({ z } : Finset Var)) (((synC1st)).fv) from
                    (by
                      rw [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st];
                      exact
                        (show Disjoint (({ z } : Finset Var)) ((∅ : Finset Var)) from
                          (by simp))))⟩))))
  have dv_cache_0003 : z ∉ ((Class.cv y)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_y, not_false_eq_true])
  have dv_cache_0004 : z ∉ ((synCfv (synC2nd) (.cv w))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_union,
          Finset.mem_singleton, fresh_z_ne_w, compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have dv_cache_0005 :
    z ∉
      ((synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
            (.cv y)))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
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
          Finset.mem_singleton, fresh_z_ne_u, fresh_z_ne_y, fresh_z_ne_w, fresh_z_not_A,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0006 :
    y ∉
      ((synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, (Ne.symm dv_w_y), (Ne.symm dv_u_y),
          fresh_y_ne_z, dv_A_y, compact_fv_not_mem_empty, or_false, and_false,
          not_false_eq_true])
  have dv_cache_0007 :
    y ∉
      ((synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWbr (.cv u) (synChwniso A) (.cv v)))).fv :=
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
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso, Finset.mem_union,
          Finset.mem_singleton, dv_A_y, (Ne.symm dv_u_y), (Ne.symm dv_v_y),
          (Ne.symm dv_w_y), compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0008 : z ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_z_not_A, not_false_eq_true])
  have dv_cache_0009 : z ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_u, not_false_eq_true])
  have dv_cache_0010 : z ∉ ((Class.cv w)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_w, not_false_eq_true])
  have p0000 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 p0000

/-- Stage 3 of the certificate `gHncodecmptransisoncutndv`, deriving `p0001` through `p0032`. -/
@[expose]
noncomputable def gHncodecmptransisoncutndvStage3 (y w v u : Var) (A : Class)
    (dv_cache_0001 : w ∉ (A).fv) (p0000 : _) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have p0001 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      p0000
  have p0002 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  have p0003 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A) (.cv v))
  have p0004 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      p0002 p0003
  have p0005 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0004
  have p0006 := @gHwnisoer A
  have p0007 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv)) (synWbr (synChwniso A) (synCer) (synChwcn A)) p0005
      p0006
  have p0011 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0004
  have p0012 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0011
  have p0013 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0012
  have p0019 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0012
  have p0024 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0011
  have p0027 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv w) (synChwcn A)) (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      p0024 p0001
  have p0028 := @gHnwcutcodeambientndv y w A dv_cache_0001
  have p0029 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv w) (synChwcn A))
        (.classMem (.cv y) (synCfv (synC2nd) (.cv w))))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
          (.cv y)) (synChwcn A))
      p0027 p0028
  have p0031 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A) (.cv v))
  have p0032 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWbr (.cv u) (synChwniso A) (.cv v)) p0002 p0031
  exact continuation p0001 p0003 p0007 p0013 p0019 p0029 p0032

/-- Stage 4 of the certificate `gHncodecmptransisoncutndv`, deriving `p0034` through `p0051`. -/
@[expose]
noncomputable def gHncodecmptransisoncutndvStage4 (y w v u : Var) (A : Class) (z : Var)
    (dv_cache_0002 : Disjoint ((Class.cv z)).fv ((synCfv (synC1st) (.cv w))).fv)
    (dv_cache_0003 : z ∉ ((Class.cv y)).fv) (dv_cache_0004 : z ∉ ((synCfv (synC2nd) (.cv w))).fv)
    (dv_cache_0005 : _) (dv_cache_0006 : _) (dv_cache_0007 : _) (p0000 : _) (p0001 : _) (p0003 : _)
    (p0007 : _) (p0013 : _) (p0019 : _) (p0029 : _) (p0032 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0034 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      p0000
  have p0035 :=
    @gErtrd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synChwcn A) (synChwniso A) (.cv u) (.cv v)
      (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))
      p0007 p0013 p0019 p0029 p0032 p0034
  have p0036 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      p0001 p0035
  have p0037 :=
    @gHnwcutcodeeq3 (.cv z) (.cv y) (synCfv (synC2nd) (.cv w))
      (synCfv (synC1st) (.cv w)) dv_cache_0002
  have p0038 :=
    @gBreq2d (.classEq (.cv z) (.cv y))
      (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))
      (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))
      (.cv u) (synChwniso A) p0037
  have p0039 :=
    @gRspcev
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      z (.cv y) (synCfv (synC2nd) (.cv w)) dv_cache_0003 dv_cache_0004 dv_cache_0005
      p0038
  have p0040 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0036 p0039
  have p0041 :=
    @gExp32
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0040
  have p0042 :=
    @gRexlimdv
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      y (synCfv (synC2nd) (.cv w)) dv_cache_0006 dv_cache_0007 p0041
  have p0043 :=
    @gImp
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0042
  have p0044 :=
    @gOlc
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWbr (.cv u) (synChwniso A) (.cv w))
  have p0045 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0043 p0044
  have p0046 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  have p0048 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      p0046 p0003
  have p0049 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0048
  have p0050 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0049
  have p0051 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0050
  exact continuation p0045 p0049 p0051

/-- Stage 5 of the certificate `gHncodecmptransisoncutndv`, deriving `p0056` through `p0061`. -/
@[expose]
noncomputable def gHncodecmptransisoncutndvStage5 (y w v u : Var) (A : Class) (z : Var)
    (dv_cache_0008 : z ∉ (A).fv) (dv_cache_0009 : z ∉ ((Class.cv u)).fv)
    (dv_cache_0010 : z ∉ ((Class.cv w)).fv) (p0045 : _) (p0049 : _) (p0051 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0056 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0049
  have p0057 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0051 p0056
  have p0058 :=
    @gHncodecmpsetstrictcutsemclndv z A (.cv u) (.cv w) dv_cache_0008 dv_cache_0009
      dv_cache_0010
  have p0059 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWb (synWbr (.cv u) (synChncodecmpset A) (.cv w))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv w))
          (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z))))))
      p0057 p0058
  have p0060 :=
    @gBiimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0059
  have p0061 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0045 p0060
  exact continuation p0061

/-- Checked nominal proof certificate identified upstream as `g_hncodecmptransisoncutndv`. -/
@[expose]
noncomputable def gHncodecmptransisoncutndv (y : Var) (w : Var) (v : Var) (u : Var)
    (A : Class) (_dv_A_u : u ∉ A.fv) (_dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_u_y : u ≠ y) (dv_v_y : v ≠ y) (dv_w_y : w ≠ y) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
          (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv y))))) (synWbr (.cv u) (synChncodecmpset A) (.cv w))) :=
  by
  let proofSupport : Finset Var :=
    ({ y } : Finset Var) ∪ ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  refine gHncodecmptransisoncutndvStage1 y w v u A fun fresh_z_ne_y fresh_z_ne_w fresh_z_ne_u
      fresh_z_not_A ↦ ?_
  refine gHncodecmptransisoncutndvStage2 y w v u A dv_A_w dv_A_y dv_u_y dv_v_y dv_w_y z fresh_z_ne_y
      fresh_z_ne_w fresh_z_ne_u fresh_z_not_A fun dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0010 p0000 ↦ ?_
  refine gHncodecmptransisoncutndvStage3 y w v u A dv_cache_0001 p0000 fun p0001 p0003 p0007 p0013
      p0019 p0029 p0032 ↦ ?_
  refine gHncodecmptransisoncutndvStage4 y w v u A z dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 p0000 p0001 p0003 p0007 p0013 p0019 p0029 p0032 fun
      p0045 p0049 p0051 ↦ ?_
  refine gHncodecmptransisoncutndvStage5 y w v u A z dv_cache_0008 dv_cache_0009 dv_cache_0010 p0045
      p0049 p0051 fun p0061 ↦ ?_
  exact p0061


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part034`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodecmptranscutonisondv`, deriving `fresh_z_ne_x` through
`fresh_z_not_A`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondvStage1 (x w v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  have fresh_z : z ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_z :
    z ∉ proofSupport :=
    fresh_z
  have fresh_z_ne_x : z ≠ x := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))
  have fresh_z_ne_w : z ≠ w := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_z_ne_v : z ≠ v := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_z_ne_u : z ≠ u := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_z_not_A : z ∉ A.fv := by
    intro h
    exact fresh_z (Finset.mem_union_right _ (h))
  exact continuation fresh_z_ne_x fresh_z_ne_w fresh_z_ne_v fresh_z_ne_u fresh_z_not_A

/-- Stage 2 of the certificate `gHncodecmptranscutonisondv`, deriving `fresh_x_ne_z` through
`p0004`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondvStage2 (x w v u : Var) (A : Class) (dv_A_u : u ∉ A.fv)
    (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv) (dv_A_x : x ∉ A.fv) (dv_u_x : u ≠ x) (dv_v_x : v ≠ x)
    (dv_w_x : w ≠ x) (z : Var) (fresh_z_ne_x : z ≠ x) (fresh_z_ne_w : z ≠ w) (fresh_z_ne_v : z ≠ v)
    (fresh_z_ne_u : z ≠ u) (fresh_z_not_A : z ∉ A.fv) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_x_ne_z : x ≠ z := Ne.symm fresh_z_ne_x
  have fresh_w_ne_z : w ≠ z := Ne.symm fresh_z_ne_w
  have fresh_v_ne_z : v ≠ z := Ne.symm fresh_z_ne_v
  have fresh_u_ne_z : u ≠ z := Ne.symm fresh_z_ne_u
  have dv_cache_0001 : v ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0002 : w ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_w, not_false_eq_true])
  have dv_cache_0003 : z ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_z_not_A, not_false_eq_true])
  have dv_cache_0004 : v ≠ z :=
    by
    exact (show v ≠ z from (by exact fresh_v_ne_z))
  have dv_cache_0005 : w ≠ z :=
    by
    exact (show w ≠ z from (by exact fresh_w_ne_z))
  have dv_cache_0006 : x ≠ z :=
    by
    exact (show x ≠ z from (by exact fresh_x_ne_z))
  have dv_cache_0007 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0008 : u ≠ z :=
    by
    exact (show u ≠ z from (by exact fresh_u_ne_z))
  have dv_cache_0009 :
    x ∉
      ((synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, (Ne.symm dv_w_x), (Ne.symm dv_u_x),
          fresh_x_ne_z, dv_A_x, compact_fv_not_mem_empty, or_false, and_false,
          not_false_eq_true])
  have dv_cache_0010 :
    x ∉
      ((synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWbr (.cv v) (synChwniso A) (.cv w)))).fv :=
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
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso, Finset.mem_union,
          Finset.mem_singleton, dv_A_x, (Ne.symm dv_u_x), (Ne.symm dv_v_x),
          (Ne.symm dv_w_x), compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0011 : z ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_u, not_false_eq_true])
  have dv_cache_0012 : z ∉ ((Class.cv w)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_w, not_false_eq_true])
  have p0000 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0001 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
  have p0002 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      p0000 p0001
  have p0003 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0004 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0002 p0003
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 p0000 p0001 p0002 p0003 p0004

/-- Stage 3 of the certificate `gHncodecmptranscutonisondv`, deriving `p0008` through `p0027`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondvStage3 (x w v u : Var) (A : Class) (z : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0002 : w ∉ (A).fv) (dv_cache_0003 : z ∉ (A).fv)
    (dv_cache_0004 : v ≠ z) (dv_cache_0005 : w ≠ z) (dv_cache_0006 : x ≠ z)
    (dv_cache_0007 : u ∉ (A).fv) (dv_cache_0008 : u ≠ z) (p0000 : _) (p0002 : _) (p0003 : _)
    (p0004 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0008 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0002
  have p0009 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0008
  have p0010 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0009
  have p0015 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0008
  have p0016 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0010 p0015
  have p0018 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
  have p0019 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWbr (.cv v) (synChwniso A) (.cv w)) p0000 p0018
  have p0021 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0003
  have p0022 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0019 p0021
  have p0023 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWa (synWbr (.cv v) (synChwniso A) (.cv w))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv v))))
      p0016 p0022
  have p0024 :=
    @gHnwcutcodetransportndv x z w v A dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006
  have p0025 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv v) (synChwniso A) (.cv w))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0023 p0024
  have p0026 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0004 p0025
  have p0027 :=
    @gHnwcutcodestrictextendndv x z w v u A dv_cache_0007 dv_cache_0001 dv_cache_0002
      dv_cache_0003 dv_cache_0008 dv_cache_0004 dv_cache_0005 dv_cache_0006
  exact continuation p0026 p0027

/-- Stage 4 of the certificate `gHncodecmptranscutonisondv`, deriving `p0028` through `p0047`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondvStage4 (x w v u : Var) (A : Class) (z : Var)
    (dv_cache_0003 : z ∉ (A).fv) (dv_cache_0009 : _) (dv_cache_0010 : _)
    (dv_cache_0011 : z ∉ ((Class.cv u)).fv) (dv_cache_0012 : z ∉ ((Class.cv w)).fv) (p0001 : _)
    (p0026 : _) (p0027 : _) {Result : Type} (continuation : _ → _ → Result) :=
  show Result from by
  have p0028 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0026 p0027
  have p0029 :=
    @gExp32
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0028
  have p0030 :=
    @gRexlimdv
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      x (synCfv (synC2nd) (.cv v)) dv_cache_0009 dv_cache_0010 p0029
  have p0031 :=
    @gImp
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0030
  have p0032 :=
    @gOlc
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWbr (.cv u) (synChwniso A) (.cv w))
  have p0033 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0031 p0032
  have p0034 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0036 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      p0034 p0001
  have p0037 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0036
  have p0038 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0037
  have p0039 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0038
  have p0044 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0037
  have p0045 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0039 p0044
  have p0046 :=
    @gHncodecmpsetstrictcutsemclndv z A (.cv u) (.cv w) dv_cache_0003 dv_cache_0011
      dv_cache_0012
  have p0047 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWb (synWbr (.cv u) (synChncodecmpset A) (.cv w))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv w))
          (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z))))))
      p0045 p0046
  exact continuation p0033 p0047

/-- Stage 5 of the certificate `gHncodecmptranscutonisondv`, deriving `p0048` through `p0052`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondvStage5 (x w v u : Var) (A : Class) (z : Var) (p0033 : _)
    (p0047 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0048 :=
    @gBiimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0047
  have p0049 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0033 p0048
  have p0050 :=
    @gExp31
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0049
  have p0051 :=
    @gCom23
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0050
  have p0052 :=
    @gImp31
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0051
  exact continuation p0052

/-- Checked nominal proof certificate identified upstream as `g_hncodecmptranscutonisondv`. -/
@[expose]
noncomputable def gHncodecmptranscutonisondv (x : Var) (w : Var) (v : Var) (u : Var)
    (A : Class) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv)
    (dv_A_x : x ∉ A.fv) (dv_u_x : u ≠ x) (dv_v_x : v ≠ x) (dv_w_x : w ≠ x) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWbr (.cv v) (synChwniso A) (.cv w)))
        (synWbr (.cv u) (synChncodecmpset A) (.cv w))) :=
  by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  refine gHncodecmptranscutonisondvStage1 x w v u A fun fresh_z_ne_x fresh_z_ne_w fresh_z_ne_v
      fresh_z_ne_u fresh_z_not_A ↦ ?_
  refine gHncodecmptranscutonisondvStage2 x w v u A dv_A_u dv_A_v dv_A_w dv_A_x dv_u_x dv_v_x dv_w_x
      z fresh_z_ne_x fresh_z_ne_w fresh_z_ne_v fresh_z_ne_u fresh_z_not_A fun dv_cache_0001
      dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007
      dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012 p0000 p0001 p0002 p0003
      p0004 ↦ ?_
  refine gHncodecmptranscutonisondvStage3 x w v u A z dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 p0000 p0002 p0003 p0004
      fun p0026 p0027 ↦ ?_
  refine gHncodecmptranscutonisondvStage4 x w v u A z dv_cache_0003 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 p0001 p0026 p0027 fun p0033 p0047 ↦ ?_
  refine gHncodecmptranscutonisondvStage5 x w v u A z p0033 p0047 fun p0052 ↦ ?_
  exact p0052


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part035`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodecmptranscutoncutndv`, deriving `fresh_z_ne_x` through
`fresh_z_not_A`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage1 (x y w v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ w } : Finset Var) ∪
          ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  have fresh_z : z ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_z :
    z ∉ proofSupport :=
    fresh_z
  have fresh_z_ne_x : z ≠ x := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))))
  have fresh_z_ne_y : z ≠ y := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))))
  have fresh_z_ne_w : z ≠ w := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))))
  have fresh_z_ne_v : z ≠ v := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_z_ne_u : z ≠ u := by
    intro h
    exact
      fresh_z
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_z_not_A : z ∉ A.fv := by
    intro h
    exact fresh_z (Finset.mem_union_right _ (h))
  exact continuation fresh_z_ne_x fresh_z_ne_y fresh_z_ne_w fresh_z_ne_v fresh_z_ne_u fresh_z_not_A

/-- Stage 2 of the certificate `gHncodecmptranscutoncutndv`, deriving `fresh_x_ne_z` through
`dv_cache_0013`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage2 (x y w v u : Var) (A : Class) (dv_A_u : u ∉ A.fv)
    (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_u_x : u ≠ x)
    (dv_u_y : u ≠ y) (dv_v_x : v ≠ x) (dv_v_y : v ≠ y) (dv_w_x : w ≠ x) (dv_w_y : w ≠ y)
    (dv_x_y : x ≠ y) (z : Var) (fresh_z_ne_x : z ≠ x) (fresh_z_ne_y : z ≠ y) (fresh_z_ne_w : z ≠ w)
    (fresh_z_ne_v : z ≠ v) (fresh_z_ne_u : z ≠ u) (fresh_z_not_A : z ∉ A.fv) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_x_ne_z : x ≠ z := Ne.symm fresh_z_ne_x
  have fresh_y_ne_z : y ≠ z := Ne.symm fresh_z_ne_y
  have fresh_w_ne_z : w ≠ z := Ne.symm fresh_z_ne_w
  have fresh_v_ne_z : v ≠ z := Ne.symm fresh_z_ne_v
  have fresh_u_ne_z : u ≠ z := Ne.symm fresh_z_ne_u
  have dv_cache_0001 : v ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0002 : w ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_w, not_false_eq_true])
  have dv_cache_0003 : z ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_z_not_A, not_false_eq_true])
  have dv_cache_0004 : v ≠ z :=
    by
    exact (show v ≠ z from (by exact fresh_v_ne_z))
  have dv_cache_0005 : w ≠ z :=
    by
    exact (show w ≠ z from (by exact fresh_w_ne_z))
  have dv_cache_0006 : x ≠ z :=
    by
    exact (show x ≠ z from (by exact fresh_x_ne_z))
  have dv_cache_0007 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0008 : u ≠ z :=
    by
    exact (show u ≠ z from (by exact fresh_u_ne_z))
  have dv_cache_0009 :
    y ∉
      ((synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, (Ne.symm dv_w_y), (Ne.symm dv_u_y),
          fresh_y_ne_z, dv_A_y, compact_fv_not_mem_empty, or_false, and_false,
          not_false_eq_true])
  have dv_cache_0010 :
    y ∉
      ((synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x)))))).fv :=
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
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_singleton, dv_A_y, (Ne.symm dv_u_y), (Ne.symm dv_v_y),
          (Ne.symm dv_w_y), (Ne.symm dv_x_y), compact_fv_not_mem_empty, or_false,
          not_false_eq_true])
  have dv_cache_0011 :
    x ∉
      ((Wff.imp (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv y)))) (synWrex z (synCfv (synC2nd) (.cv w))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z)))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_imp,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wrex,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wbr,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwniso,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton, (Ne.symm dv_w_x), (Ne.symm dv_v_x),
          dv_x_y, dv_A_x, (Ne.symm dv_u_x), fresh_x_ne_z, compact_fv_not_mem_empty,
          or_false, and_false, not_false_eq_true])
  have dv_cache_0012 :
    x ∉
      ((synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))).fv :=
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
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn, Finset.mem_union,
          Finset.mem_singleton, dv_A_x, (Ne.symm dv_u_x), (Ne.symm dv_v_x),
          (Ne.symm dv_w_x), compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0013 : z ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_u, not_false_eq_true])
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013

/-- Stage 3 of the certificate `gHncodecmptranscutoncutndv`, deriving `dv_cache_0014` through
`p0015`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage3 (x y w v u : Var) (A : Class) (z : Var)
    (fresh_z_ne_w : z ≠ w) {Result : Type} (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0014 : z ∉ ((Class.cv w)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : z ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_z_ne_w, not_false_eq_true])
  have p0000 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  have p0002 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0003 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      p0000 p0002
  have p0004 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0003
  have p0005 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0004
  have p0006 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0005
  have p0011 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0004
  have p0012 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0006 p0011
  have p0013 :=
    @gSimpr
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  have p0014 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      p0013
  have p0015 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w))) p0012 p0014
  exact continuation dv_cache_0014 p0000 p0013 p0015

/-- Stage 4 of the certificate `gHncodecmptranscutoncutndv`, deriving `p0017` through `p0028`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage4 (x y w v u : Var) (A : Class) (z : Var)
    (dv_cache_0001 : v ∉ (A).fv) (dv_cache_0002 : w ∉ (A).fv) (dv_cache_0003 : z ∉ (A).fv)
    (dv_cache_0004 : v ≠ z) (dv_cache_0005 : w ≠ z) (dv_cache_0006 : x ≠ z)
    (dv_cache_0007 : u ∉ (A).fv) (dv_cache_0008 : u ≠ z) (p0000 : _) (p0013 : _) (p0015 : _)
    {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0017 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      p0013
  have p0019 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0020 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0000 p0019
  have p0021 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      p0020
  have p0022 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v))) p0017 p0021
  have p0023 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
        (.classMem (.cv y) (synCfv (synC2nd) (.cv w))))
      (synWa (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv v))))
      p0015 p0022
  have p0024 :=
    @gHnwcutcodetransportintocutndv x y z w v A dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006
  have p0025 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa
          (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
          (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))) (synWa
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0023 p0024
  have p0026 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
          (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0000 p0025
  have p0027 :=
    @gHnwcutcodestrictextendndv x z w v u A dv_cache_0007 dv_cache_0001 dv_cache_0002
      dv_cache_0003 dv_cache_0008 dv_cache_0004 dv_cache_0005 dv_cache_0006
  have p0028 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWa (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))
            (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0026 p0027
  exact continuation p0028

/-- Stage 5 of the certificate `gHncodecmptranscutoncutndv`, deriving `p0029` through `p0044`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage5 (x y w v u : Var) (A : Class) (z : Var)
    (dv_cache_0009 : _) (dv_cache_0010 : _) (dv_cache_0011 : _) (dv_cache_0012 : _) (p0028 : _)
    {Result : Type} (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0029 :=
    @gExp32
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (.classMem (.cv y) (synCfv (synC2nd) (.cv w)))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0028
  have p0030 :=
    @gRexlimdv
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (.cv v) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y)))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      y (synCfv (synC2nd) (.cv w)) dv_cache_0009 dv_cache_0010 p0029
  have p0031 :=
    @gExp32
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv v)))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (.imp (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0030
  have p0032 :=
    @gRexlimdv
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x)))
      (.imp (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      x (synCfv (synC2nd) (.cv v)) dv_cache_0011 dv_cache_0012 p0031
  have p0033 :=
    @gImp31
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      p0032
  have p0034 :=
    @gOlc
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWbr (.cv u) (synChwniso A) (.cv w))
  have p0035 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv z))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0033 p0034
  have p0036 :=
    @gSimpl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
  have p0037 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
      p0036
  have p0038 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0037
  have p0039 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0038
  have p0040 :=
    @gSimpld
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0039
  have p0044 :=
    @gSimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0038
  exact continuation p0035 p0040 p0044

/-- Stage 6 of the certificate `gHncodecmptranscutoncutndv`, deriving `p0045` through `p0049`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndvStage6 (x y w v u : Var) (A : Class) (z : Var)
    (dv_cache_0003 : z ∉ (A).fv) (dv_cache_0013 : z ∉ ((Class.cv u)).fv)
    (dv_cache_0014 : z ∉ ((Class.cv w)).fv) (p0035 : _) (p0040 : _) (p0044 : _) {Result : Type}
    (continuation : _ → Result) :=
  show Result from by
  have p0045 :=
    @gJca
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0040 p0044
  have p0046 :=
    @gHncodecmpsetstrictcutsemclndv z A (.cv u) (.cv w) dv_cache_0003 dv_cache_0013
      dv_cache_0014
  have p0047 :=
    @gSyl
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWb (synWbr (.cv u) (synChncodecmpset A) (.cv w))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv w))
          (synWrex z (synCfv (synC2nd) (.cv w)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv z))))))
      p0045 p0046
  have p0048 :=
    @gBiimprd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      p0047
  have p0049 :=
    @gMpd
      (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv w)) (synWrex z (synCfv (synC2nd) (.cv w))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv z)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0035 p0048
  exact continuation p0049

/-- Checked nominal proof certificate identified upstream as `g_hncodecmptranscutoncutndv`. -/
@[expose]
noncomputable def gHncodecmptranscutoncutndv (x : Var) (y : Var) (w : Var) (v : Var)
    (u : Var) (A : Class) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_u_x : u ≠ x) (dv_u_y : u ≠ y)
    (dv_v_x : v ≠ x) (dv_v_y : v ≠ y) (dv_w_x : w ≠ x) (dv_w_y : w ≠ y) (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.imp (synWa (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x))))) (synWrex y (synCfv (synC2nd) (.cv w))
            (synWbr (.cv v) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv y))))) (synWbr (.cv u) (synChncodecmpset A) (.cv w))) :=
  by
  let proofSupport : Finset Var :=
    ({ x } : Finset Var) ∪ ({ y } : Finset Var) ∪ ({ w } : Finset Var) ∪
          ({ v } : Finset Var) ∪
        ({ u } : Finset Var) ∪
      A.fv
  let z : Var := freshVar proofSupport 0
  refine gHncodecmptranscutoncutndvStage1 x y w v u A fun fresh_z_ne_x fresh_z_ne_y fresh_z_ne_w
      fresh_z_ne_v fresh_z_ne_u fresh_z_not_A ↦ ?_
  refine gHncodecmptranscutoncutndvStage2 x y w v u A dv_A_u dv_A_v dv_A_w dv_A_x dv_A_y dv_u_x
      dv_u_y dv_v_x dv_v_y dv_w_x dv_w_y dv_x_y z fresh_z_ne_x fresh_z_ne_y fresh_z_ne_w
      fresh_z_ne_v fresh_z_ne_u fresh_z_not_A fun dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013 ↦ ?_
  refine gHncodecmptranscutoncutndvStage3 x y w v u A z fresh_z_ne_w fun dv_cache_0014 p0000 p0013
      p0015 ↦ ?_
  refine gHncodecmptranscutoncutndvStage4 x y w v u A z dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 p0000 p0013 p0015 fun
      p0028 ↦ ?_
  refine gHncodecmptranscutoncutndvStage5 x y w v u A z dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 p0028 fun p0035 p0040 p0044 ↦ ?_
  refine gHncodecmptranscutoncutndvStage6 x y w v u A z dv_cache_0003 dv_cache_0013 dv_cache_0014
      p0035 p0040 p0044 fun p0049 ↦ ?_
  exact p0049


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part036`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHncodecmpsettransptndv`, deriving `fresh_x_ne_w` through
`fresh_x_ne_y`. -/
@[expose]
noncomputable def gHncodecmpsettransptndvStage1 (w v u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var :=
    ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let x : Var := freshVar proofSupport 0
  let y : Var := freshVar proofSupport 1
  have fresh_x : x ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_y : y ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_x :
    x ∉ proofSupport :=
    fresh_x
  have fresh_y :
    y ∉ proofSupport :=
    fresh_y
  have fresh_x_ne_w : x ≠ w := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have fresh_x_ne_v : x ≠ v := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_x_ne_u : x ≠ u := by
    intro h
    exact
      fresh_x
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_x_not_A : x ∉ A.fv := by
    intro h
    exact fresh_x (Finset.mem_union_right _ (h))
  have fresh_y_ne_w : y ≠ w := by
    intro h
    exact
      fresh_y
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
  have fresh_y_ne_v : y ≠ v := by
    intro h
    exact
      fresh_y
        (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))))
  have fresh_y_ne_u : y ≠ u := by
    intro h
    exact
      fresh_y
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_y_not_A : y ∉ A.fv := by
    intro h
    exact fresh_y (Finset.mem_union_right _ (h))
  have fresh_x_ne_y : x ≠ y :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  exact continuation fresh_x_ne_w fresh_x_ne_v fresh_x_ne_u fresh_x_not_A fresh_y_ne_w fresh_y_ne_v
      fresh_y_ne_u fresh_y_not_A fresh_x_ne_y

/-- Stage 2 of the certificate `gHncodecmpsettransptndv`, deriving `fresh_w_ne_x` through `p0010`.
-/
@[expose]
noncomputable def gHncodecmpsettransptndvStage2 (w v u : Var) (A : Class) (dv_A_u : u ∉ A.fv)
    (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv) (x y : Var) (fresh_x_ne_w : x ≠ w)
    (fresh_x_ne_v : x ≠ v) (fresh_x_ne_u : x ≠ u) (fresh_x_not_A : x ∉ A.fv) (fresh_y_ne_w : y ≠ w)
    (fresh_y_ne_v : y ≠ v) (fresh_y_ne_u : y ≠ u) (fresh_y_not_A : y ∉ A.fv) (fresh_x_ne_y : x ≠ y)
    {Result : Type} (continuation : _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ →
    _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have fresh_w_ne_x : w ≠ x := Ne.symm fresh_x_ne_w
  have fresh_v_ne_x : v ≠ x := Ne.symm fresh_x_ne_v
  have fresh_u_ne_x : u ≠ x := Ne.symm fresh_x_ne_u
  have fresh_w_ne_y : w ≠ y := Ne.symm fresh_y_ne_w
  have fresh_v_ne_y : v ≠ y := Ne.symm fresh_y_ne_v
  have fresh_u_ne_y : u ≠ y := Ne.symm fresh_y_ne_u
  have dv_cache_0001 : x ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_x_not_A, not_false_eq_true])
  have dv_cache_0002 : x ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_x_ne_u, not_false_eq_true])
  have dv_cache_0003 : x ∉ ((Class.cv v)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : x ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_x_ne_v, not_false_eq_true])
  have dv_cache_0004 : y ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_y_not_A, not_false_eq_true])
  have dv_cache_0005 : y ∉ ((Class.cv v)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_y_ne_v, not_false_eq_true])
  have dv_cache_0006 : y ∉ ((Class.cv w)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : y ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_y_ne_w, not_false_eq_true])
  have dv_cache_0007 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0008 : v ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_v, not_false_eq_true])
  have dv_cache_0009 : w ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_w, not_false_eq_true])
  have dv_cache_0010 : u ≠ y :=
    by
    exact (show u ≠ y from (by exact fresh_u_ne_y))
  have dv_cache_0011 : v ≠ y :=
    by
    exact (show v ≠ y from (by exact fresh_v_ne_y))
  have dv_cache_0012 : w ≠ y :=
    by
    exact (show w ≠ y from (by exact fresh_w_ne_y))
  have dv_cache_0013 : u ≠ x :=
    by
    exact (show u ≠ x from (by exact fresh_u_ne_x))
  have dv_cache_0014 : v ≠ x :=
    by
    exact (show v ≠ x from (by exact fresh_v_ne_x))
  have dv_cache_0015 : w ≠ x :=
    by
    exact (show w ≠ x from (by exact fresh_w_ne_x))
  have dv_cache_0016 : x ≠ y :=
    by
    exact (show x ≠ y from (by exact fresh_x_ne_y))
  have p0000 :=
    @gSimpl
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
  have p0001 :=
    @gSimpr
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
  have p0002 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv v))
      (synWbr (.cv v) (synChncodecmpset A) (.cv w)) p0001
  have p0004 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0000
  have p0005 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0004
  have p0006 :=
    @gSimpld
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0005
  have p0010 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0005
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 p0000 p0001 p0002 p0004
      p0006 p0010

/-- Stage 3 of the certificate `gHncodecmpsettransptndv`, deriving `p0011` through `p0031`. -/
@[expose]
noncomputable def gHncodecmpsettransptndvStage3 (w v u : Var) (A : Class) (x y : Var)
    (dv_cache_0001 : x ∉ (A).fv) (dv_cache_0002 : x ∉ ((Class.cv u)).fv)
    (dv_cache_0003 : x ∉ ((Class.cv v)).fv) (dv_cache_0004 : y ∉ (A).fv)
    (dv_cache_0005 : y ∉ ((Class.cv v)).fv) (dv_cache_0006 : y ∉ ((Class.cv w)).fv) (p0000 : _)
    (p0001 : _) (p0002 : _) (p0004 : _) (p0006 : _) (p0010 : _) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  have p0011 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0006 p0010
  have p0012 :=
    @gHncodecmpsetstrictcutsemclndv x A (.cv u) (.cv v) dv_cache_0001 dv_cache_0002
      dv_cache_0003
  have p0013 :=
    @gSyl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (synWb (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv v))
          (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))))
      p0011 p0012
  have p0014 :=
    @gBiimpd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv v))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv v)) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      p0013
  have p0015 :=
    @gMpd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv v))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv v)) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      p0002 p0014
  have p0016 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWo (synWbr (.cv u) (synChwniso A) (.cv v)) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      p0000 p0015
  have p0017 :=
    @gAndi
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWbr (.cv u) (synChwniso A) (.cv v))
      (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v)) (.cv x))))
  have p0018 :=
    @gA1i
      (synWb (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWo (synWbr (.cv u) (synChwniso A) (.cv v))
            (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))))) (synWo (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
          (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      p0017
  have p0019 :=
    @gMpbid
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWo (synWbr (.cv u) (synChwniso A) (.cv v))
          (synWrex x (synCfv (synC2nd) (.cv v)) (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))))
      (synWo (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))))
      p0016 p0018
  have p0021 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv v))
      (synWbr (.cv v) (synChncodecmpset A) (.cv w)) p0001
  have p0028 :=
    @gSimprd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0004
  have p0029 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)) p0010 p0028
  have p0030 :=
    @gHncodecmpsetstrictcutsemclndv y A (.cv v) (.cv w) dv_cache_0004 dv_cache_0005
      dv_cache_0006
  have p0031 :=
    @gSyl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem (.cv v) (synChwcn A)) (.classMem (.cv w) (synChwcn A)))
      (synWb (synWbr (.cv v) (synChncodecmpset A) (.cv w))
        (synWo (synWbr (.cv v) (synChwniso A) (.cv w))
          (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv y))))))
      p0029 p0030
  exact continuation p0019 p0021 p0031

/-- Stage 4 of the certificate `gHncodecmpsettransptndv`, deriving `p0032` through `p0042`. -/
@[expose]
noncomputable def gHncodecmpsettransptndvStage4 (w v u : Var) (A : Class) (x y : Var)
    (dv_cache_0001 : x ∉ (A).fv) (dv_cache_0004 : y ∉ (A).fv) (dv_cache_0007 : u ∉ (A).fv)
    (dv_cache_0008 : v ∉ (A).fv) (dv_cache_0009 : w ∉ (A).fv) (dv_cache_0010 : u ≠ y)
    (dv_cache_0011 : v ≠ y) (dv_cache_0012 : w ≠ y) (dv_cache_0013 : u ≠ x) (dv_cache_0014 : v ≠ x)
    (dv_cache_0015 : w ≠ x) (dv_cache_0016 : x ≠ y) (p0019 : _) (p0021 : _) (p0031 : _)
    {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0032 :=
    @gBiimpd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv v) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv v) (synChwniso A) (.cv w)) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      p0031
  have p0033 :=
    @gMpd
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv v) (synChncodecmpset A) (.cv w))
      (synWo (synWbr (.cv v) (synChwniso A) (.cv w)) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      p0021 p0032
  have p0034 :=
    @gJca
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWo (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
        (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
            (synWbr (.cv u) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                (.cv x))))))
      (synWo (synWbr (.cv v) (synChwniso A) (.cv w)) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      p0019 p0033
  have p0035 :=
    @gHncodecmptransisonisondv w v u A dv_cache_0007 dv_cache_0008 dv_cache_0009
  have p0036 :=
    @gHncodecmptransisoncutndv y w v u A dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0004 dv_cache_0010 dv_cache_0011 dv_cache_0012
  have p0037 :=
    @gJaodan
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
      p0035 p0036
  have p0038 :=
    @gHncodecmptranscutonisondv x w v u A dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0001 dv_cache_0013 dv_cache_0014 dv_cache_0015
  have p0039 :=
    @gHncodecmptranscutoncutndv x y w v u A dv_cache_0007 dv_cache_0008 dv_cache_0009
      dv_cache_0001 dv_cache_0004 dv_cache_0013 dv_cache_0010 dv_cache_0014 dv_cache_0011
      dv_cache_0015 dv_cache_0012 dv_cache_0016
  have p0040 :=
    @gJaodan
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      (synWbr (.cv v) (synChwniso A) (.cv w))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w)) (.cv y))))
      p0038 p0039
  have p0041 :=
    @gJaoian
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
      (synWo (synWbr (.cv v) (synChwniso A) (.cv w)) (synWrex y (synCfv (synC2nd) (.cv w))
          (synWbr (.cv v) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
              (.cv y)))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
              (.cv x)))))
      p0037 p0040
  have p0042 :=
    @gSyl
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (synWo (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWbr (.cv u) (synChwniso A) (.cv v)))
          (synWa (synWa (.classMem A (synCvv)) (synWa
                (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
                (.classMem (.cv w) (synChwcn A)))) (synWrex x (synCfv (synC2nd) (.cv v))
              (synWbr (.cv u) (synChwniso A)
                (synChnwcutcode (synCfv (synC1st) (.cv v)) (synCfv (synC2nd) (.cv v))
                  (.cv x)))))) (synWo (synWbr (.cv v) (synChwniso A) (.cv w))
          (synWrex y (synCfv (synC2nd) (.cv w)) (synWbr (.cv v) (synChwniso A)
              (synChnwcutcode (synCfv (synC1st) (.cv w)) (synCfv (synC2nd) (.cv w))
                (.cv y))))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0034 p0041
  exact continuation p0042

/-- Checked nominal proof certificate identified upstream as `g_hncodecmpsettransptndv`. -/
@[expose]
noncomputable def gHncodecmpsettransptndv (w : Var) (v : Var) (u : Var) (A : Class)
    (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_w : w ∉ A.fv) :
    Nominal.NPrf
      (.imp (synWa (synWa (.classMem A (synCvv)) (synWa
              (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
              (.classMem (.cv w) (synChwcn A))))
          (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
            (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
        (synWbr (.cv u) (synChncodecmpset A) (.cv w))) :=
  by
  let proofSupport : Finset Var :=
    ({ w } : Finset Var) ∪ ({ v } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let x : Var := freshVar proofSupport 0
  let y : Var := freshVar proofSupport 1
  refine gHncodecmpsettransptndvStage1 w v u A fun fresh_x_ne_w fresh_x_ne_v fresh_x_ne_u
      fresh_x_not_A fresh_y_ne_w fresh_y_ne_v fresh_y_ne_u fresh_y_not_A fresh_x_ne_y ↦ ?_
  refine gHncodecmpsettransptndvStage2 w v u A dv_A_u dv_A_v dv_A_w x y fresh_x_ne_w fresh_x_ne_v
      fresh_x_ne_u fresh_x_not_A fresh_y_ne_w fresh_y_ne_v fresh_y_ne_u fresh_y_not_A fresh_x_ne_y
      fun dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005 dv_cache_0006
      dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012
      dv_cache_0013 dv_cache_0014 dv_cache_0015 dv_cache_0016 p0000 p0001 p0002 p0004 p0006
      p0010 ↦ ?_
  refine gHncodecmpsettransptndvStage3 w v u A x y dv_cache_0001 dv_cache_0002 dv_cache_0003
      dv_cache_0004 dv_cache_0005 dv_cache_0006 p0000 p0001 p0002 p0004 p0006 p0010 fun p0019 p0021
      p0031 ↦ ?_
  refine gHncodecmpsettransptndvStage4 w v u A x y dv_cache_0001 dv_cache_0004 dv_cache_0007
      dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013
      dv_cache_0014 dv_cache_0015 dv_cache_0016 p0019 p0021 p0031 fun p0042 ↦ ?_
  exact p0042

/-- Stage 1 of the certificate `gHncodecmpsettransndv`, deriving `fresh_u_not_A` through
`fresh_v_ne_w`. -/
@[expose]
noncomputable def gHncodecmpsettransndvStage1 (A : Class) {Result : Type}
    (continuation : _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var := A.fv
  let u : Var := freshVar proofSupport 0
  let v : Var := freshVar proofSupport 1
  let w : Var := freshVar proofSupport 2
  have fresh_u : u ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_v : v ∉ proofSupport :=
    by
    change freshVar proofSupport 1 ∉ proofSupport
    exact freshVar_not_mem proofSupport 1
  have fresh_w : w ∉ proofSupport :=
    by
    change freshVar proofSupport 2 ∉ proofSupport
    exact freshVar_not_mem proofSupport 2
  have fresh_u :
    u ∉ proofSupport :=
    fresh_u
  have fresh_v :
    v ∉ proofSupport :=
    fresh_v
  have fresh_w :
    w ∉ proofSupport :=
    fresh_w
  have fresh_u_not_A : u ∉ A.fv := by
    intro h
    exact fresh_u (h)
  have fresh_v_not_A : v ∉ A.fv := by
    intro h
    exact fresh_v (h)
  have fresh_w_not_A : w ∉ A.fv := by
    intro h
    exact fresh_w (h)
  have fresh_u_ne_v : u ≠ v :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 1
    exact freshVar_injective proofSupport (i := 0) (j := 1) (by decide)
  have fresh_u_ne_w : u ≠ w :=
    by
    change freshVar proofSupport 0 ≠ freshVar proofSupport 2
    exact freshVar_injective proofSupport (i := 0) (j := 2) (by decide)
  have fresh_v_ne_w : v ≠ w :=
    by
    change freshVar proofSupport 1 ≠ freshVar proofSupport 2
    exact freshVar_injective proofSupport (i := 1) (j := 2) (by decide)
  exact continuation fresh_u_not_A fresh_v_not_A fresh_w_not_A fresh_u_ne_v fresh_u_ne_w
      fresh_v_ne_w

/-- Stage 2 of the certificate `gHncodecmpsettransndv`, deriving `dv_cache_0001` through `p0007`. -/
@[expose]
noncomputable def gHncodecmpsettransndvStage2 (A : Class) (u v w : Var) (fresh_u_not_A : u ∉ A.fv)
    (fresh_v_not_A : v ∉ A.fv) (fresh_w_not_A : w ∉ A.fv) (fresh_u_ne_v : u ≠ v)
    (fresh_u_ne_w : u ≠ w) (fresh_v_ne_w : v ≠ w) {Result : Type} (continuation : _ → _ → _ → _ → _
    → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0001 : u ∉ (A).fv := by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_u_not_A, not_false_eq_true])
  have dv_cache_0002 : v ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_v_not_A, not_false_eq_true])
  have dv_cache_0003 : w ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_w_not_A, not_false_eq_true])
  have dv_cache_0004 : u ∉ ((synChwcn A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          fresh_u_not_A, not_false_eq_true])
  have dv_cache_0005 : v ∉ ((synChwcn A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          fresh_v_not_A, not_false_eq_true])
  have dv_cache_0006 : w ∉ ((synChwcn A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          fresh_w_not_A, not_false_eq_true])
  have dv_cache_0007 : u ∉ ((synChncodecmpset A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          fresh_u_not_A, not_false_eq_true])
  have dv_cache_0008 : v ∉ ((synChncodecmpset A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          fresh_v_not_A, not_false_eq_true])
  have dv_cache_0009 : w ∉ ((synChncodecmpset A)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chncodecmpset,
          fresh_w_not_A, not_false_eq_true])
  have dv_cache_0010 : u ∉ ((Wff.classMem A (synCvv))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv, Finset.mem_union,
          fresh_u_not_A, compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0011 : v ∉ ((Wff.classMem A (synCvv))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : v ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv, Finset.mem_union,
          fresh_v_not_A, compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0012 : w ∉ ((Wff.classMem A (synCvv))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : w ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cvv, Finset.mem_union,
          fresh_w_not_A, compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0013 : u ≠ v :=
    by
    exact (show u ≠ v from (by exact fresh_u_ne_v))
  have dv_cache_0014 : u ≠ w :=
    by
    exact (show u ≠ w from (by exact fresh_u_ne_w))
  have dv_cache_0015 : v ≠ w :=
    by
    exact (show v ≠ w from (by exact fresh_v_ne_w))
  have p0000 := @gHncodecmpsetexg A
  have p0001 := @gHwcnexg A
  have p0002 :=
    @gSimp1 (.classMem A (synCvv))
      (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
        (.classMem (.cv w) (synChwcn A)))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
  have p0003 :=
    @gSimp2 (.classMem A (synCvv))
      (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
        (.classMem (.cv w) (synChwcn A)))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
  have p0004 :=
    @gSimp1d
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
      (.classMem (.cv w) (synChwcn A)) p0003
  have p0006 :=
    @gSimp2d
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
      (.classMem (.cv w) (synChwcn A)) p0003
  have p0007 :=
    @gJca
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)) p0004 p0006
  exact continuation dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004 dv_cache_0005
      dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010 dv_cache_0011
      dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0000 p0001 p0002 p0003 p0007

/-- Stage 3 of the certificate `gHncodecmpsettransndv`, deriving `p0009` through `p0016`. -/
@[expose]
noncomputable def gHncodecmpsettransndvStage3 (A : Class) (u v w : Var) (dv_cache_0001 : u ∉ (A).fv)
    (dv_cache_0002 : v ∉ (A).fv) (dv_cache_0003 : w ∉ (A).fv)
    (dv_cache_0004 : u ∉ ((synChwcn A)).fv) (dv_cache_0005 : v ∉ ((synChwcn A)).fv)
    (dv_cache_0006 : w ∉ ((synChwcn A)).fv) (dv_cache_0007 : u ∉ ((synChncodecmpset A)).fv)
    (dv_cache_0008 : v ∉ ((synChncodecmpset A)).fv) (dv_cache_0009 : w ∉ ((synChncodecmpset A)).fv)
    (dv_cache_0010 : u ∉ ((Wff.classMem A (synCvv))).fv)
    (dv_cache_0011 : v ∉ ((Wff.classMem A (synCvv))).fv)
    (dv_cache_0012 : w ∉ ((Wff.classMem A (synCvv))).fv) (dv_cache_0013 : u ≠ v)
    (dv_cache_0014 : u ≠ w) (dv_cache_0015 : v ≠ w) (p0000 : _) (p0001 : _) (p0002 : _) (p0003 : _)
    (p0007 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0009 :=
    @gSimp3d
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
      (.classMem (.cv w) (synChwcn A)) p0003
  have p0010 :=
    @gJca
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
      (.classMem (.cv w) (synChwcn A)) p0007 p0009
  have p0011 :=
    @gJca
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (.classMem A (synCvv))
      (synWa (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
        (.classMem (.cv w) (synChwcn A)))
      p0002 p0010
  have p0012 :=
    @gSimp3 (.classMem A (synCvv))
      (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
        (.classMem (.cv w) (synChwcn A)))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
  have p0013 :=
    @gJca
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (.classMem A (synCvv)) (synWa
          (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
          (.classMem (.cv w) (synChwcn A))))
      (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
        (synWbr (.cv v) (synChncodecmpset A) (.cv w)))
      p0011 p0012
  have p0014 :=
    @gHncodecmpsettransptndv w v u A dv_cache_0001 dv_cache_0002 dv_cache_0003
  have p0015 :=
    @gSyl
      (synW3a (.classMem A (synCvv))
        (synW3a (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A))
          (.classMem (.cv w) (synChwcn A)))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWa (synWa (.classMem A (synCvv)) (synWa
            (synWa (.classMem (.cv u) (synChwcn A)) (.classMem (.cv v) (synChwcn A)))
            (.classMem (.cv w) (synChwcn A))))
        (synWa (synWbr (.cv u) (synChncodecmpset A) (.cv v))
          (synWbr (.cv v) (synChncodecmpset A) (.cv w))))
      (synWbr (.cv u) (synChncodecmpset A) (.cv w)) p0013 p0014
  have p0016 :=
    @gTrrd (.classMem A (synCvv)) u v w (synChwcn A) (synChncodecmpset A) (synCvv)
      (synCvv) dv_cache_0004 dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008
      dv_cache_0009 dv_cache_0010 dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014
      dv_cache_0015 p0000 p0001 p0015
  exact continuation p0016

/-- Checked nominal proof certificate identified upstream as `g_hncodecmpsettransndv`. -/
@[expose]
noncomputable def gHncodecmpsettransndv (A : Class) :
    Nominal.NPrf
      (.imp (.classMem A (synCvv))
        (synWbr (synChncodecmpset A) (synCtrans) (synChwcn A))) :=
  by
  let proofSupport : Finset Var := A.fv
  let u : Var := freshVar proofSupport 0
  let v : Var := freshVar proofSupport 1
  let w : Var := freshVar proofSupport 2
  refine gHncodecmpsettransndvStage1 A fun fresh_u_not_A fresh_v_not_A fresh_w_not_A fresh_u_ne_v
      fresh_u_ne_w fresh_v_ne_w ↦ ?_
  refine gHncodecmpsettransndvStage2 A u v w fresh_u_not_A fresh_v_not_A fresh_w_not_A fresh_u_ne_v
      fresh_u_ne_w fresh_v_ne_w fun dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0000 p0001 p0002 p0003
      p0007 ↦ ?_
  refine gHncodecmpsettransndvStage3 A u v w dv_cache_0001 dv_cache_0002 dv_cache_0003 dv_cache_0004
      dv_cache_0005 dv_cache_0006 dv_cache_0007 dv_cache_0008 dv_cache_0009 dv_cache_0010
      dv_cache_0011 dv_cache_0012 dv_cache_0013 dv_cache_0014 dv_cache_0015 p0000 p0001 p0002 p0003
      p0007 fun p0016 ↦ ?_
  exact p0016


end NFChoice.DirectNominalPrf.WPPReplay

end

/-! Certificates from `NominalWPPReplayChunk017Compact001Part037`. -/


section

namespace NFChoice.DirectNominalPrf.WPPReplay

open scoped Fol
open NFChoice.Foundation
open NFChoice.SemanticCore
open NFChoice.ReplaySupport
open NFChoice.Compiler.CompactSourceSyntax

/-- Stage 1 of the certificate `gHnwcutcodeselfnoisondv`, deriving `fresh_h_ne_x` through
`fresh_h_not_A`. -/
@[expose]
noncomputable def gHnwcutcodeselfnoisondvStage1 (x u : Var) (A : Class) {Result : Type}
    (continuation : _ → _ → _ → Result) :=
  show Result from by
  let proofSupport : Finset Var := ({ x } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let h : Var := freshVar proofSupport 0
  have fresh_h : h ∉ proofSupport :=
    by
    change freshVar proofSupport 0 ∉ proofSupport
    exact freshVar_not_mem proofSupport 0
  have fresh_h :
    h ∉ proofSupport :=
    fresh_h
  have fresh_h_ne_x : h ≠ x := by
    intro h
    exact
      fresh_h
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))
  have fresh_h_ne_u : h ≠ u := by
    intro h
    exact
      fresh_h
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
  have fresh_h_not_A : h ∉ A.fv := by
    intro h
    exact fresh_h (Finset.mem_union_right _ (h))
  exact continuation fresh_h_ne_x fresh_h_ne_u fresh_h_not_A

/-- Stage 2 of the certificate `gHnwcutcodeselfnoisondv`, deriving `dv_cache_0001` through `p0016`.
-/
@[expose]
noncomputable def gHnwcutcodeselfnoisondvStage2 (x u : Var) (A : Class) (dv_A_u : u ∉ A.fv)
    (h : Var) (fresh_h_ne_x : h ≠ x) (fresh_h_ne_u : h ≠ u) (fresh_h_not_A : h ∉ A.fv)
    {Result : Type} (continuation : _ → _ → _ → _ → Result) :=
  show Result from by
  have dv_cache_0001 :
    h ∉
      ((synWa (.classMem (.cv u) (synChwcn A))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : h ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_wa,
          NFChoice.Compiler.CoreFVSimp.fv_wff_classMem,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chwcn,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd, Finset.mem_union,
          Finset.mem_singleton, fresh_h_ne_u, fresh_h_not_A, fresh_h_ne_x,
          compact_fv_not_mem_empty, or_false, not_false_eq_true])
  have dv_cache_0002 : u ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : u ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [dv_A_u, not_false_eq_true])
  have dv_cache_0003 : h ∉ (A).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : h ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [fresh_h_not_A, not_false_eq_true])
  have dv_cache_0004 : h ∉ ((Class.cv u)).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : h ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.CoreFVSimp.fv_class_cv, Finset.mem_singleton,
          fresh_h_ne_u, not_false_eq_true])
  have dv_cache_0005 :
    h ∉
      ((synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv x))).fv :=
    by
    exact
      (by
        have compact_fv_not_mem_empty : h ∉ (∅ : Finset Var) :=
          by
          intro hmem
          cases hmem
        simp only [NFChoice.Compiler.WPPCompactSyntaxFVExplicit.fv_syn_chnwcutcode,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_cfv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c1st,
          NFChoice.Compiler.CoreFVSimp.fv_class_cv,
          NFChoice.Compiler.CompactSyntaxFVExplicit.fv_syn_c2nd, Finset.mem_union,
          Finset.mem_singleton, fresh_h_ne_x, fresh_h_ne_u, compact_fv_not_mem_empty,
          or_false, not_false_eq_true])
  have p0000 :=
    @gSimpl (.classMem (.cv u) (synChwcn A))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv u)))
  have p0001 := @gHwcnweclndv A (.cv u)
  have p0002 :=
    @gSyl
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classMem (.cv u) (synChwcn A))
      (synWbr (synCfv (synC1st) (.cv u)) (synCwe) (synCfv (synC2nd) (.cv u))) p0000
      p0001
  have p0003 :=
    @gSimpr (.classMem (.cv u) (synChwcn A))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv u)))
  have p0004 :=
    @gJca
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWbr (synCfv (synC1st) (.cv u)) (synCwe) (synCfv (synC2nd) (.cv u)))
      (.classMem (.cv x) (synCfv (synC2nd) (.cv u))) p0002 p0003
  have p0005 := @gVex h
  have p0006 :=
    @gA1i (.classMem (.cv h) (synCvv))
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      p0005
  have p0007 :=
    @gJca
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWa (synWbr (synCfv (synC1st) (.cv u)) (synCwe) (synCfv (synC2nd) (.cv u)))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classMem (.cv h) (synCvv)) p0004 p0006
  have p0008 :=
    @gStrictsegnoiso x (synCfv (synC2nd) (.cv u)) (synCfv (synC1st) (.cv u)) (.cv h)
  have p0009 :=
    @gSyl
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWa (synWa
          (synWbr (synCfv (synC1st) (.cv u)) (synCwe) (synCfv (synC2nd) (.cv u)))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv u)))) (.classMem (.cv h) (synCvv)))
      (.neg (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCin (synCfv (synC1st) (.cv u))
            (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
          (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      p0007 p0008
  have p0010 :=
    @gNexdv
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCin (synCfv (synC1st) (.cv u))
          (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      h dv_cache_0001 p0009
  have p0012 := @gHnwcutcodeambientndv x u A dv_cache_0002
  have p0013 :=
    @gJca
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classMem (.cv u) (synChwcn A))
      (.classMem (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
          (.cv x)) (synChwcn A))
      p0000 p0012
  have p0014 :=
    @gHwnisodirectisobclndv A (.cv u)
      (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x))
      h dv_cache_0003 dv_cache_0004 dv_cache_0005
  have p0015 :=
    @gSyl
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWa (.classMem (.cv u) (synChwcn A)) (.classMem
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x))
          (synChwcn A)))
      (synWb (synWbr (.cv u) (synChwniso A)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synWex h (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv x))) (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
              (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
                (.cv x))))))
      p0013 p0014
  have p0016 := @gHnwcutcodepartsndv x u A dv_cache_0002
  exact continuation dv_cache_0001 p0010 p0015 p0016

/-- Stage 3 of the certificate `gHnwcutcodeselfnoisondv`, deriving `p0017` through `p0026`. -/
@[expose]
noncomputable def gHnwcutcodeselfnoisondvStage3 (x u : Var) (A : Class) (h : Var)
    (dv_cache_0001 : _) (p0015 : _) (p0016 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0017 :=
    @gSimpld
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classEq (synCfv (synC1st)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))))
      (.classEq (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      p0016
  have p0018 :=
    @gIsoeq3 (synCfv (synC2nd) (.cv u))
      (synCfv (synC2nd)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synCfv (synC1st) (.cv u))
      (synCfv (synC1st)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      (.cv h)
  have p0019 :=
    @gSyl
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classEq (synCfv (synC1st)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))))
      (synWb (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
          (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv x)))) (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv x)))))
      p0017 p0018
  have p0021 :=
    @gSimprd
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classEq (synCfv (synC1st)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))))
      (.classEq (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      p0016
  have p0022 :=
    @gIsoeq5 (synCfv (synC2nd) (.cv u))
      (synCfv (synC2nd)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synCin (synCfv (synC2nd) (.cv u))
        (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
          (synCsn (.cv x))))
      (synCfv (synC1st) (.cv u))
      (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      (.cv h)
  have p0023 :=
    @gSyl
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (.classEq (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      (synWb (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv x)))) (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
          (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      p0021 p0022
  have p0024 :=
    @gBitrd
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCin (synCfv (synC1st) (.cv u))
          (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCin (synCfv (synC1st) (.cv u))
          (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      p0019 p0023
  have p0025 :=
    @gExbidv
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
        (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
          (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x))))
      (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCin (synCfv (synC1st) (.cv u))
          (synCxp (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
              (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
        (synCin (synCfv (synC2nd) (.cv u))
          (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
            (synCsn (.cv x)))))
      h dv_cache_0001 p0024
  have p0026 :=
    @gBitrd
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synWex h (synWiso (.cv h) (synCfv (synC1st) (.cv u)) (synCfv (synC1st)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
          (synCfv (synC2nd) (.cv u)) (synCfv (synC2nd)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv x)))))
      (synWex h (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
          (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      p0015 p0025
  exact continuation p0026

/-- Stage 4 of the certificate `gHnwcutcodeselfnoisondv`, deriving `p0027` through `p0028`. -/
@[expose]
noncomputable def gHnwcutcodeselfnoisondvStage4 (x u : Var) (A : Class) (h : Var) (p0010 : _)
    (p0026 : _) {Result : Type} (continuation : _ → Result) :=
  show Result from by
  have p0027 :=
    @gBiimpd
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synWex h (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
          (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      p0026
  have p0028 :=
    @gMtod
      (synWa (.classMem (.cv u) (synChwcn A))
        (.classMem (.cv x) (synCfv (synC2nd) (.cv u))))
      (synWbr (.cv u) (synChwniso A)
        (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u)) (.cv x)))
      (synWex h (synWiso (.cv h) (synCfv (synC1st) (.cv u))
          (synCin (synCfv (synC1st) (.cv u)) (synCxp (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))) (synCin (synCfv (synC2nd) (.cv u))
                (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
                  (synCsn (.cv x)))))) (synCfv (synC2nd) (.cv u))
          (synCin (synCfv (synC2nd) (.cv u))
            (synCima (synCcnv (synCdif (synCfv (synC1st) (.cv u)) (synCid)))
              (synCsn (.cv x))))))
      p0010 p0027
  exact continuation p0028

/-- Checked nominal proof certificate identified upstream as `g_hnwcutcodeselfnoisondv`. -/
@[expose]
noncomputable def gHnwcutcodeselfnoisondv (x : Var) (u : Var) (A : Class)
    (dv_A_u : u ∉ A.fv) :
    Nominal.NPrf
      (.imp (synWa (.classMem (.cv u) (synChwcn A))
          (.classMem (.cv x) (synCfv (synC2nd) (.cv u)))) (.neg
          (synWbr (.cv u) (synChwniso A)
            (synChnwcutcode (synCfv (synC1st) (.cv u)) (synCfv (synC2nd) (.cv u))
              (.cv x))))) :=
  by
  let proofSupport : Finset Var := ({ x } : Finset Var) ∪ ({ u } : Finset Var) ∪ A.fv
  let h : Var := freshVar proofSupport 0
  refine gHnwcutcodeselfnoisondvStage1 x u A fun fresh_h_ne_x fresh_h_ne_u fresh_h_not_A ↦ ?_
  refine gHnwcutcodeselfnoisondvStage2 x u A dv_A_u h fresh_h_ne_x fresh_h_ne_u fresh_h_not_A fun
      dv_cache_0001 p0010 p0015 p0016 ↦ ?_
  refine gHnwcutcodeselfnoisondvStage3 x u A h dv_cache_0001 p0015 p0016 fun p0026 ↦ ?_
  refine gHnwcutcodeselfnoisondvStage4 x u A h p0010 p0026 fun p0028 ↦ ?_
  exact p0028


end NFChoice.DirectNominalPrf.WPPReplay

end
