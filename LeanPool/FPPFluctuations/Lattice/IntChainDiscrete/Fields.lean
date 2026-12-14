/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCells.Strip
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights

/-! Independence of the full countable deficit fields of strips with disjoint interiors. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem int_iIndepFun_strip_deficit_fields
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w)
    (k : ℕ) (a N : Fin k → ℤ) (hN : ∀ j, a j + 2 ≤ N j)
    (hdisj : Pairwise fun i j => N i ≤ a j ∨ N j ≤ a i) :
    iIndepFun (fun j ω (i : ℤ) =>
      intStripDeficit μ t b q w c hq hw (a j) (N j) i (hN j) ω) P := by
  let G (j : Fin k) (T : Vertex 1 × Vertex 1 → ℝ≥0∞) (i : ℤ) :=
    max 1 (⨆ (u : ℤ) (_ : intSpace t w hw (a j) u ∈ Icc (i : ℝ) (i + 1)) (v : ℤ),
      ENNReal.ofReal
        (c * |intSpace t w hw (N j) v - intSpace t w hw (a j) u| -
          ((T (vtx (a j) u, vtx (N j) v)).toReal -
            scLinear μ t b (vtx (N j) v - vtx (a j) u)) / q))
  have hm (j : Fin k) : Measurable (G j) := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine measurable_const.max (Measurable.iSup fun u => Measurable.iSup fun _ =>
      Measurable.iSup fun v => Measurable.ennreal_ofReal ?_)
    exact measurable_const.sub (((measurable_pi_apply
      (vtx (a j) u, vtx (N j) v)).ennreal_toReal.sub measurable_const).div_const _)
  exact (iIndepFun_stripTime F P hP a N hdisj).comp G hm

end FPPLattice
