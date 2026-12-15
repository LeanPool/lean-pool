/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkIndependentColumnsAuxMain

/-!
# Independence of the links of spaced columns (part (b) of `phasesLocality`)

Source: Part V, Section 5 ("Whole columns with indices in one residue class of sufficiently large
fixed spacing have independent input records. The spacing
depends on the support width and is independent of `q_s`. … All inputs to a column lie in a
deterministic strip of bounded longitudinal width. Spatial independence gives
the last assertion"), Part V, Section 7 (separate private arrays for the roads of a grid), Part V,
Section 8.1. There is a spacing `S₀` (fixed before the geometry and `q_s`; the support is the square
of radius `R₀` in `(u, y)`
coordinates, `R₀` independent of `s` because the gauge windows have radius `40` in `(A,B)`
coordinates and the road locality is radius `10`) such that for `s = 8000/q_s`, `n` large and
divisible
enough, phase `aσ`, row `k` and any offset `r`, the links `X_{r + S₀ t, k}`, `t ∈ ℤ`, are mutually
independent. Proof: the link of column `j` depends only on the inputs located in the
square `{|u - jd| ≤ R₀, |y - kσ| ≤ R₀}` (the content of `link_locality`, which has `R₀` before `q_s`
but is stated only for geometries in the
initial direction neighborhoods (`δ₀`, `NearFaceEndpoints`) while this statement, like
`phasesLocality`, holds for every
geometry with `S₀` before the geometry, so `link_locality` cannot be cited; here it is reproved from
`windowQuantities_local`, `copyWindow_local` and the locality of the
physical band), these squares are pairwise disjoint when `S₀ d > 2R₀`, and `worldLaw_indep_disjoint`
gives the independence. Used by `phasesLocality`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Links of columns in a residue class of fixed spacing are independent (Part V, Section 5). -/
theorem link_independent_columns
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ S₀ : ℕ+, ∀ (g : RoadGeometry f) (q_s : ℕ), q_s % 8000 = 1 → (g.s : ℝ) = 8000 / (q_s : ℝ) →
      ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n,
        letI := worldMeasurableSpace π.U (Bool × ℤ)
        ∀ a k r : ℤ, 0 ≤ a → a < (q_s : ℤ) →
          iIndepFun (fun (t : ℤ) (x : World π.U (Bool × ℤ)) =>
            link π ((a : ℝ) * rowSpacing g) (r + (S₀ : ℤ) * t) k x) (worldLaw P π.U (Bool × ℤ)) :=
              by
  exact LinkIndependentColumnsAux.link_independent_columns_main P F hPF p hp hMoment hAtom μ hμ f

end AhlbergHoffman.Strict.Improvement
