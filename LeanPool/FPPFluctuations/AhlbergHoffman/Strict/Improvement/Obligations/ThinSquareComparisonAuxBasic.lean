/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Helper lemmas for `thin_square_comparison`: the collection functional

The collection functional `collect S c x L y` is the largest sum of a field `y` over the admissible
lists in the square of
radius `L` about `x` (Part V, (6.4)). It is a measurable function of the field, so its expectation
depends only on the law of the
field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ThinSquareComparisonAux

/-- The largest sum of the field `y` over lists of sites with index increments `≥ 2` in both
coordinates, inside the
coordinate square of radius `L` about `x`, for the sites `c + S k`. -/
noncomputable def collect (S : ℝ) (c x : Fin 2 → ℝ) (L : ℝ) (y : ℤ × ℤ → ℝ≥0) : ℝ≥0∞ :=
  ⨆ (l : List (ℤ × ℤ))
    (_ : l.Pairwise (fun u v => 2 ≤ v.1 - u.1 ∧ 2 ≤ v.2 - u.2) ∧
      ∀ k ∈ l, |c 0 + S * (k.1 : ℝ) - x 0| ≤ L ∧ |c 1 + S * (k.2 : ℝ) - x 1| ≤ L),
    (l.map fun k => (y k : ℝ≥0∞)).sum

/-- The sum of a field over a fixed list is a measurable function of the field. -/
theorem measurable_listSum (l : List (ℤ × ℤ)) :
    Measurable fun y : ℤ × ℤ → ℝ≥0 => (l.map fun k => (y k : ℝ≥0∞)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((measurable_pi_apply a).coe_nnreal_ennreal).add ih

/-- The collection functional is measurable. -/
theorem measurable_collect (S : ℝ) (c x : Fin 2 → ℝ) (L : ℝ) : Measurable (collect S c x L) := by
  unfold collect
  refine Measurable.iSup fun l => ?_
  exact Measurable.iSup_Prop _ (measurable_listSum l)

/-- The expectation of the collection functional depends only on the law of the field. -/
theorem lintegral_collect_eq (S : ℝ) (c x : Fin 2 → ℝ) (L : ℝ)
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    (Y : ℤ × ℤ → Ω → ℝ≥0) (Y' : ℤ × ℤ → Ω' → ℝ≥0) (hY : ∀ k, Measurable (Y k))
    (hY' : ∀ k, Measurable (Y' k))
    (hlaw : P'.map (fun ω' t => Y' t ω') = P.map (fun ω t => Y t ω)) :
    ∫⁻ ω', collect S c x L (fun t => Y' t ω') ∂P' = ∫⁻ ω, collect S c x L (fun t => Y t ω) ∂P := by
  have h1 : Measurable fun ω t => Y t ω := measurable_pi_iff.2 hY
  have h1' : Measurable fun ω' t => Y' t ω' := measurable_pi_iff.2 hY'
  have h2 := measurable_collect S c x L
  rw [← lintegral_map h2 h1', hlaw, lintegral_map h2 h1]

end AhlbergHoffman.Strict.Improvement.ThinSquareComparisonAux
