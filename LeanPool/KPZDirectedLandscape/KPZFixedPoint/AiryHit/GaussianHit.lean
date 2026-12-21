/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.AiryVertical
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# First-hit slices on the frozen Gaussian grid

The sampled height is a finite linear combination of the independent
increments, so it has exponential moments of either sign. A first hit
includes the weak barrier inequality even at distance zero.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
/-- The first-hit predicate of the frozen integrand on the product of height and grid. -/
def mqrHitAt (h : FiniteWedge) (left : Bool) (i : h.sites) (z : ℝ)
    (w : h.sites → ℝ) : Prop :=
  0 ≤ sideDistance left i ∧ z + gridBrownian h.sites w i ≤ h.height i ∧
    ∀ j : h.sites, 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
      h.height j < z + gridBrownian h.sites w j

open Classical in
theorem mqrHittingAiryIntegrand_if (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v : ℝ) (i : h.sites) (w : h.sites → ℝ) :
    hittingAiryIntegrand h left r x z v i w =
      if mqrHitAt h left i z w then
        airyKernel r (x - sideDistance left i) (z + gridBrownian h.sites w i) v
      else 0 := by
  unfold hittingAiryIntegrand mqrHitAt
  dsimp only
  split_ifs <;> rfl

open Classical in
theorem measurable_mqrGridBrownian (J : Finset ℝ) (i : J) :
    Measurable (fun w => gridBrownian J w i) := by
  unfold gridBrownian
  apply Finset.measurable_sum
  intro j _
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

open Classical in
/-- The Brownian height at the anchor is deterministic on the whole grid. -/
theorem mqrGridBrownian_zero (J : Finset ℝ) (w : J → ℝ) (i : J) (hi : i.val = 0) :
    gridBrownian J w i = 0 := by
  simp [gridBrownian, hi]

open Classical in
instance mqrGridGaussian_probability (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
private noncomputable def mqrGridMomentFactor (J : Finset ℝ) (i : J) (b : ℝ)
    (j : J) (s : ℝ) : ℝ :=
  if 0 < (i : ℝ) * j ∧ |(j : ℝ)| ≤ |(i : ℝ)| then Real.exp (b * s) else 1

open Classical in
private theorem mqrGridMoment_eq_prod (J : Finset ℝ) (i : J) (b : ℝ) (w : J → ℝ) :
    Real.exp (b * gridBrownian J w i) = ∏ j, mqrGridMomentFactor J i b j (w j) := by
  rw [gridBrownian, Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  unfold mqrGridMomentFactor
  split_ifs <;> simp

open Classical in
/-- Gaussian exponential moments on the original increment carrier, for arbitrary real weight. -/
theorem integrable_mqrGridMoment (J : Finset ℝ) (i : J) (b : ℝ) :
    Integrable (fun w => Real.exp (b * gridBrownian J w i)) (gridGaussian J) := by
  simp only [mqrGridMoment_eq_prod, gridGaussian]
  apply Integrable.fintype_prod
  intro j
  unfold mqrGridMomentFactor
  split_ifs
  · exact integrable_exp_mul_gaussianReal b
  · exact integrable_const _

open Classical in
/-- A positive vertical line can be chosen for any quadratic coefficient. -/
theorem exists_mqrAiryPositiveLine (r : TASEP.Positive) (x : ℝ) :
    ∃ d : ℝ, 0 < d ∧ 0 < r.val * d + x := by
  have hr := r.property
  refine ⟨(|x| + 1) / r.val, div_pos (by positivity) hr, ?_⟩
  rw [mul_div_cancel₀ _ hr.ne']
  linarith [neg_le_abs x]

open Classical in
private theorem measurableSet_mqrHitAt (h : FiniteWedge) (left : Bool) (i : h.sites) :
    MeasurableSet {p : ℝ × (h.sites → ℝ) | mqrHitAt h left i p.1 p.2} := by
  let X (j : h.sites) (p : ℝ × (h.sites → ℝ)) := p.1 + gridBrownian h.sites p.2 j
  have hX (j : h.sites) : Measurable (X j) :=
    measurable_fst.add ((measurable_mqrGridBrownian h.sites j).comp measurable_snd)
  let A (j : h.sites) : Set (ℝ × (h.sites → ℝ)) :=
    {p | 0 ≤ sideDistance left j → sideDistance left j < sideDistance left i →
      h.height j < X j p}
  have hA (j : h.sites) : MeasurableSet (A j) := by
    by_cases hj : 0 ≤ sideDistance left j ∧ sideDistance left j < sideDistance left i
    · convert measurableSet_lt (measurable_const (a := h.height j)) (hX j) using 1
      ext p
      simp [A, hj.1, hj.2]
    · have he : A j = univ := by
        ext p
        simp only [A, mem_ofPred_eq, mem_univ, iff_true]
        exact fun h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
      exact he ▸ MeasurableSet.univ
  have he : {p : ℝ × (h.sites → ℝ) | mqrHitAt h left i p.1 p.2} =
      {p | 0 ≤ sideDistance left i} ∩ ({p | X i p ≤ h.height i} ∩ ⋂ j, A j) := by
    ext p
    simp [mqrHitAt, A, X]
  rw [he]
  have hside : MeasurableSet {p : ℝ × (h.sites → ℝ) | 0 ≤ sideDistance left i} :=
    measurableSet_le (measurable_const (a := (0 : ℝ)))
      (measurable_const (a := sideDistance left i))
  exact hside.inter
    ((measurableSet_le (hX i) measurable_const).inter (MeasurableSet.iInter hA))

open Classical in
theorem measurable_mqrHittingAiryIntegrand (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x v : ℝ) (i : h.sites) :
    Measurable (fun p : ℝ × (h.sites → ℝ) => hittingAiryIntegrand h left r x p.1 v i p.2) := by
  classical
  simp only [mqrHittingAiryIntegrand_if]
  exact ((measurable_mqrAiryKernel r (x - sideDistance left i) v).comp
    (measurable_fst.add ((measurable_mqrGridBrownian h.sites i).comp measurable_snd))).piecewise
      (measurableSet_mqrHitAt h left i) measurable_const

open Classical in
theorem measurable_mqrHittingAiryKernel (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x v : ℝ) :
    Measurable (fun z => hittingAiryKernel h left r x z v) := by
  unfold hittingAiryKernel
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_mqrHittingAiryIntegrand h left r x v
      i).stronglyMeasurable.integral_prod_right'.measurable

open Classical in
theorem integrable_mqr_hittingAiryIntegrand (h : FiniteWedge) (left : Bool)
    (r : TASEP.Positive) (x z v : ℝ) (i : h.sites) :
    Integrable (hittingAiryIntegrand h left r x z v i) (gridGaussian h.sites) := by
  obtain ⟨d, hd, hdecay⟩ := exists_mqrAiryPositiveLine r (x - sideDistance left i)
  obtain ⟨C, hC, hbound⟩ := norm_airyKernel_le_of_pos r _ d hd hdecay
  refine ((integrable_mqrGridMoment h.sites i d).const_mul
      (C * Real.exp (d * (z - v)))).mono'
    ((measurable_mqrHittingAiryIntegrand h left r x v i).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [mqrHittingAiryIntegrand_if]
  split_ifs
  · refine (hbound (z + gridBrownian h.sites w i) v).trans_eq ?_
    rw [show d * (z + gridBrownian h.sites w i - v) =
      d * (z - v) + d * gridBrownian h.sites w i by ring, Real.exp_add, mul_assoc]
  · rw [norm_zero]
    positivity

end KPZDirectedLandscape.KPZFixedPoint
