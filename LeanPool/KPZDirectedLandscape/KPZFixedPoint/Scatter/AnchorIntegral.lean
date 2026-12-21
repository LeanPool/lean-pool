/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Scatter.TransformSections
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The hit event bounds the upper tail of the common Lebesgue anchor. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

open Classical in
local instance (J : Finset ℝ) : IsProbabilityMeasure (gridGaussian J) := by
  unfold gridGaussian
  infer_instance

open Classical in
/-- Total exponential weight on the common starting height. -/
noncomputable def scatterAnchorRate (lam mu : ℂ) : ℝ := lam.re + mu.re

open Classical in
/-- The real part of the terminal normalization. -/
noncomputable def scatterAnchorShift (h : FiniteWedge) (lam mu : ℂ) : ℝ :=
  -wedgeRadius h * ((lam ^ 2).re + (mu ^ 2).re)

open Classical in
/-- The coefficient after bounding a positive starting height by a specified hit. -/
noncomputable def scatterHitCoeff (h : FiniteWedge) (lam mu : ℂ)
    (i : h.sites) (j : wedgeGrid h) : ℝ :=
  scatterTerminalCoeff h lam mu j - (scatterAnchorRate lam mu + 1) * scatterCell (scatterSite h i) j

open Classical in
/-- Below zero the full positive anchor rate yields decay. -/
noncomputable def scatterAnchorNeg (k : ℝ) : ℝ → ℝ :=
  (Iic 0).indicator (fun z => Real.exp (k * z))

open Classical in
/-- Above zero the bound using a hit leaves this fixed integrable factor. -/
noncomputable def scatterAnchorPos : ℝ → ℝ :=
  (Ioi 0).indicator (fun z => Real.exp (-z))

open Classical in
/-- The anchor majorant uses one term for negative heights and one per possible hit for
positive heights. -/
noncomputable def scatterAnchorEnvelope (h : FiniteWedge) (lam mu : ℂ)
    (p : ℝ × (wedgeGrid h → ℝ)) : ℝ :=
  Real.exp (scatterAnchorShift h lam mu) *
    (scatterAnchorNeg (scatterAnchorRate lam mu) p.1 *
        scatterGaussianExp (scatterTerminalCoeff h lam mu) p.2 +
      ∑ i : h.sites, Real.exp ((scatterAnchorRate lam mu + 1) * h.height i) *
        (scatterAnchorPos p.1 * scatterGaussianExp (scatterHitCoeff h lam mu i) p.2))

open Classical in
private theorem scatterAnchorNeg_nonneg (k z : ℝ) : 0 ≤ scatterAnchorNeg k z :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

open Classical in
private theorem scatterAnchorPos_nonneg (z : ℝ) : 0 ≤ scatterAnchorPos z :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

open Classical in
theorem scatterAnchorEnvelope_nonneg (h : FiniteWedge) (lam mu : ℂ)
    (p : ℝ × (wedgeGrid h → ℝ)) : 0 ≤ scatterAnchorEnvelope h lam mu p := by
  unfold scatterAnchorEnvelope scatterGaussianExp
  have hn := scatterAnchorNeg_nonneg (scatterAnchorRate lam mu) p.1
  have hp := scatterAnchorPos_nonneg p.1
  positivity

open Classical in
theorem norm_wedgeTransformIntegrand_le_scatterEnvelope (h : FiniteWedge)
    (lam mu : RightHalfPlane) (z : ℝ) (w : wedgeGrid h → ℝ) :
    ‖wedgeTransformIntegrand h lam mu z w‖ ≤ scatterAnchorEnvelope h lam mu (z, w) := by
  rw [scatterTransform_eq_if]
  by_cases hh : scatterHit h z w
  · rw [ite_eq_left hh, norm_scatterWeight_eq]
    let k := scatterAnchorRate lam mu
    let d := scatterAnchorShift h lam mu
    let c := scatterTerminalCoeff h lam mu
    have hk : 0 ≤ k + 1 := by
      have hl := lam.property
      have hm := mu.property
      change 0 < (lam : ℂ).re at hl
      change 0 < (mu : ℂ).re at hm
      dsimp [k, scatterAnchorRate]
      linarith
    have he : (k * z - wedgeRadius h *
        (((lam : ℂ) ^ 2).re + ((mu : ℂ) ^ 2).re) + ∑ j, c j * w j) =
        d + (k * z + ∑ j, c j * w j) := by
      dsimp [d, scatterAnchorShift]
      ring
    change Real.exp (k * z - wedgeRadius h *
        (((lam : ℂ) ^ 2).re + ((mu : ℂ) ^ 2).re) + ∑ j, c j * w j) ≤ _
    rw [he, Real.exp_add]
    unfold scatterAnchorEnvelope
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rcases le_or_gt z 0 with hz | hz
    · have hneg : scatterAnchorNeg k z = Real.exp (k * z) :=
        indicator_of_mem (show z ∈ Iic (0 : ℝ) from hz) _
      rw [Real.exp_add]
      change _ ≤ scatterAnchorNeg k z * scatterGaussianExp c w + _
      rw [hneg]
      refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ?_)
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (scatterAnchorPos_nonneg z) (Real.exp_pos _).le)
    · obtain ⟨i, hi⟩ := hh
      have hpos : scatterAnchorPos z = Real.exp (-z) :=
        indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz) _
      have hlin := mul_le_mul_of_nonneg_left hi hk
      have hsum : (∑ j, c j * w j) -
          (k + 1) * gridBrownian (wedgeGrid h) w (scatterSite h i) =
          ∑ j, scatterHitCoeff h lam mu i j * w j := by
        rw [scatterGridBrownian_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        change _ = (c j - (k + 1) * scatterCell (scatterSite h i) j) * w j
        ring
      have htail : k * z + (∑ j, c j * w j) ≤
          (k + 1) * h.height i + (-z + ∑ j, scatterHitCoeff h lam mu i j * w j) := by
        rw [← hsum]
        linarith only [hlin]
      refine (Real.exp_le_exp.mpr htail).trans ?_
      rw [Real.exp_add, Real.exp_add]
      change _ ≤ scatterAnchorNeg k z * scatterGaussianExp c w + _
      refine (le_add_of_nonneg_left
        (mul_nonneg (scatterAnchorNeg_nonneg k z) (Real.exp_pos _).le)).trans' ?_
      have hs := Finset.single_le_sum (f := fun i : h.sites =>
        Real.exp ((k + 1) * h.height i) *
          (scatterAnchorPos z * scatterGaussianExp (scatterHitCoeff h lam mu i) w))
        (fun j _ => mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (scatterAnchorPos_nonneg z) (Real.exp_pos _).le))
        (Finset.mem_univ i)
      simpa only [hpos, scatterGaussianExp] using hs
  · rw [ite_eq_right hh, norm_zero]
    exact scatterAnchorEnvelope_nonneg h lam mu (z, w)

open Classical in
theorem integrable_scatterAnchorNeg {k : ℝ} (hk : 0 < k) : Integrable (scatterAnchorNeg k) := by
  rw [scatterAnchorNeg, integrable_indicator_iff measurableSet_Iic]
  exact integrableOn_exp_mul_Iic hk 0

open Classical in
theorem integrable_scatterAnchorPos : Integrable scatterAnchorPos := by
  rw [scatterAnchorPos, integrable_indicator_iff measurableSet_Ioi]
  simpa only [neg_one_mul] using integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0

open Classical in
theorem integral_scatterAnchorNeg {k : ℝ} (hk : 0 < k) :
    (∫ z, scatterAnchorNeg k z) = 1 / k := by
  rw [scatterAnchorNeg, integral_indicator measurableSet_Iic, integral_exp_mul_Iic hk]
  simp

open Classical in
theorem integral_scatterAnchorPos : (∫ z, scatterAnchorPos z) = 1 := by
  rw [scatterAnchorPos, integral_indicator measurableSet_Ioi]
  simpa only [neg_one_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, div_one] using
    integral_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0

open Classical in
theorem integrable_scatterAnchorEnvelope (h : FiniteWedge) (lam mu : ℂ)
    (hk : 0 < scatterAnchorRate lam mu) :
    Integrable (scatterAnchorEnvelope h lam mu) (volume.prod (gridGaussian (wedgeGrid h))) := by
  unfold scatterAnchorEnvelope
  apply Integrable.const_mul
  refine ((integrable_scatterAnchorNeg hk).mul_prod (integrable_scatterGaussianExp _)).add ?_
  exact integrable_finsetSum _ fun i _ =>
    (integrable_scatterAnchorPos.mul_prod (integrable_scatterGaussianExp _)).const_mul _

open Classical in
/-- The transform has an absolutely integrable anchor and increment integral. -/
theorem integrable_wedgeTransform_prod (h : FiniteWedge) (lam mu : RightHalfPlane) :
    Integrable (Function.uncurry (wedgeTransformIntegrand h lam mu))
      (volume.prod (gridGaussian (wedgeGrid h))) := by
  have hk : 0 < scatterAnchorRate lam mu := add_pos lam.property mu.property
  exact (integrable_scatterAnchorEnvelope h lam mu hk).mono'
    (measurable_scatterTransform_of h measurable_const measurable_const measurable_fst
      measurable_snd).aestronglyMeasurable
    (Eventually.of_forall fun p => norm_wedgeTransformIntegrand_le_scatterEnvelope h lam mu p.1 p.2)

end KPZDirectedLandscape.KPZFixedPoint
