/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measurability of the extended MQR kernel

The contour, Gaussian, and middle-height integrals are measurable in their
remaining parameters. Joint measurability on the ambient product also applies
when a principal minor samples an entry on its diagonal.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private theorem domain_airy_measurable (r : TASEP.Positive) :
    Measurable (fun p : ℝ × ℝ × ℝ => airyKernel r p.1 p.2.1 p.2.2) := by
  have hr : Continuous airyRay := by unfold airyRay; fun_prop
  have ht : Measurable airyRayTangent := by
    unfold airyRayTangent
    exact (measurable_const.piecewise (measurableSet_Iio (a := (0 : ℝ)))
      measurable_const).add measurable_const
  have h : Measurable (fun p : (ℝ × ℝ × ℝ) × ℝ =>
      airyIntegrand r p.1.1 p.1.2.1 p.1.2.2 p.2) := by
    simp only [mqrAiryIntegrand_eq_contour]
    refine Measurable.mul ?_ (ht.comp measurable_snd)
    unfold mqrContour
    fun_prop
  exact Complex.continuous_re.measurable.comp h.stronglyMeasurable.integral_prod_right'.measurable

private theorem domain_hit_measurable (h : FiniteWedge) (left : Bool) (r : TASEP.Positive) :
    Measurable (fun p : ℝ × ℝ × ℝ => hittingAiryKernel h left r p.1 p.2.1 p.2.2) := by
  classical
  unfold hittingAiryKernel
  apply Finset.measurable_sum
  intro i _
  let X (j : h.sites) (p : (ℝ × ℝ × ℝ) × (h.sites → ℝ)) :=
    p.1.2.1 + gridBrownian h.sites p.2 j
  have hX (j : h.sites) : Measurable (X j) :=
    (measurable_fst.comp (measurable_snd.comp measurable_fst)).add
      ((measurable_mqrGridBrownian h.sites j).comp measurable_snd)
  let A (j : h.sites) : Set ((ℝ × ℝ × ℝ) × (h.sites → ℝ)) :=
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
  have hside : MeasurableSet {p : (ℝ × ℝ × ℝ) × (h.sites → ℝ) |
      0 ≤ sideDistance left i} :=
    measurableSet_le (measurable_const (a := (0 : ℝ))) measurable_const
  have he : {p : (ℝ × ℝ × ℝ) × (h.sites → ℝ) | mqrHitAt h left i p.1.2.1 p.2} =
      {p | 0 ≤ sideDistance left i} ∩ ({p | X i p ≤ h.height i} ∩ ⋂ j, A j) := by
    ext p
    simp [mqrHitAt, A, X]
  have hs : MeasurableSet {p : (ℝ × ℝ × ℝ) × (h.sites → ℝ) |
      mqrHitAt h left i p.1.2.1 p.2} := by
    rw [he]
    exact hside.inter
      ((measurableSet_le (hX i) measurable_const).inter (MeasurableSet.iInter hA))
  have hslice : Measurable (fun p : (ℝ × ℝ × ℝ) × (h.sites → ℝ) =>
      hittingAiryIntegrand h left r p.1.1 p.1.2.1 p.1.2.2 i p.2) := by
    simp only [mqrHittingAiryIntegrand_if]
    exact ((domain_airy_measurable r).comp
      (((measurable_fst.comp measurable_fst).sub_const (sideDistance left i)).prodMk
        ((hX i).prodMk (measurable_snd.comp (measurable_snd.comp measurable_fst))))).piecewise
      hs measurable_const
  exact hslice.stronglyMeasurable.integral_prod_right'.measurable

private theorem domain_orderedHeat_measurable {m : ℕ} (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Measurable (fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
      orderedHeat ξ hξ p.1.1 p.2.1 p.1.2 p.2.2) := by
  classical
  let S := {p : (Fin m × ℝ) × (Fin m × ℝ) | p.1.1 < p.2.1}
  let H := fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
    Real.exp (-((p.1.2 - p.2.2) ^ 2) / (4 * (ξ p.2.1 - ξ p.1.1))) /
      Real.sqrt (4 * Real.pi * (ξ p.2.1 - ξ p.1.1))
  have hS : MeasurableSet S := by
    exact ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      (MeasurableSet.of_discrete : MeasurableSet {p : Fin m × Fin m | p.1 < p.2})
  have hH : Measurable H := by
    have hξm : Measurable ξ := Measurable.of_discrete
    dsimp only [H]
    fun_prop
  have he : (fun p : (Fin m × ℝ) × (Fin m × ℝ) =>
      orderedHeat ξ hξ p.1.1 p.2.1 p.1.2 p.2.2) = S.indicator H := by
    funext p
    by_cases hp : p.1.1 < p.2.1
    · rw [orderedHeat, dite_eq_left hp, indicator_of_mem (show p ∈ S from hp)]
      rfl
    · rw [orderedHeat, dite_eq_right hp, indicator_of_notMem (show p ∉ S from hp)]
  exact he.symm ▸ hH.indicator hS

theorem measurable_mqrExtendedKernel {m : ℕ} (h : FiniteWedge) (r : TASEP.Positive)
    (ξ : Fin m → ℝ) (hξ : StrictMono ξ) :
    Measurable (Function.uncurry (mqrExtendedKernel h r ξ hξ)) := by
  let P := ((Fin m × ℝ) × (Fin m × ℝ)) × ℝ
  let L (p : P) := (-ξ p.1.1.1, p.2, p.1.1.2)
  let R (p : P) := (ξ p.1.2.1, p.2, p.1.2.2)
  have hξm : Measurable ξ := Measurable.of_discrete
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hR : Measurable R := by dsimp only [R]; fun_prop
  have hLeft := (domain_hit_measurable h true r).comp hL
  have hRight := (domain_hit_measurable h false r).comp hR
  have hFreeL := (domain_airy_measurable r).comp hL
  have hFreeR := (domain_airy_measurable r).comp hR
  have hMiddle : Measurable (fun p : P => mqrHeightIntegrand h r ξ p.1.1 p.1.2 p.2) :=
    ((hLeft.mul hFreeR).add (hFreeL.mul hRight)).sub (hLeft.mul hRight)
  exact hMiddle.stronglyMeasurable.integral_prod_right'.measurable.sub
    (domain_orderedHeat_measurable ξ hξ)

end KPZDirectedLandscape.KPZFixedPoint
