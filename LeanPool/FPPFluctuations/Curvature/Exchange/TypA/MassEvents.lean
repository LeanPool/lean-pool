/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Mass
import LeanPool.FPPFluctuations.Curvature.Exchange.TypA.Input
import LeanPool.FPPFluctuations.Curvature.Identity.Attain.SiteMeasurable
import LeanPool.FPPFluctuations.Curvature.Identity.Tel.Measurable
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Marginal weight estimates and their product-law use in x:typical. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Two marginal discarded-mass bounds control the intersection of the retained events. -/
theorem typA_weighted_marks_inter {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (O : Finset ι) (w : ι → Ω → ℝ≥0∞) (GA GB : ι → Set Ω)
    {n c₅ c₆ C₅ C₆ : ℝ} (hn : 1 ≤ n) (hC₅ : 0 ≤ C₅) (hC₆ : 0 ≤ C₆)
    (h₅ : ∑ o ∈ O, ∫⁻ ω in (GA o)ᶜ, w o ω ∂P ≤ ENNReal.ofReal (C₅ * n ^ (-c₅)))
    (h₆ : ∑ o ∈ O, ∫⁻ ω in (GB o)ᶜ, w o ω ∂P ≤ ENNReal.ofReal (C₆ * n ^ (-c₆))) :
    ∑ o ∈ O, ∫⁻ ω in (GA o ∩ GB o)ᶜ, w o ω ∂P ≤
      ENNReal.ofReal ((C₅ + C₆) * n ^ (-min c₅ c₆)) := by
  refine (typA_weighted_inter P O w GA GB).trans ((add_le_add h₅ h₆).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  apply ENNReal.ofReal_le_ofReal
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_left ..))) hC₅)
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (neg_le_neg (min_le_right ..))) hC₆)

/-- The real first-moment estimate transfers to the marginal exchange weights. -/
theorem typA_marginal_weight_le (F : Measure ℝ≥0) (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (e : Bool) (C : ℝ) (hk : 1 ≤ k) :
    let L := k ^ 19
    let d := respShift μ k t
    let β := lagWindow μ t B₀ (k ^ 20) L
    let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
    let O := siteSet h₀ (k ^ 20) L d p.m
    let v (o : Site) (ω : RSample) := siteLambda μ t L d (k ^ 20) p β ω o
    (∀ o ∈ O, Integrable (v o) (sampleLaw F)) →
    (∑ o ∈ O, ∫ ω, v o ω ∂sampleLaw F) ≤ C →
    ∑ o ∈ O, ∫⁻ ω, pairWeight μ t k h₀ B₀ pr e o ω ∂sampleLaw F ≤ ENNReal.ofReal C := by
  dsimp only
  intro hi h
  let L := k ^ 19
  let d := respShift μ k t
  let n : ℝ := (k : ℝ) ^ 20
  let β := lagWindow μ t B₀ (k ^ 20) L
  let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  have hn : 1 ≤ n := one_le_pow₀ (by exact_mod_cast hk)
  have hL : 0 < (L : ℝ) := by dsimp [L]; positivity
  have hβ : 0 ≤ β := by
    unfold β lagWindow
    rw [Nat.cast_pow]
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) _) (FPPLattice.Provider.scaleR_spec μ
      hL t).1.le
  apply typA_lintegral_sum_of_integral_sum (sampleLaw F) _ (fun o ω => siteLambda μ t L d (k ^ 20)
    p β ω o)
    C hi _ h
  intro o _ ω
  have hX : 0 ≤ siteXabs μ t L d (k ^ 20) p β ω o := by
    unfold siteXabs
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith only [hβ])
      (fun _ _ => abs_nonneg _))
  have hY : 0 ≤ siteY μ t L d p ω o := by unfold siteY; split <;> norm_num
  exact add_nonneg hX hY

/-- Each marginal weight is measurable in the sample. -/
theorem typA_marginal_weight_measurable (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (e : Bool) (o : Site) :
    Measurable (pairWeight μ t k h₀ B₀ pr e o) := by
  let L := k ^ 19
  let d := respShift μ k t
  let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let β := lagWindow μ t B₀ (k ^ 20) L
  exact ((measurable_siteX μ t L d (k ^ 20) p β o).2.add
    (measurable_siteY μ t L d p o)).ennreal_ofReal

/-- The probability budget of a union of three events at the same scale. -/
theorem typA_union_three_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B C : Set Ω} {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hA : P A ≤ ENNReal.ofReal (a * q)) (hB : P B ≤ ENNReal.ofReal (b * q))
    (hC : P C ≤ ENNReal.ofReal (c * q)) :
    P (A ∪ B ∪ C) ≤ ENNReal.ofReal ((a + b + c) * q) := by
  refine (measure_union_le ..).trans ((add_le_add (measure_union_le ..) le_rfl).trans ?_)
  refine (add_le_add (add_le_add hA hB) hC).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg ha hq) (mul_nonneg hb hq),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg ha hq) (mul_nonneg hb hq)) (mul_nonneg hc hq),
    add_mul, add_mul]

end FPPCurvature
