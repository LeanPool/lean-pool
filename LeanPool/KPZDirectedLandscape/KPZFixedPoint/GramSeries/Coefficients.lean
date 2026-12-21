/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.MixedFubini
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.Gram
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.GramSeries.IntegralBinet
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute coefficient bounds from the L² estimate and parameter Cauchy–Binet. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {k : ℕ}

theorem rankOne_evalProduct_integrable (μ : Measure X) [SigmaFinite μ]
    (f : RankOneFamily X Θ) (hf : RankOneIntegrable μ f) :
    Integrable (Function.uncurry (rankOneEvalProduct f))
      ((Fredholm.tupleMeasure f.law k).prod (Fredholm.tupleMeasure μ k)) := by
  let := hf.sigmaFinite_law
  let ν := Fredholm.tupleMeasure f.law k
  let ρ := Fredholm.tupleMeasure μ k
  let : SigmaFinite ρ := by
    dsimp only [ρ, Fredholm.tupleMeasure]
    infer_instance
  have hm := rankOneEvalProduct_stronglyMeasurable (k := k) hf
  have he := rankOne_ae_square_tuple (k := k) hf
  have hw : Integrable (fun t : Fin k → Θ => ∏ i, rankOneWeight μ f (t i)) ν :=
    Integrable.fintype_prod (fun _ : Fin k => hf.mass_integrable)
  refine (integrable_prod_iff (μ := ν) (ν := ρ) hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact he.mono (fun t ht => (rankOne_evalProduct_section hf t ht).1)
  · refine (hw.const_mul (k.factorial : ℝ)).mono' hm.norm.integral_prod_right'.aestronglyMeasurable
      ?_
    filter_upwards [he] with t ht
    change ‖∫ z, ‖rankOneEvalProduct f t z‖ ∂ρ‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg (rankOneEvalProduct f t z))]
    exact (rankOne_evalProduct_section hf t ht).2

/-- The Fubini majorant also applies to a submeasure of the parameter tuple law. -/
theorem rankOne_iterated_integral_abs_le (μ : Measure X) [SigmaFinite μ]
    (f : RankOneFamily X Θ) (hf : RankOneIntegrable μ f)
    (ν : Measure (Fin k → Θ)) [SFinite ν] (hν : ν ≤ Fredholm.tupleMeasure f.law k) :
    Integrable (fun z => ∫ t, rankOneEvalProduct f t z ∂ν) (Fredholm.tupleMeasure μ k) ∧
      (∫ z, ‖∫ t, rankOneEvalProduct f t z ∂ν‖ ∂Fredholm.tupleMeasure μ k) ≤
        (k.factorial : ℝ) * ∫ t, (∏ i, rankOneWeight μ f (t i)) ∂ν := by
  let ρ := Fredholm.tupleMeasure μ k
  let : SigmaFinite ρ := by
    dsimp only [ρ, Fredholm.tupleMeasure]
    infer_instance
  have h : Integrable (Function.uncurry (rankOneEvalProduct f)) (ν.prod ρ) :=
    (rankOne_evalProduct_integrable μ f hf).mono_measure (Measure.prod_mono hν le_rfl)
  have he : ∀ᵐ t : Fin k → Θ ∂ν, ∀ i,
      Integrable (fun x => f.left (t i) x ^ 2) μ ∧ Integrable (fun x => f.right (t i) x ^ 2) μ :=
    ae_mono hν (rankOne_ae_square_tuple (k := k) hf)
  have hw : Integrable (fun t : Fin k → Θ => ∏ i, rankOneWeight μ f (t i)) ν := by
    let := hf.sigmaFinite_law
    exact (Integrable.fintype_prod (fun _ : Fin k => hf.mass_integrable)).mono_measure hν
  refine ⟨h.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ z, ∫ t, ‖rankOneEvalProduct f t z‖ ∂ν ∂ρ :=
      integral_mono h.integral_prod_right.norm h.norm.integral_prod_right
        (fun z => norm_integral_le_integral_norm _)
    _ = ∫ t, ∫ z, ‖rankOneEvalProduct f t z‖ ∂ρ ∂ν :=
      integral_integral_swap h.norm.swap
    _ ≤ ∫ t, (k.factorial : ℝ) * ∏ i, rankOneWeight μ f (t i) ∂ν :=
      integral_mono_ae h.norm.integral_prod_left (hw.const_mul _) <|
        he.mono fun t ht => (rankOne_evalProduct_section hf t ht).2
    _ = _ := integral_const_mul _ _

theorem rankOneKernel_admissible_and_abs_minor_le {X Θ : Type*}
    [MeasurableSpace X] [MeasurableSpace Θ] (μ : Measure X) [SigmaFinite μ]
    (f : RankOneFamily X Θ) (hf : RankOneIntegrable μ f) :
    Fredholm.IsAdmissible μ (rankOneKernel f) ∧ ∀ k : ℕ,
      (∫ z, ‖Fredholm.minor (rankOneKernel f) z‖ ∂Fredholm.tupleMeasure μ k) / (k.factorial : ℝ) ≤
        (rankOneMass μ f) ^ k / (k.factorial : ℝ) := by
  let := hf.sigmaFinite_law
  have hmin (k : ℕ) :
      Integrable (Fredholm.minor (k := k) (rankOneKernel f)) (Fredholm.tupleMeasure μ k) ∧
      (∫ z, ‖Fredholm.minor (rankOneKernel f) z‖ ∂Fredholm.tupleMeasure μ k) ≤
        rankOneMass μ f ^ k := by
    let ν := Fredholm.tupleMeasure f.law k
    let : SigmaFinite ν := by
      dsimp only [ν, Fredholm.tupleMeasure]
      infer_instance
    have h := rankOne_iterated_integral_abs_le μ f hf ν le_rfl
    have he (z : Fin k → X) : (∫ t, rankOneEvalProduct f t z ∂ν) =
        (k.factorial : ℝ) * Fredholm.minor (rankOneKernel f) z :=
      (rankOne_parameter_binet hf z).2
    simp_rw [he] at h
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    refine ⟨?_, ?_⟩
    · simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hfac), one_mul]
        using h.1.const_mul ((k.factorial : ℝ)⁻¹)
    · apply le_of_mul_le_mul_left _ hfac
      simp only [norm_mul, Real.norm_of_nonneg hfac.le, integral_const_mul] at h
      rw [show (∫ t, (∏ i, rankOneWeight μ f (t i)) ∂ν) = rankOneMass μ f ^ k by
        simpa only [ν, Fredholm.tupleMeasure, Fintype.card_fin, rankOneMass, rankOneWeight] using
          (integral_fintype_prod_eq_pow (ι := Fin k) (μ := f.law) (rankOneWeight μ f))] at h
      exact h.2
  have hb (k : ℕ) := div_le_div_of_nonneg_right (hmin k).2 (Nat.cast_nonneg k.factorial)
  exact ⟨⟨fun k => (hmin k).1, Summable.of_nonneg_of_le
    (fun k => div_nonneg (integral_nonneg fun z => norm_nonneg (Fredholm.minor (rankOneKernel f) z))
      (Nat.cast_nonneg k.factorial)) hb (NormedSpace.expSeries_div_summable (rankOneMass μ f))⟩, hb⟩

end KPZDirectedLandscape.KPZFixedPoint
