/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Airy.Chart
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Finite-band integrals and taper bounds -/

@[expose] public section

namespace C19Airy

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

/-- The real momentum box uses turn coordinates, with half-open faces to
match the Fourier-chart integral convention. -/
def turnBox (width : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun a => Ioc (-width a) (width a)

theorem measurable_turnBox (width : Fin 3 → ℝ) : MeasurableSet (turnBox width) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem turnBox_subset {r s : Fin 3 → ℝ} (h : ∀ i, r i ≤ s i) :
    turnBox r ⊆ turnBox s :=
  Set.pi_mono fun i _ => Set.Ioc_subset_Ioc (by linarith [h i]) (h i)

theorem chartMeasure_turnBox {r : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ 1 / 2) :
    chartMeasure.real (turnBox r) = ∏ i, 2 * r i := by
  unfold Measure.real chartMeasure turnBox
  rw [Measure.pi_pi]
  trans (∏ i : Fin 3, ENNReal.ofReal (2 * r i)).toReal
  · congr 1
    apply Finset.prod_congr rfl
    intro a _
    rw [Measure.restrict_apply measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by linarith [hu a]) (hu a)), Real.volume_Ioc]
    congr 1
    ring
  · rw [ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun a _ => ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (hr a))

theorem chart_restricted_box {r : Fin 3 → ℝ} (hu : ∀ i, r i ≤ 1 / 2) :
    chartMeasure.restrict (turnBox r) =
      Measure.pi fun i => (volume : Measure ℝ).restrict (Ioc (-r i) (r i)) := by
  unfold chartMeasure turnBox
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  rw [Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (by linarith [hu i]) (hu i))]

/-- An exact normalization for the separable sharp-box comparison. -/
theorem chart_airy_comparison {r : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hu : ∀ i, r i ≤ 1 / 2) (σ : ℝ) (hσ : 0 < σ) (t x : ℝ) :
    (∫ u in turnBox r, phase ((σ * u 0) ^ 3 / 3 + t * (σ * u 0) ^ 2 + x * (σ * u 0))
        ∂chartMeasure) =
      (((2 * r 1) * (2 * r 2) / σ : ℝ) : ℂ) * freeTruncation (σ * r 0) t x := by
  let F : Fin 3 → ℝ → ℂ := fun a q =>
    if a = 0 then phase ((σ * q) ^ 3 / 3 + t * (σ * q) ^ 2 + x * (σ * q)) else 1
  rw [chart_restricted_box hu]
  have hprod (u : Fin 3 → ℝ) :
      phase ((σ * u 0) ^ 3 / 3 + t * (σ * u 0) ^ 2 + x * (σ * u 0)) = ∏ a : Fin 3, F a (u a) := by
    rw [Fin.prod_univ_three]
    simp [F]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod]
  rw [Fin.prod_univ_three]
  simp only [F, ite_eq_left, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by
      decide, ite_false]
  rw [integral_const, integral_const]
  unfold Measure.real
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Real.volume_Ioc, Real.volume_Ioc]
  simp only [ENNReal.toReal_ofReal (by linarith [hr 1] : 0 ≤ r 1 - -r 1),
    ENNReal.toReal_ofReal (by linarith [hr 2] : 0 ≤ r 2 - -r 2)]
  rw [← intervalIntegral.integral_of_le (by linarith [hr 0])]
  let g := fun y : ℝ => phase (y ^ 3 / 3 + t * y ^ 2 + x * y)
  have hscale := intervalIntegral.integral_comp_mul_left
    (a := -r 0) (b := r 0) (f := g) (c := σ) hσ.ne'
  change ((∫ q in -r 0..r 0, g (σ * q)) * ((r 1 - -r 1 : ℝ) • (1 : ℂ)) *
    ((r 2 - -r 2 : ℝ) • (1 : ℂ))) = _
  rw [hscale, mul_neg]
  change (σ⁻¹ : ℝ) • freeTruncation (σ * r 0) t x *
    ((r 1 - -r 1 : ℝ) • (1 : ℂ)) * ((r 2 - -r 2 : ℝ) • (1 : ℂ)) = _
  push_cast
  simp only [Complex.real_smul, mul_one]
  push_cast
  rw [div_eq_mul_inv]
  ring

/-- Transfer an interior phase bound and the mass of the thin taper shell
to a single Fourier measurement, with explicit control of the normalization. -/
theorem chart_box_error {f g : (Fin 3 → ℝ) → ℂ} {inner outer : Fin 3 → ℝ} {err : ℝ}
    (hf : Integrable f chartMeasure) (hg : Integrable g chartMeasure)
    (hinside : ∀ u ∈ turnBox inner, ‖f u - g u‖ ≤ err)
    (hsize : ∀ u, ‖f u‖ ≤ 1) (hzero : ∀ᵐ u ∂chartMeasure, u ∉ turnBox outer → f u = 0) :
    ‖(∫ u, f u ∂chartMeasure) - ∫ u in turnBox inner, g u ∂chartMeasure‖ ≤
      err * chartMeasure.real (turnBox inner) + chartMeasure.real (turnBox outer \ turnBox
          inner) := by
  let μ := chartMeasure
  let s := turnBox inner
  let t := turnBox outer
  have : IsFiniteMeasure μ := by unfold μ chartMeasure; infer_instance
  have hs : MeasurableSet s := measurable_turnBox _
  have hdiff : MeasurableSet (t \ s) := (measurable_turnBox _).diff hs
  rw [← integral_indicator hs, ← MeasureTheory.integral_sub hf (hg.indicator hs)]
  let H := s.indicator (fun _ : Fin 3 → ℝ => err) +
    (t \ s).indicator (fun _ : Fin 3 → ℝ => (1 : ℝ))
  refine (norm_integral_le_integral_norm _).trans (le_trans (b := ∫ u, H u ∂chartMeasure)
    (integral_mono_ae (hf.sub (hg.indicator hs)).norm ?_ ?_) ?_)
  · exact ((integrable_const err).indicator hs).add ((integrable_const (1 : ℝ)).indicator hdiff)
  · filter_upwards [hzero] with u huzero
    change ‖f u - s.indicator g u‖ ≤
      s.indicator (fun _ => err) u + (t \ s).indicator (fun _ => (1 : ℝ)) u
    by_cases hu : u ∈ s
    · simp only [Set.indicator_of_mem hu,
        Set.indicator_of_notMem (show u ∉ t \ s from fun h => h.2 hu), add_zero]
      exact hinside u hu
    · by_cases ht : u ∈ t
      · simpa [Set.indicator_of_notMem hu, Set.indicator_of_mem (show u ∈ t \ s from ⟨ht, hu⟩)]
          using hsize u
      · simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem
          (show u ∉ t \ s from fun h => ht h.1), huzero ht]
  · unfold H
    simp only [Pi.add_apply]
    rw [integral_add ((integrable_const err).indicator hs) ((integrable_const (1 :
        ℝ)).indicator hdiff),
      integral_indicator hs, integral_indicator hdiff, integral_const, integral_const]
    simp [smul_eq_mul, mul_comm, s, t]

end
end C19Airy
