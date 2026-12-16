/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Envelope
public import LeanPool.FPPFluctuations.Curvature.Brownian.Smooth.Projection
import LeanPool.FPPFluctuations.Curvature.Stability.Gauss.Cov.Argmax
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Moments.Variance

/-! A bounded residual objective forces opposite responses to opposite normal tails. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal BigOperators

theorem smooth_abs_moment_centered_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) :
    Integrable (fun z => |X z|) P ∧ ∫ z, |X z| ∂P ≤ 1 + v := by
  have hL : MemLp X 2 P := hX.memLp (memLp_id_gaussianReal' 2 (by norm_num))
  have hi := (hL.integrable (by norm_num)).abs
  have hs := (memLp_two_iff_integrable_sq hL.aestronglyMeasurable).mp hL
  have hev : ∫ z, X z ∂P = 0 := by
    have he := hX.integral_comp (f := id) measurable_id.aestronglyMeasurable
    exact he.trans integral_id_gaussianReal
  have hv := hX.variance_eq
  rw [variance_id_gaussianReal, variance_eq_integral hX.aemeasurable, hev] at hv
  simp only [sub_zero] at hv
  refine ⟨hi, ?_⟩
  have h := integral_mono hi ((integrable_const (1 : ℝ)).add hs)
    (fun z => by
      change |X z| ≤ 1 + X z ^ 2
      nlinarith only [sq_nonneg (|X z| - 1 / 2), sq_abs (X z)])
  change ∫ z, |X z| ∂P ≤ ∫ z, (1 + X z ^ 2) ∂P at h
  rw [integral_add (integrable_const (1 : ℝ)) hs, integral_const, probReal_univ, one_smul, hv] at h
  exact h

theorem smooth_half_measure_good {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ)
    (hTm : Measurable T) (hTi : Integrable T P) (hT₀ : ∀ z, 0 ≤ T z)
    (B : ℝ) (hB : 0 < B) (hM : ∫ z, T z ∂P ≤ B) :
    1 / 2 ≤ P.real {z | T z ≤ 2 * B} := by
  let A := {z | T z ≤ 2 * B}
  have hA : MeasurableSet A := measurableSet_le hTm measurable_const
  have hi := integral_mono ((integrable_const (2 * B)).indicator hA.compl) hTi
    (fun z => by
      by_cases hz : z ∈ A
      · rw [indicator_of_notMem (notMem_compl_iff.mpr hz)]
        exact hT₀ z
      · rw [indicator_of_mem (show z ∈ Aᶜ from hz)]
        exact le_of_not_ge hz)
  rw [integral_indicator_const _ hA.compl, smul_eq_mul, measureReal_compl hA, probReal_univ] at hi
  by_contra! h
  have h' : (2 * B) * (1 / 2) < (2 * B) * (1 - P.real A) :=
    mul_lt_mul_of_pos_left (by linarith only [h]) (by positivity)
  nlinarith only [h', hi.trans hM]

theorem smooth_argmax_forced_right (s : Finset ℝ) (hs : s.Nonempty)
    {φ a : ℝ → ℝ} {B δ M : ℝ} (hδ : 0 < δ) (hM : 2 * B < M * δ)
    {p : ℝ} (hp : p ∈ s) (hφ : ∀ y ∈ s, φ y ≤ B) (hpφ : -B ≤ φ p)
    (hgap : ∀ y ∈ s, y ≤ 1 / 2 → δ ≤ a p - a y) {g : ℝ} (hg : M ≤ g) :
    1 / 2 ≤ largestArgmax s (fun y => φ y + g * a y) := by
  obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (fun y => φ y + g * a y)
  by_contra! h
  have hh := hgap _ hy h.le
  have h₁ := mul_le_mul_of_nonneg_right hg hδ.le
  have hg₀ : 0 ≤ g := by
    by_cases hB : 0 ≤ B
    · exact (pos_of_mul_pos_left (lt_of_le_of_lt (by positivity : 0 ≤ 2 * B) (hM.trans_le h₁))
        hδ.le).le
    · exact False.elim (by linarith only [hφ p hp, hpφ, lt_of_not_ge hB])
  have h₂ := mul_le_mul_of_nonneg_left hh hg₀
  nlinarith only [hM, h₁, h₂, hφ _ hy, hpφ, hmax p hp]

theorem smooth_argmax_forced_left (s : Finset ℝ) (hs : s.Nonempty)
    {φ a : ℝ → ℝ} {B δ M : ℝ} (hδ : 0 < δ) (hM : 2 * B < M * δ)
    {p : ℝ} (hp : p ∈ s) (hφ : ∀ y ∈ s, φ y ≤ B) (hpφ : -B ≤ φ p)
    (hgap : ∀ y ∈ s, -1 / 2 ≤ y → δ ≤ a y - a p) {g : ℝ} (hg : g ≤ -M) :
    largestArgmax s (fun y => φ y + g * a y) ≤ -1 / 2 := by
  obtain ⟨hy, hmax⟩ := largestArgmax_mem s hs (fun y => φ y + g * a y)
  by_contra! h
  have hh := hgap _ hy h.le
  have h₁ := mul_le_mul_of_nonneg_right (show M ≤ -g by linarith only [hg]) hδ.le
  have hg₀ : 0 ≤ -g := by
    by_cases hB : 0 ≤ B
    · exact (pos_of_mul_pos_left (lt_of_le_of_lt (by positivity : 0 ≤ 2 * B) (hM.trans_le h₁))
        hδ.le).le
    · exact False.elim (by linarith only [hφ p hp, hpφ, lt_of_not_ge hB])
  have h₂ := mul_le_mul_of_nonneg_left hh hg₀
  nlinarith only [hM, h₁, h₂, hφ _ hy, hpφ, hmax p hp]

end FPPCurvature
