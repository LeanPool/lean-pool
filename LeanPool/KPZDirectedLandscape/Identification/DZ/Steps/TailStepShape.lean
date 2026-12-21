/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Frozen.Defs.FieldAt
public import LeanPool.KPZDirectedLandscape.Identification.Frozen.Defs.DovFieldLaw
public import LeanPool.KPZDirectedLandscape.Identification.DZ.Steps.TailStepErr
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw

import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Shape
import LeanPool.KPZDirectedLandscape.Identification.Transport.FieldEquiv
import LeanPool.KPZDirectedLandscape.Identification.Transport.Slab

/-!
# The shape theorem for the transported DOV law on the unit time window

DZ Proposition 2.5 (DOV Corollary 10.7, `landscape_shape_theorem`) read on fields with both
times in `[0, 1]`: there is a random constant `R ≥ 0` with `P[R > m] ≤ c e^{-δ m^{3/2}}` such that
almost surely, for all `0 ≤ s < t ≤ 1` and all `x, y`,
`|L(x, s; y, t) + (x - y)²/(t - s)| ≤ R · tailStepErr (t - s) (|x| + |y|)`.
-/

public section

open MeasureTheory

namespace KPZIdentification.DZ

open KPZDirectedLandscape KPZIdentification.Transport PathLaws.DL PathLaws.DL.Draft

/-- The two logarithms of the shape theorem against `tailStepErr`'s logarithm. -/
theorem tailStep_shape_factor_le {N d u : ℝ} (hN2 : 2 ≤ N) (hNu : N ≤ 4 + u)
    (hd : 0 < d) (hd1 : d ≤ 1) :
    d ^ ((1 : ℝ) / 3) * Real.log (2 * N / d) ^ ((4 : ℝ) / 3) * Real.log N ^ ((2 : ℝ) / 3) ≤
      tailStepErr d u := by
  set ℓ := Real.log (8 + 2 * u) - Real.log d
  have hld : Real.log d ≤ 0 := Real.log_nonpos hd.le hd1
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hlog2N : Real.log (2 * N) ≤ Real.log (8 + 2 * u) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlogN : Real.log N ≤ Real.log (2 * N) := Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log (2 * N / d) ≤ ℓ := by
    rw [Real.log_div (by positivity) hd.ne']
    linarith
  have h10 : 0 ≤ Real.log (2 * N / d) := by
    rw [Real.log_div (by positivity) hd.ne']
    linarith
  have h2 : Real.log N ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hc := Real.rpow_nonneg hd.le ((1 : ℝ) / 3)
  have e1 := Real.rpow_le_rpow h10 h1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have e2 := Real.rpow_le_rpow hlogN0 h2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hprod : ℓ ^ ((4 : ℝ) / 3) * ℓ ^ ((2 : ℝ) / 3) = ℓ ^ 2 := by
    rcases hℓ0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · rw [← Real.rpow_add h, ← Real.rpow_natCast]; norm_num
  unfold tailStepErr
  rw [← hprod, ← mul_assoc]
  have := mul_le_mul e1 e2 (Real.rpow_nonneg hlogN0 _) (Real.rpow_nonneg hℓ0 _)
  calc d ^ ((1 : ℝ) / 3) * Real.log (2 * N / d) ^ ((4 : ℝ) / 3) * Real.log N ^ ((2 : ℝ) / 3)
      = d ^ ((1 : ℝ) / 3) * (Real.log (2 * N / d) ^ ((4 : ℝ) / 3) *
          Real.log N ^ ((2 : ℝ) / 3)) := by ring
    _ ≤ d ^ ((1 : ℝ) / 3) * (ℓ ^ ((4 : ℝ) / 3) * ℓ ^ ((2 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

/-- **The shape theorem on `[0, 1]`-times for the transported DOV law.** -/
theorem tailStep_dov_shape {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ Rg : Field → ℝ, Measurable Rg ∧ (∀ K, 0 ≤ Rg K) ∧
      (∀ m : ℝ, 0 < m → (dovFieldLaw P : Measure Field).real {K | m < Rg K} ≤
        c * Real.exp (-δ * m ^ ((3 : ℝ) / 2))) ∧
      ∀ᵐ K ∂(dovFieldLaw P : Measure Field), ∀ (a b : ℝ) (hab : a < b), 0 ≤ a → b ≤ 1 →
        ∀ x w : ℝ, |fieldAt K a b hab x w + (x - w) ^ 2 / (b - a)| ≤
          Rg K * tailStepErr (b - a) (|x| + |w|) := by
  obtain ⟨c, δ, hc, hδ, R, hR, hR0, htail, hbound⟩ := LandscapeFacts.landscape_shape_theorem hP
  refine ⟨c, δ, hc, hδ, fun K => R (fieldToDOV K), hR.comp measurable_fieldToDOV,
    fun K => hR0 _, fun m hm => ?_, ?_⟩
  · rw [dovFieldLaw_real]
    simpa only [Set.preimage_ofPred_eq, fieldToDOV_dovToField] using htail m hm
  · rw [ae_dovFieldLaw_iff]
    filter_upwards [hbound] with g hg
    intro a b hab ha hb x w
    have h := hg (continuumMetricPoint x w a b hab)
    simp only [fieldToDOV_dovToField, fieldAt_dovToField]
    simp only [continuumMetricPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_four, Matrix.cons_val] at h
    refine h.trans ?_
    set N := 2 + Real.sqrt (x ^ 2 + w ^ 2 + a ^ 2 + b ^ 2)
    have hN2 : 2 ≤ N := by have := Real.sqrt_nonneg (x ^ 2 + w ^ 2 + a ^ 2 + b ^ 2); linarith
    have hNu : N ≤ 4 + (|x| + |w|) := by
      have hsq : x ^ 2 + w ^ 2 + a ^ 2 + b ^ 2 ≤ (|x| + |w| + 2) ^ 2 := by
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        have hb2 : b ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_abs x, sq_abs w, abs_nonneg x, abs_nonneg w]
      have := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at this
      linarith
    have hf := tailStep_shape_factor_le hN2 hNu (sub_pos.mpr hab) (by linarith)
    calc R g * (b - a) ^ ((1 : ℝ) / 3) * Real.log (2 * N / (b - a)) ^ ((4 : ℝ) / 3) *
          Real.log N ^ ((2 : ℝ) / 3) =
        R g * ((b - a) ^ ((1 : ℝ) / 3) * Real.log (2 * N / (b - a)) ^ ((4 : ℝ) / 3) *
          Real.log N ^ ((2 : ℝ) / 3)) := by ring
      _ ≤ R g * tailStepErr (b - a) (|x| + |w|) := mul_le_mul_of_nonneg_left hf (hR0 g)

end KPZIdentification.DZ

end
