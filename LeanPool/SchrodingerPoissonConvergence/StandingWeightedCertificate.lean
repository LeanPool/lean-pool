/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.StandingForceTail

/-! # Assemble pointwise reference estimates into the two native defects -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex Set LeanDirac C19Core.CoarseGraining Stage1Native.SharedAction
open scoped Topology
noncomputable section

/-- Uniform spatial data for one stationary continuum profile. The
    potential–matter product uses the identical profiles as both forces. -/
structure StandingWeightedProfile (A V : MacroPoint → ℝ) (freq C : ℝ) : Prop where
  matterSmooth : ContDiff ℝ 4 A
  regulatorSmooth : ContDiff ℝ 4 V
  matterEq : ∀ x, 12 * continuumLap A x - 38 * V x * A x + 38 * freq * A x = 0
  regulatorEq : ∀ x, 12 * continuumLap V x - 19 * (A x) ^ 2 = 0
  matterDecay : ∀ x, |A x| ≤ C / (1 + macroTaxicab x) ^ 3
  regulatorDecay : ∀ x, |V x| ≤ C / (1 + macroTaxicab x)
  lapMatter : ∀ x, |continuumLap A x| ≤ C / (1 + macroTaxicab x) ^ 3
  lapProduct : ∀ x, |continuumLap (fun y => V y * A y) x| ≤ C / (1 + macroTaxicab x) ^ 3
  firstMatter : ∀ x d s, |s| ≤ 1 →
    |deriv (spatialLine A x d) s| ≤ C / (1 + macroTaxicab x) ^ 2
  firstRegulator : ∀ x d s, |s| ≤ 1 →
    |deriv (spatialLine V x d) s| ≤ C / (1 + macroTaxicab x) ^ 2
  fourthMatter : ∀ x d s, |s| ≤ 1 →
    |iteratedDeriv 4 (spatialLine A x d) s| ≤ C / (1 + macroTaxicab x) ^ 3
  fourthRegulator : ∀ x d s, |s| ≤ 1 →
    |iteratedDeriv 4 (spatialLine V x d) s| ≤ C / (1 + macroTaxicab x) ^ 3
  fourthProduct : ∀ x d s, |s| ≤ 1 →
    |iteratedDeriv 4 (spatialLine (fun y => V y * A y) x d) s| ≤ C / (1 + macroTaxicab x) ^ 3

theorem scaled_stencil_weighted (m C : ℝ) (hm : 0 < m) (hm₁ : m ≤ 1) (hC : 0 ≤ C)
    (F : MacroPoint → ℝ) (hF : ContDiff ℝ 4 F)
    (hLap : ∀ x, |continuumLap F x| ≤ C / (1 + macroTaxicab x) ^ 3)
    (hD : ∀ x d s, |s| ≤ 1 → |iteratedDeriv 4 (spatialLine F x d) s| ≤
      C / (1 + macroTaxicab x) ^ 3) (i : CubicSite) :
    ‖scaledStencil infiniteC19 (m ^ 2) (realSample m F) i‖ ≤ 14 * C / (1 + m * latticeTaxicab i) ^
      3 := by
  let weight := (1 + m * latticeTaxicab i) ^ 3
  have hw : 0 < weight := pow_pos (by
    have ht := latticeTaxicab_nonneg i
    positivity) _
  have hT := sample_scaled_stencil_of_local_fourth m (C / weight) hm F hF i
    (fun d s hs => by
      have h := hD (samplePoint m i) d s ((abs_le.mpr hs).trans hm₁)
      rwa [macroTaxicab, samplePoint_taxicab m hm.le] at h)
  have hL := hLap (samplePoint m i)
  rw [macroTaxicab, samplePoint_taxicab m hm.le] at hL
  let x := scaledStencil infiniteC19 (m ^ 2) (realSample m F) i
  let L := (12 : ℂ) * (continuumLap F (samplePoint m i) : ℂ)
  have hL' : ‖L‖ ≤ 12 * (C / weight) := by
    simpa [L, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 12)
  have hT' : ‖x - L‖ ≤ 2 * (C / weight) := hT.trans (mul_le_of_le_one_right
    (mul_nonneg (by norm_num) (div_nonneg hC hw.le)) (pow_le_one₀ hm.le hm₁))
  have h := norm_add_le (x - L) L
  rw [sub_add_cancel] at h
  have hEq : 14 * C / weight = 14 * (C / weight) := by ring
  change ‖x‖ ≤ 14 * C / weight
  rw [hEq]
  linarith only [h, hT', hL']

/-- Once a continuum profile has its weighted derivatives, the exact
    two nonlinear force remainders fit the certificate used by the
    already verified live standing evolution theorem. -/
theorem standing_samples_of_weighted_profile (A V : MacroPoint → ℝ) (freq C : ℝ)
    (hC : 0 ≤ C) (H : StandingWeightedProfile A V freq C) :
    ∃ D ≥ 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Nonempty (StandingSpatialSamples t D freq (realSample (t ^ 2) A) (fun i => V (samplePoint (t
        ^ 2) i))) := by
  let M := 14 * C
  let Dp := M ^ 2 / 19 + (19 + M) * M / 361 + 2 * M ^ 3
  let Dc := M ^ 3 + 20 * M ^ 2 / 361 + 3 * ((38 + M) * M) ^ 5 * (19 + M) / 19 ^ 8
  let E := C + Dp + Dc
  have hM : 0 ≤ M := by positivity
  have hDp : 0 ≤ Dp := by positivity
  have hDc : 0 ≤ Dc := by positivity
  have hE : 0 ≤ E := by positivity
  refine ⟨16 * E, by positivity, fun t ht ht₁ => ?_⟩
  let m := t ^ 2
  have hm : 0 < m := sq_pos_of_pos ht
  have hm₁ : m ≤ 1 := pow_le_one₀ ht.le ht₁
  have hEq : m ^ 2 = t ^ 4 := by dsimp only [m]; ring
  let P := fun x => V x * A x
  let T (F : MacroPoint → ℝ) (i : CubicSite) := scaledStencil infiniteC19 (t ^ 4) (realSample m F) i
  have hMain (i : CubicSite) :
      ‖psiTail (t ^ 4) (V (samplePoint m i)) (realSample m A i) (T A i) (T P i)‖ ≤
        (16 * E) * Real.sqrt (slowSquaredEnvelope m i) ∧
      ‖chiTail (t ^ 4) (V (samplePoint m i)) (realSample m A i) (T A i) (T P i)‖ ≤
        (16 * E) * Real.sqrt (slowSquaredEnvelope m i) := by
    let v := 1 + m * latticeTaxicab i
    let w := 1 / v
    have hv₁ : 1 ≤ v := le_add_of_nonneg_right
      (mul_nonneg hm.le (latticeTaxicab_nonneg i))
    have hv := zero_lt_one.trans_le hv₁
    have hw : 0 ≤ w := div_nonneg zero_le_one hv.le
    have hw₁ : w ≤ 1 := (div_le_iff₀ hv).mpr (by simpa using hv₁)
    have hmV := H.regulatorDecay (samplePoint m i)
    have hmA := H.matterDecay (samplePoint m i)
    rw [macroTaxicab, samplePoint_taxicab m hm.le] at hmV hmA
    have hCV : C ≤ M := by dsimp only [M]; linarith only [hC]
    have hV : |V (samplePoint m i)| ≤ M * w := by
      refine hmV.trans ?_
      change C / v ≤ M * (1 / v)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hCV hv.le
    have hA : ‖realSample m A i‖ ≤ M * w ^ 3 := by
      rw [realSample, Complex.norm_real, Real.norm_eq_abs]
      apply hmA.trans
      change C / v ^ 3 ≤ M * (1 / v) ^ 3
      rw [div_pow, one_pow, mul_one_div]
      exact div_le_div_of_nonneg_right hCV (pow_nonneg hv.le _)
    have hStencil (F : MacroPoint → ℝ) (hF : ContDiff ℝ 4 F)
        (hL : ∀ x, |continuumLap F x| ≤ C / (1 + macroTaxicab x) ^ 3)
        (hD : ∀ x d s, |s| ≤ 1 → |iteratedDeriv 4 (spatialLine F x d) s| ≤
          C / (1 + macroTaxicab x) ^ 3) : ‖T F i‖ ≤ M * w ^ 3 := by
      unfold T
      rw [← hEq, show M * w ^ 3 = 14 * C / v ^ 3 by dsimp only [M, w]; rw [div_pow, one_pow,
        mul_one_div]]
      exact scaled_stencil_weighted m C hm hm₁ hC F hF hL hD i
    have h := native_force_tails_of_weight (t ^ 4) (V (samplePoint m i)) M w
      (realSample m A i) (T A i) (T P i)
      (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ ht.le ht₁)
      hM hw hw₁ hV hA
      (hStencil A H.matterSmooth H.lapMatter H.fourthMatter)
      (hStencil P (H.regulatorSmooth.mul H.matterSmooth) H.lapProduct H.fourthProduct)
    have hWeight : w ^ 3 ≤ 8 * Real.sqrt (slowSquaredEnvelope m i) := by
      unfold w v
      rw [div_pow, one_pow]
      exact radial_cube_le_slow_envelope m hm.le hm₁ i
    refine ⟨h.1.trans ?_, h.2.trans ?_⟩
    · exact (mul_le_mul_of_nonneg_left hWeight hDp).trans
        (by nlinarith only [mul_nonneg hC (Real.sqrt_nonneg (slowSquaredEnvelope m i)),
          mul_nonneg hDp (Real.sqrt_nonneg (slowSquaredEnvelope m i)),
          mul_nonneg hDc (Real.sqrt_nonneg (slowSquaredEnvelope m i))])
    · exact (mul_le_mul_of_nonneg_left hWeight hDc).trans
        (by nlinarith only [mul_nonneg hC (Real.sqrt_nonneg (slowSquaredEnvelope m i)),
          mul_nonneg hDp (Real.sqrt_nonneg (slowSquaredEnvelope m i)),
          mul_nonneg hDc (Real.sqrt_nonneg (slowSquaredEnvelope m i))])
  refine ⟨standing_samples_of_continuum t E freq ht ht₁ hE A V H.matterSmooth H.regulatorSmooth
    H.matterEq H.regulatorEq ?_ ?_ (fun i => (hMain i).1) (fun i => (hMain i).2)⟩
  · intro i n s hs
    have h := H.fourthMatter (samplePoint m i) n s ((abs_le.mpr hs).trans hm₁)
    rw [macroTaxicab, samplePoint_taxicab m hm.le] at h
    exact h.trans (div_le_div_of_nonneg_right (by dsimp only [E]; linarith) (by
      have := latticeTaxicab_nonneg i
      positivity))
  · intro i n s hs
    have h := H.fourthRegulator (samplePoint m i) n s ((abs_le.mpr hs).trans hm₁)
    rw [macroTaxicab, samplePoint_taxicab m hm.le] at h
    exact h.trans (div_le_div_of_nonneg_right (by dsimp only [E]; linarith) (by
      have := latticeTaxicab_nonneg i
      positivity))

end
end C19SchrodingerPoisson
