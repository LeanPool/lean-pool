/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Record.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Comparison of trial scales at the lengths of the extended chords -/

public section

open IsotropicVariance.Paper FPPFluctuations.Record

namespace FPPFluctuations.Tube

universe u

theorem tube_trial_scales {X : Setting.{u} 1} {L A s c : ℝ} (hT : TrialScale X L A)
    (hs : 1 ≤ s) (hcs : c * L ≤ s) (hsL : s ≤ L)
    (hA : A ≤ c / 4096 ^ 2 * L) :
    1 ≤ trialQ L A s ∧ 0 < trialW L A s ∧
      trialW L A s ^ 2 = s * trialQ L A s ∧ trialW L A s ≤ s / 4096 := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hL : 0 < L := zero_lt_one.trans_le hT.1
  have hA₀ : 0 < A := (Real.rpow_pos_of_pos hL _).trans_le hT.2.1
  have hρ : 0 ≤ rhoExp := by norm_num [rhoExp]
  have hQ : 1 ≤ trialQ L A s := by
    calc
      1 ≤ s ^ rhoExp := Real.one_le_rpow hs hρ
      _ = (s / L) ^ rhoExp * L ^ rhoExp := by
        rw [Real.div_rpow hs₀.le hL.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL _).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hT.2.1 (by positivity)
  have hQ₀ := zero_lt_one.trans_le hQ
  have hQ' : trialQ L A s ≤ s / 4096 ^ 2 := by
    calc
      _ ≤ A := mul_le_of_le_one_left hA₀.le
        (Real.rpow_le_one (by positivity) ((div_le_one hL).mpr hsL) hρ)
      _ ≤ _ := hA
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hcs (by norm_num)
  have hW : trialW L A s ^ 2 = s * trialQ L A s :=
    Real.sq_sqrt (mul_nonneg hs₀.le hQ₀.le)
  have hW₀ : 0 < trialW L A s := Real.sqrt_pos.2 (mul_pos hs₀ hQ₀)
  exact ⟨hQ, hW₀, hW, by
    have hh := mul_le_mul_of_nonneg_left hQ' hs₀.le
    have he : s * (s / 4096 ^ 2) = (s / 4096) ^ 2 := by ring
    rw [he, ← hW] at hh
    exact (sq_le_sq₀ hW₀.le (by positivity)).mp hh⟩

theorem tube_trial_scale_compare {L A s r D : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ D * s) (hD : 1 ≤ D) :
    trialQ L A s ≤ trialQ L A r ∧ trialQ L A r ≤ D * trialQ L A s ∧
      trialW L A s ≤ trialW L A r := by
  have hρ : 0 ≤ rhoExp := by norm_num [rhoExp]
  have ha (x : ℝ) (hx : 0 ≤ x) : 0 ≤ trialQ L A x :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hx hL.le) _) hA
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : trialQ L A x ≤ trialQ L A y :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hx hL.le)
      (div_le_div_of_nonneg_right hxy hL.le) hρ) hA
  refine ⟨mono hs hsr, (mono (hs.trans hsr) hr).trans ?_,
    Real.sqrt_le_sqrt (mul_le_mul hsr (mono hs hsr) (ha _ hs) (hs.trans hsr))⟩
  have hd : D ^ rhoExp ≤ D := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD
      (show rhoExp ≤ 1 by norm_num [rhoExp])
  unfold trialQ
  rw [mul_div_assoc, Real.mul_rpow (zero_le_one.trans hD) (div_nonneg hs hL.le), mul_assoc]
  exact mul_le_mul_of_nonneg_right hd (ha _ hs)

end FPPFluctuations.Tube
