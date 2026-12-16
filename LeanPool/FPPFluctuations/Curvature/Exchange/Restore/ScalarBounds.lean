/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.ErrorBudget
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar error estimates for the exterior comparison, old core, and restored pieces. -/

public section

namespace FPPCurvature

/-- The smallness requirements for the core and the summed errors of the completed splice.
Here `q` is the scaled length of one layer, and `Q` is the unit of cost. -/
theorem restore_scalar_error_bounds
    {Co βo K A A' Cr M η ηo h εv q Q : ℝ}
    (hCo : 0 < Co) (hβo : 0 < βo) (hK : 1 ≤ K) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hCr : 0 ≤ Cr) (hM : M = 100 * (1 + K + A + A' + Cr))
    (hη : η ≤ 1 / 3) (hηpow : M * (3 * η) ^ (1 / 20 : ℝ) ≤ 1 / 2)
    (hηo : ηo = (1 / Co) ^ (1 / βo) / 3)
    (hh : 0 < h) (he : 0 < εv) (hq : 0 ≤ q) (hQ : 0 < Q)
    (hhη : h ≤ η) (heη : εv ≤ η) (hqη : q ≤ η)
    (hho : h ≤ ηo) (heo : εv ≤ ηo) (hqo : q ≤ ηo) :
    let δ := h + εv + q
    let v := δ ^ (1 / 20 : ℝ)
    let w := δ ^ (1 / 400 : ℝ)
    let β := min βo (1 / 400)
    let C := 2 * Co + 100 * M ^ (4 : ℕ)
    let Eo := Co * δ ^ βo * Q
    let E := A * (2 * εv + q) ^ (1 / 20 : ℝ) * Q
    let ErrCorr := (A * (M + 1) ^ (1 / 20 : ℝ) + 1) * w * Q
    δ ≤ 1 ∧ 2 * h + εv ≤ 1 ∧ 2 * εv ≤ 1 ∧ εv + 2 * K * (2 * εv) ≤ 1 ∧
    Eo ≤ Q ∧ 2 * E ≤ Q ∧ M * v ≤ 1 ∧
    2 * Eo + 4 * εv * Q + 2 * E +
        (5 * (2 * A * v * Q) + 2 * Cr * v * Q + 3 * ErrCorr) ≤ C * δ ^ β * Q ∧
    2 * A' * v + (6 * A' + 2) * v ≤ C * δ ^ β := by
  intro δ v w β C Eo E ErrCorr
  have hM₁ : 1 ≤ M := by rw [hM]; linarith only [hK, hA, hA', hCr]
  have hAM : A ≤ M := by rw [hM]; linarith only [hK, hA, hA', hCr]
  have hCrM : Cr ≤ M := by rw [hM]; linarith only [hK, hA, hA', hCr]
  have hcoef : 1 + 4 * K ≤ M := by rw [hM]; linarith only [hK, hA, hA', hCr]
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδη : δ ≤ 3 * η := by dsimp [δ]; linarith only [hhη, heη, hqη]
  have hδ₁ : δ ≤ 1 := by linarith only [hδη, hη]
  have hgap : 2 * h + εv ≤ 1 := by linarith only [hhη, heη, hη]
  have heε : 2 * εv ≤ 1 := by linarith only [heη, hη]
  have heδ : εv ≤ δ := by dsimp [δ]; linarith only [hh, hq]
  have hv : 0 ≤ v := Real.rpow_nonneg hδ₀ _
  obtain ⟨hδv, hvw, hwβ, _⟩ := restore_rate_schedule hδ₀ hδ₁ hβo.le
  have hj : M * v ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ₀ hδη (by norm_num)) (by positivity)).trans
    hηpow
  have heK : εv + 2 * K * (2 * εv) ≤ 1 := by
    have hh := mul_le_mul hcoef (heδ.trans hδv) he.le (zero_le_one.trans hM₁)
    nlinarith only [hh, hj]
  have hEo : Eo ≤ Q := by
    have hδo : δ ≤ 3 * ηo := by dsimp [δ]; linarith only [hho, heo, hqo]
    have hp := Real.rpow_le_rpow hδ₀ hδo hβo.le
    have hpow : Co * (3 * ηo) ^ βo = 1 := by
      rw [show 3 * ηo = (1 / Co) ^ (1 / βo) by rw [hηo]; ring]
      rw [← Real.rpow_mul (by positivity : 0 ≤ 1 / Co), one_div_mul_cancel hβo.ne',
        Real.rpow_one, mul_one_div_cancel hCo.ne']
    exact mul_le_of_le_one_left hQ.le ((mul_le_mul_of_nonneg_left hp hCo.le).trans_eq hpow)
  have heq : 0 ≤ 2 * εv + q := by positivity
  have hE : E ≤ (1 / 2) * Q := by
    have hp := Real.rpow_le_rpow heq
      (show 2 * εv + q ≤ 3 * η by linarith only [heη, hqη]) (by norm_num : (0 : ℝ) ≤ 1 / 20)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hAM hp (Real.rpow_nonneg heq _) (zero_le_one.trans hM₁)).trans hηpow) hQ.le
  have hpow : (2 : ℝ) ^ (1 / 20 : ℝ) ≤ 2 := by
    conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hE' : E ≤ 2 * A * v * Q := by
    have hrate := restore_short_error_rate hδ₀ heq (by norm_num : (0 : ℝ) ≤ 2)
      (show 2 * εv + q ≤ 2 * δ by dsimp [δ]; linarith only [hh, hq])
    calc
      E ≤ A * (2 * v) * Q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hrate.trans (mul_le_mul_of_nonneg_right hpow hv)) hA) hQ.le
      _ = _ := by ring
  have hE'' : 2 * E ≤ Q := by linarith only [hE]
  refine ⟨hδ₁, hgap, heε, heK, hEo, hE'', hj.trans (by norm_num), ?_, ?_⟩
  · have hεcost := mul_le_mul_of_nonneg_right (heδ.trans hδv) hQ.le
    have htotal := restore_sum_error_budget hQ.le hδ₀ hδ₁ hβo.le hCo.le hA hCr hM₁ hAM hAM hCrM
    change 2 * (Co * δ ^ βo * Q) + 4 * (v * Q) + 4 * (A * v * Q) +
      (5 * (2 * A * v * Q) + 2 * Cr * v * Q + 3 * ErrCorr) ≤ C * δ ^ β * Q at htotal
    change 2 * (Co * δ ^ βo * Q) + 4 * εv * Q + 2 * E +
      (5 * (2 * A * v * Q) + 2 * Cr * v * Q + 3 * ErrCorr) ≤ _
    linarith only [htotal, hE', hεcost]
  · have hMP : M ≤ M ^ (4 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hM₁ (by norm_num : (1 : ℕ) ≤ 4))
    have hCM : 8 * A' + 2 ≤ C := by
      have hc : 8 * A' + 2 ≤ M := by rw [hM]; linarith only [hK, hA, hA', hCr]
      dsimp [C]
      linarith only [hMP, hc, hM₁, hCo]
    calc
      _ = (8 * A' + 2) * v := by ring
      _ ≤ C * δ ^ β := mul_le_mul hCM (hvw.trans hwβ) hv (by dsimp [C]; positivity)

end FPPCurvature
