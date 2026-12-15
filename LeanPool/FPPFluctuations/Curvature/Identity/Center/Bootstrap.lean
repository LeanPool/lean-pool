/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Recurrence

/-! A linear lower test guarantees the small-slope premise of the next contraction step. -/

public section

open Filter

namespace FPPCurvature

/-- At one doubling step, the linear tests on both halves bound the midpoint displacement
in terms of the parent displacement and the time factor in the errors. -/
theorem center_bootstrap_linear {c K A p q : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hp : 1 ≤ p) (hq : 0 ≤ q) :
    ∃ D : ℝ, 0 < D ∧ ∀ a X Y U₁ U₂ : ℝ, 1 ≤ a → 0 ≤ X → 0 ≤ Y →
      c * X - A * a * (1 + Real.log (2 + X + Y)) ^ q ≤ U₁ →
      -(A * a * (1 + Real.log (2 + X + Y)) ^ q) ≤ U₂ →
      U₁ + U₂ ≤ K * (1 + Y) ^ p + A * a * (1 + Real.log (2 + X + Y)) ^ q →
      X + 2 * Y ≤ D * ((1 + Y) ^ p + a ^ 2) := by
  obtain ⟨E, hE, hlog⟩ :=
    center_absorb_log_error (3 * A) q (c / 2) (by positivity) hq (by positivity)
  let D := 3 + (K + E) / (c / 2)
  have hc' : 0 < c / 2 := by positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro a X Y U₁ U₂ ha hX hY h₁ h₂ h₃
  have he := hlog a X Y ha hX hY
  have hY' := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + Y by linarith) hp
  rw [Real.rpow_one] at hY'
  have hXY : X + 2 * Y ≤ 3 * Y + (K * (1 + Y) ^ p + E * a ^ 2) / (c / 2) := by
    apply le_of_mul_le_mul_right _ hc'
    rw [add_mul, add_mul, div_mul_cancel₀ _ hc'.ne']
    linarith only [h₁, h₂, h₃, he]
  have hP : 0 ≤ (1 + Y) ^ p := by positivity
  calc
    _ ≤ 3 * Y + (K * (1 + Y) ^ p + E * a ^ 2) / (c / 2) := hXY
    _ = 3 * Y + (K / (c / 2)) * (1 + Y) ^ p + (E / (c / 2)) * a ^ 2 := by ring
    _ ≤ D * ((1 + Y) ^ p + a ^ 2) := by
      dsimp only [D]
      rw [add_div]
      nlinarith only [hY', hP, mul_nonneg (by positivity : 0 ≤ K / (c / 2)) (sq_nonneg a),
        mul_nonneg (by positivity : 0 ≤ E / (c / 2)) hP, sq_nonneg a]

/-- A fixed polylogarithm and a sufficiently small power of the diameter fit within
the slope scale allowed by the rough upper growth bound. -/
theorem center_bootstrap_small_slope {p C D G γ α υ : ℝ}
    (hp : 1 ≤ p) (hC : 0 < C) (hD : 0 < D) (hG : 0 < G)
    (hγ : 0 < γ) (hυ : 0 < υ) (hgap : 2 * υ * γ * p < α) (A : ℝ) :
    ∀ᶠ n : ℝ in atTop, ∀ θ : ℝ, 1 ≤ θ → θ ≤ 2 * n ^ υ →
    D * ((1 + Real.log n ^ A + C * (θ ^ γ) ^ 2) ^ p + (θ ^ γ) ^ 2) * G * n ^ (-α) ≤ 1 := by
  let β := 2 * υ * γ
  have hβ : 0 < β := by dsimp [β]; positivity
  have hpoly := (isLittleO_log_rpow_rpow_atTop A hβ).bound (show 0 < (1 : ℝ) by norm_num)
  let J := (2 : ℝ) ^ (2 * γ)
  let E := D * ((2 + C * J) ^ p + J) * G
  have hE : 0 < E := by dsimp [E, J]; positivity
  have hasym := (tendsto_rpow_atTop (show 0 < α - β * p by linarith only
  [hgap])).eventually_ge_atTop E
  filter_upwards [hpoly, hasym, eventually_ge_atTop (1 : ℝ)] with n hpoly hasym hn θ hθ hθ'
  have hn₀ := zero_lt_one.trans_le hn
  have hlog := Real.log_nonneg hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _), one_mul] at hpoly
  have hpow : (θ ^ γ) ^ 2 ≤ J * n ^ β := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ θ)]
    norm_num
    have hh := Real.rpow_le_rpow (by positivity : 0 ≤ θ) hθ' (by positivity : 0 ≤ γ * 2)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
      ← Real.rpow_mul hn₀.le] at hh
    convert hh using 2 <;> dsimp [J, β] <;> ring_nf
  have hnβ : 1 ≤ n ^ β := Real.one_le_rpow hn hβ.le
  have hsum : 1 + Real.log n ^ A + C * (θ ^ γ) ^ 2 ≤ (2 + C * J) * n ^ β := by
    linarith only [hnβ, hpoly, mul_le_mul_of_nonneg_left hpow hC.le]
  have hpp := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + Real.log n ^ A + C * (θ ^ γ) ^ 2)
    hsum (zero_le_one.trans hp)
  rw [Real.mul_rpow (by dsimp [J]; positivity) (by positivity), ← Real.rpow_mul hn₀.le] at hpp
  have hNp : n ^ β ≤ n ^ (β * p) :=
    Real.rpow_le_rpow_of_exponent_le hn (le_mul_of_one_le_right hβ.le hp)
  calc
    _ ≤ D * ((2 + C * J) ^ p * n ^ (β * p) + J * n ^ (β * p)) * G * n ^ (-α) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hpp (hpow.trans
          (mul_le_mul_of_nonneg_left hNp (by dsimp [J]; positivity)))) hD.le)
        hG.le) (by positivity)
    _ = E * n ^ (β * p - α) := by
      rw [Real.rpow_sub hn₀, Real.rpow_neg hn₀.le]
      dsimp only [E]
      ring
    _ ≤ 1 := by
      rw [← neg_sub, Real.rpow_neg hn₀.le, ← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos hn₀ _)).mpr hasym

end FPPCurvature
