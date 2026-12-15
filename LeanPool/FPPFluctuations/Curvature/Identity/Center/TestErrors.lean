/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Scales
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.Errors
import Mathlib.Tactic.Linarith

/-! The joined errors at radius three times the current doubling length (pl:3793–3797). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At time radius `3l` the local error at any lag at most `2l` is bounded in
`Q_l) units using the joined height argument and the one factor `(l/r)^γ`. -/
theorem center_joined_error_at_step {γ C c H Z : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1 / 20)
    (hC : 0 < C) (hc : 0 < c) (hH : 1 ≤ H) (hZ : 0 ≤ Z) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q : ℝ → ℝ),
      (∀ l : ℝ, 1 ≤ l → 0 < Q l) →
      (∀ d l : ℝ, 1 ≤ d → d ≤ l →
        c * (l / d) ^ (1 / 10 : ℝ) * Q d ≤ Q l ∧ Q l ≤ Real.sqrt (l / d) * Q d) →
      ∀ r l d X Y U : ℝ, 1 ≤ r → r ≤ l → 1 ≤ d → d ≤ 2 * l →
        0 ≤ X → 0 ≤ Y → 1 ≤ U → U ≤ H * (2 + X + Y) →
        C * (Z + Real.log U) ^ C * chiRatio (3 * l) r ^ γ * (1 + 3 * l / d) ^ γ * Q d ≤
          A * (l / r) ^ γ * (1 + Real.log (2 + X + Y)) ^ C * Q l := by
  obtain ⟨K, hK, hscale⟩ := compact_scaleR_upper (D := 2) hc
  obtain ⟨D, hD, hlen⟩ := compact_length_error_bound (show 1 ≤ (3 : ℝ) by norm_num) hγ hγ'
  let M := 1 + Z + Real.log H
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hZ, Real.log_nonneg hH]
  have hM0 := zero_le_one.trans hM
  let A := C * M ^ C * (3 : ℝ) ^ γ * K * D * (2 : ℝ) ^ (1 / 20 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro Q hQ hg r l d X Y U hr hrl hd hdl hX hY hU hU'
  have hr0 := zero_lt_one.trans_le hr
  have hl := hr.trans hrl
  have hl0 := zero_lt_one.trans_le hl
  have hd0 := zero_lt_one.trans_le hd
  let V := 2 + X + Y
  have hV : 1 ≤ V := by dsimp [V]; linarith only [hX, hY]
  have hlog := Real.log_le_log (zero_lt_one.trans_le hU) hU'
  rw [Real.log_mul (zero_lt_one.trans_le hH).ne' (zero_lt_one.trans_le hV).ne'] at hlog
  have hlogV := Real.log_nonneg hV
  have hZlog : Z + Real.log U ≤ M * (1 + Real.log V) := by
    dsimp [M] at hM ⊢
    nlinarith only [hlog, hlogV, hM, mul_nonneg (sub_nonneg.mpr hM) hlogV]
  have hlogpow := Real.rpow_le_rpow (add_nonneg hZ (Real.log_nonneg hU)) hZlog hC.le
  rw [Real.mul_rpow hM0 (by linarith only [hlogV] : 0 ≤ 1 + Real.log V)] at hlogpow
  have hlr : r ≤ 3 * l := by linarith only [hrl, hl0]
  have hchi : chiRatio (3 * l) r ^ γ = (3 : ℝ) ^ γ * (l / r) ^ γ := by
    unfold chiRatio
    rw [max_eq_left ((div_le_one (by positivity)).mpr hlr |>.trans ((one_le_div hr0).mpr hlr)),
      mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity)]
  have hratiop : 0 < d / l := div_pos hd0 hl0
  have hratio : d / l ≤ 2 := (div_le_iff₀ hl0).mpr hdl
  have hlength := hlen (d / l) hratiop (hratio.trans (by norm_num))
  rw [show (3 : ℝ) / (d / l) = 3 * l / d by field_simp] at hlength
  have hscale' := hscale Q l hl (hQ l hl) hg d hd hdl
  have hfactor :
      (1 + 3 * l / d) ^ γ * Q d ≤ K * D * (2 : ℝ) ^ (1 / 20 : ℝ) * Q l := calc
    _ ≤ (1 + 3 * l / d) ^ γ * (K * (d / l) ^ (1 / 10 : ℝ) * Q l) :=
      mul_le_mul_of_nonneg_left hscale' (by positivity)
    _ = K * ((1 + 3 * l / d) ^ γ * (d / l) ^ (1 / 10 : ℝ)) * Q l := by ring
    _ ≤ K * (D * (d / l) ^ (1 / 20 : ℝ)) * Q l := by
      gcongr
      exact (hQ l hl).le
    _ ≤ _ := by
      have hh := Real.rpow_le_rpow hratiop.le hratio (by norm_num : 0 ≤ (1 / 20 : ℝ))
      rw [← mul_assoc K D _]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (mul_nonneg hK.le hD.le))
        (hQ l hl).le
  rw [hchi]
  calc
    _ = C * (Z + Real.log U) ^ C * ((3 : ℝ) ^ γ * (l / r) ^ γ) *
        ((1 + 3 * l / d) ^ γ * Q d) := by ring
    _ ≤ C * (M ^ C * (1 + Real.log V) ^ C) * ((3 : ℝ) ^ γ * (l / r) ^ γ) *
        (K * D * (2 : ℝ) ^ (1 / 20 : ℝ) * Q l) := by
      have hQd := (hQ d hd).le
      have hQl := (hQ l hl).le
      have hlogU := Real.log_nonneg hU
      gcongr
    _ = _ := by dsimp [A, V]; ring

end FPPCurvature
