/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Calculus for the exit-point estimate (memo node SH11, deterministic part)

Memo §3.3, step 1 and step 5, in the scaled coordinates of DOV Theorem 1.3. With
`s = N^{1/6}`, a start `x` and an end `y` correspond to the physical duration
`u = 1 + 2 (y - x) / s²`. The barrier of DOV Proposition 2.7 at duration `u`, centered and scaled
as in the preliminary Airy sheet, is at most

`-s⁴ (√u - 1)² + (1 + |d|/s²)(m + B) + 2B (3√|d| + 4|d|/s)`,  `d = y - x`

(`barrier_scaled_upper`). The quadratic term is the exact identity
`κu - 2√u + κ⁻¹ = (√u - √u*)²/√u*` of memo §3.3 at `κ = 1`, and it is bounded below by
`L|d|/2` once `|d| ≥ L` and `s² ≥ L` (`penalty_lower`). `exit_deterministic` combines these with
a linear growth bound for the initial path and a lower bound at `x = 0`. -/

public section

namespace KPZIdentification.StationaryHorizon

/-- The powers of `N` used by the DOV scalings, in terms of `s = N^{1/6}`. -/
theorem rpow_sixth_facts {N : ℝ} (hN : 0 < N) :
    0 < N ^ ((1 : ℝ) / 6) ∧ N ^ (-(1 : ℝ) / 6) = (N ^ ((1 : ℝ) / 6))⁻¹ ∧
      N ^ ((1 : ℝ) / 3) = (N ^ ((1 : ℝ) / 6)) ^ 2 ∧
      N ^ (-(1 / 3 : ℝ)) = ((N ^ ((1 : ℝ) / 6)) ^ 2)⁻¹ ∧
      Real.sqrt N = (N ^ ((1 : ℝ) / 6)) ^ 3 := by
  have hpow (k : ℕ) : (N ^ ((1 : ℝ) / 6)) ^ k = N ^ ((k : ℝ) / 6) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    ring_nf
  refine ⟨Real.rpow_pos_of_pos hN _, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_neg hN.le]; ring_nf
  · rw [hpow 2]; norm_num
  · rw [hpow 2, ← Real.rpow_neg hN.le]; norm_num
  · rw [hpow 3, Real.sqrt_eq_rpow]; norm_num

theorem log_one_add_le_two_sqrt {t : ℝ} (ht : 0 ≤ t) : Real.log (1 + t) ≤ 2 * Real.sqrt t := by
  have h1 : Real.log (1 + t) = 2 * Real.log (Real.sqrt (1 + t)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have hs : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have h2 := Real.log_le_sub_one_of_pos hs
  have h3 : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]
  linarith

theorem rpow_two_thirds_le_one_add {x : ℝ} (hx : 0 ≤ x) : x ^ ((2 : ℝ) / 3) ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 2 / 3)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2 : ℝ) / 3 ≤ 1)
    rw [Real.rpow_one] at this
    linarith

/-- `u |log u| ≤ 1` on `(0, 1]`. -/
private theorem mul_abs_log_le_one {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) : u * |Real.log u| ≤ 1 := by
  rcases hu.eq_or_lt with h | h
  · subst h; simp
  have hl : Real.log u ≤ 0 := Real.log_nonpos hu hu1
  rw [abs_of_nonpos hl]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 h)
  rw [Real.log_inv] at h1
  have h2 : u * u⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  nlinarith

/-- `s √u √|log u| ≤ 3 √|d| + 4 |d| / s` for `u = 1 + 2d/s² ≥ 0`. -/
theorem sqrt_abs_log_bound {s d : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ 1 + 2 * d / s ^ 2) :
    s * (Real.sqrt (1 + 2 * d / s ^ 2) * Real.sqrt |Real.log (1 + 2 * d / s ^ 2)|) ≤
      3 * Real.sqrt |d| + 4 * |d| / s := by
  set u := 1 + 2 * d / s ^ 2 with hu_def
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hd : d = (u - 1) * s ^ 2 / 2 := by rw [hu_def]; field_simp; ring
  have hsq : Real.sqrt u * Real.sqrt |Real.log u| = Real.sqrt (u * |Real.log u|) :=
    (Real.sqrt_mul hu _).symm
  rw [hsq]
  rcases lt_or_ge u (1 / 2) with h1 | h1
  · -- short durations: `u |log u| ≤ 1` and `|d| ≥ s²/4`
    have hb : Real.sqrt (u * |Real.log u|) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact mul_abs_log_le_one hu (by linarith)
    have hdabs : s ^ 2 / 4 ≤ |d| := by
      rw [abs_of_neg (by rw [hd]; nlinarith)]; rw [hd]; nlinarith
    have h4 : s ≤ 4 * |d| / s := by rw [le_div_iff₀ hs0]; nlinarith
    have := Real.sqrt_nonneg |d|
    nlinarith
  rcases le_or_gt u 2 with h2 | h2
  · -- middle region: `|log u| ≤ 2 |u - 1|`
    have hl : |Real.log u| ≤ 2 * |u - 1| := by
      have hu0 : 0 < u := by linarith
      rcases le_total 1 u with h | h
      · rw [abs_of_nonneg (Real.log_nonneg h), abs_of_nonneg (by linarith)]
        linarith [Real.log_le_sub_one_of_pos hu0]
      · rw [abs_of_nonpos (Real.log_nonpos hu0.le h), abs_of_nonpos (by linarith)]
        have h' := Real.log_le_sub_one_of_pos (inv_pos.2 hu0)
        rw [Real.log_inv] at h'
        have hinv : u⁻¹ ≤ 2 := by rw [inv_le_comm₀ hu0 (by norm_num)]; linarith
        have : u⁻¹ - 1 ≤ 2 * (1 - u) := by
          have : u⁻¹ = 1 + (1 - u) * u⁻¹ := by field_simp; ring
          nlinarith
        linarith
    have hud : |u - 1| = 2 * |d| / s ^ 2 := by
      rw [hd, abs_div, abs_mul, abs_of_pos hs2]; field_simp; norm_num
    have hprod : u * |Real.log u| ≤ 2 * (4 * |d| / s ^ 2) := by
      have : |Real.log u| ≤ 4 * |d| / s ^ 2 := by
        rw [hud] at hl
        have h44 : 2 * (2 * |d| / s ^ 2) = 4 * |d| / s ^ 2 := by ring
        linarith
      have hla := abs_nonneg (Real.log u)
      nlinarith
    have hsq2 : Real.sqrt (u * |Real.log u|) ≤ 3 * Real.sqrt |d| / s := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_pow, mul_pow, Real.sq_sqrt (abs_nonneg d)]
      refine hprod.trans ?_
      rw [le_div_iff₀ hs2]
      have := abs_nonneg d
      field_simp
      nlinarith
    have h4 : 0 ≤ 4 * |d| / s := by positivity
    calc s * Real.sqrt (u * |Real.log u|) ≤ s * (3 * Real.sqrt |d| / s) :=
          mul_le_mul_of_nonneg_left hsq2 hs0.le
      _ = 3 * Real.sqrt |d| := by field_simp
      _ ≤ _ := by linarith
  · -- long durations: `|log u| ≤ u - 1` and `u ≤ 2 (u - 1)`
    have hu0 : 0 < u := by linarith
    have hl : |Real.log u| ≤ u - 1 := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_sub_one_of_pos hu0
    have hdpos : 0 < d := by rw [hd]; nlinarith
    have hsq2 : Real.sqrt (u * |Real.log u|) ≤ 2 * (u - 1) := by
      rw [Real.sqrt_le_left (by linarith)]
      have := abs_nonneg (Real.log u)
      nlinarith
    have hval : s * (2 * (u - 1)) = 4 * |d| / s := by
      rw [abs_of_pos hdpos, hd]; field_simp; ring
    have := Real.sqrt_nonneg |d|
    calc s * Real.sqrt (u * |Real.log u|) ≤ s * (2 * (u - 1)) :=
          mul_le_mul_of_nonneg_left hsq2 hs0.le
      _ ≤ _ := by rw [hval]; linarith

/-- **Scaled barrier** (memo §3.3, steps 1–2): the centered and scaled barrier at duration
`u = 1 + 2d/s²`. -/
theorem barrier_scaled_upper {s d m B : ℝ} (hs : 1 ≤ s) (hm : 0 ≤ m) (hB : 0 ≤ B)
    (hu : 0 ≤ 1 + 2 * d / s ^ 2) :
    s * (2 * s ^ 3 * Real.sqrt (1 + 2 * d / s ^ 2) + Real.sqrt (1 + 2 * d / s ^ 2) * s⁻¹ *
        (m + B * (Real.log (1 + s ^ 2 * |Real.log (1 + 2 * d / s ^ 2)|)) ^ ((2 : ℝ) / 3)) -
        2 * s ^ 3 - 2 * d * s) ≤
      -(s ^ 4 * (Real.sqrt (1 + 2 * d / s ^ 2) - 1) ^ 2) + (1 + |d| / s ^ 2) * (m + B) +
        2 * B * (3 * Real.sqrt |d| + 4 * |d| / s) := by
  set u := 1 + 2 * d / s ^ 2 with hu_def
  have hs0 : 0 < s := by linarith
  set r := Real.sqrt u with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg u
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu
  have hd : 2 * d * s ^ 2 = s ^ 4 * (u - 1) := by rw [hu_def]; field_simp; ring
  -- the logarithmic factor
  set ℓ := Real.sqrt |Real.log u|
  have hlog : (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3) ≤ 1 + 2 * (s * ℓ) := by
    have h0 : 0 ≤ s ^ 2 * |Real.log u| := by positivity
    have hlg := log_one_add_le_two_sqrt h0
    have hsq : Real.sqrt (s ^ 2 * |Real.log u|) = s * ℓ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs0.le]
    have hlnn : 0 ≤ Real.log (1 + s ^ 2 * |Real.log u|) := Real.log_nonneg (by linarith)
    refine (rpow_two_thirds_le_one_add hlnn).trans ?_
    linarith
  have hsl := sqrt_abs_log_bound hs hu
  rw [← hu_def] at hsl
  have hr1 : r ≤ 1 + |d| / s ^ 2 := by
    have h : r ≤ 1 + d / s ^ 2 := by
      rw [hr, Real.sqrt_le_left (by
        have : -(1 / 2 : ℝ) ≤ d / s ^ 2 := by
          have : 2 * d / s ^ 2 = 2 * (d / s ^ 2) := by ring
          linarith
        linarith)]
      have : u = 1 + 2 * (d / s ^ 2) := by rw [hu_def]; ring
      nlinarith [sq_nonneg (d / s ^ 2)]
    have : d / s ^ 2 ≤ |d| / s ^ 2 := div_le_div_of_nonneg_right (le_abs_self d) (by positivity)
    linarith
  have hmB : 0 ≤ m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3) := by
    have := Real.rpow_nonneg (Real.log_nonneg (by
      have : 0 ≤ s ^ 2 * |Real.log u| := by positivity
      linarith : (1 : ℝ) ≤ 1 + s ^ 2 * |Real.log u|)) ((2 : ℝ) / 3)
    positivity
  have hmain : s * (r * s⁻¹ * (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3))) ≤
      (1 + |d| / s ^ 2) * (m + B) + 2 * B * (3 * Real.sqrt |d| + 4 * |d| / s) := by
    have hss : s * (r * s⁻¹ * (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3))) =
        r * (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3)) := by
      field_simp
    rw [hss]
    have h1 : r * (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3)) ≤
        r * (m + B * (1 + 2 * (s * ℓ))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hr0
    have h2 : r * (m + B * (1 + 2 * (s * ℓ))) = r * (m + B) + 2 * B * (s * (r * ℓ)) := by ring
    have h3 : r * (m + B) ≤ (1 + |d| / s ^ 2) * (m + B) :=
      mul_le_mul_of_nonneg_right hr1 (by positivity)
    have h4 : 2 * B * (s * (r * ℓ)) ≤ 2 * B * (3 * Real.sqrt |d| + 4 * |d| / s) :=
      mul_le_mul_of_nonneg_left hsl (by positivity)
    linarith
  have hexp : s * (2 * s ^ 3 * r + r * s⁻¹ *
        (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3)) - 2 * s ^ 3 - 2 * d * s) =
      -(s ^ 4 * (r - 1) ^ 2) +
        s * (r * s⁻¹ * (m + B * (Real.log (1 + s ^ 2 * |Real.log u|)) ^ ((2 : ℝ) / 3))) := by
    have : s * (2 * d * s) = s ^ 4 * (r ^ 2 - 1) := by rw [hr2, ← hd]; ring
    linear_combination (-1 : ℝ) * this
  rw [hexp]
  linarith

/-- The parabolic penalty dominates `L |d| / 2` once `|d| ≥ L` and `s² ≥ L`. -/
theorem penalty_lower {s d L : ℝ} (hs : 1 ≤ s) (hu : 0 ≤ 1 + 2 * d / s ^ 2) (hL : 0 < L)
    (hdL : L ≤ |d|) (hsL : L ≤ s ^ 2) :
    L * |d| / 2 ≤ s ^ 4 * (Real.sqrt (1 + 2 * d / s ^ 2) - 1) ^ 2 := by
  set u := 1 + 2 * d / s ^ 2 with hu_def
  have hs2 : 0 < s ^ 2 := by positivity
  set r := Real.sqrt u
  have hr0 : 0 ≤ r := Real.sqrt_nonneg u
  have hr2 : r ^ 2 = u := Real.sq_sqrt hu
  have hd : d = s ^ 2 * (r ^ 2 - 1) / 2 := by rw [hr2, hu_def]; field_simp; ring
  -- `pen * (1 + r²)/2 ≥ d²`
  have hkey : d ^ 2 ≤ s ^ 4 * (r - 1) ^ 2 * ((1 + r ^ 2) / 2) := by
    rw [hd]
    have : 0 ≤ s ^ 4 * (r - 1) ^ 4 := by positivity
    nlinarith
  rcases le_total d 0 with hd0 | hd0
  · have hr1 : r ^ 2 ≤ 1 := by
      have : u ≤ 1 := by
        rw [hu_def]; have : 2 * d / s ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
          hs2.le
        linarith
      linarith
    have hpen : d ^ 2 ≤ s ^ 4 * (r - 1) ^ 2 := by
      have : 0 ≤ s ^ 4 * (r - 1) ^ 2 := by positivity
      nlinarith
    rw [abs_of_nonpos hd0] at hdL ⊢
    nlinarith
  · rw [abs_of_nonneg hd0] at hdL ⊢
    have hfac : (1 + r ^ 2) / 2 = (s ^ 2 + d) / s ^ 2 := by
      rw [hd]; field_simp; ring
    rw [hfac] at hkey
    have hpos : 0 < s ^ 2 + d := by linarith
    have h1 : d ^ 2 * s ^ 2 ≤ s ^ 4 * (r - 1) ^ 2 * (s ^ 2 + d) := by
      have := mul_le_mul_of_nonneg_right hkey hs2.le
      rwa [mul_assoc (s ^ 4 * (r - 1) ^ 2), div_mul_cancel₀ _ hs2.ne'] at this
    have h2 : L * d * (s ^ 2 + d) ≤ 2 * d ^ 2 * s ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hdL (by positivity : 0 ≤ d * s ^ 2),
        mul_le_mul_of_nonneg_right hsL (by positivity : 0 ≤ d ^ 2)]
    by_contra hcon
    push Not at hcon
    have : s ^ 4 * (r - 1) ^ 2 * (s ^ 2 + d) < L * d / 2 * (s ^ 2 + d) :=
      mul_lt_mul_of_pos_right hcon hpos
    nlinarith

end KPZIdentification.StationaryHorizon
