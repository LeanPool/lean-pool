/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rounding the length of the endpoint replacement and extracting its power-rate bound. -/

public section

namespace FPPCurvature

/-- Choose a positive, whole-layer replacement length just above (vr). -/
theorem compact_replacement_length {L r v : ℝ} (hL : 0 < L) (hr : 0 < r) (hv : 0 ≤ v) :
    ∃ m : ℕ, 0 < m ∧ v ≤ ((m : ℝ) * L) / r ∧ ((m : ℝ) * L) / r ≤ v + L / r := by
  let m := max 1 ⌈v * r / L⌉₊
  have hm : 0 < m := (show 0 < (1 : ℕ) by decide).trans_le (le_max_left ..)
  have hlo : v * r / L ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right ..)
  have hhi : (m : ℝ) ≤ v * r / L + 1 := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (le_add_of_nonneg_left (by positivity))
      (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨m, hm, (le_div_iff₀ hr).mpr ((div_le_iff₀ hL).mp hlo), ?_⟩
  apply (div_le_iff₀ hr).mpr
  have hh := mul_le_mul_of_nonneg_right hhi hL.le
  rw [add_mul, div_mul_cancel₀ _ hr.ne']
  simpa only [add_mul, div_mul_cancel₀ _ hL.ne', one_mul] using hh

/-- The factor from iterated speed is absorbed by (Q_l/Q_r) in the endpoint cost. -/
theorem compact_replacement_power {x γ p : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hγ : 0 ≤ γ)
    (hp : 1 ≤ p) (hγp : γ * p ≤ 1 / 20) :
    (1 + 1 / x) ^ (γ * p) * x ^ (1 / 10 : ℝ) ≤
      (2 : ℝ) ^ (γ * p) * x ^ (1 / 20 : ℝ) := by
  have hgp : 0 ≤ γ * p := mul_nonneg hγ (zero_le_one.trans hp)
  have he : 1 + 1 / x ≤ 2 / x := by
    apply (le_div_iff₀ hx).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hx.ne']
    linarith
  calc
    _ ≤ (2 / x) ^ (γ * p) * x ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) he hgp) (by positivity)
    _ = (2 : ℝ) ^ (γ * p) * x ^ ((1 / 10 : ℝ) - γ * p) := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, Real.rpow_sub hx]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx' (by linarith))
      (by positivity)

/-- Bound the profile contribution and both errors after a change of endpoint by one local width. -/
theorem compact_replacement_loss {W H Qr Ql E D C ε γ p x U V : ℝ}
    (hW : 0 < W) (hH : 0 ≤ H) (hQ : 0 < Qr) (hq : 0 < Ql)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hx : 0 < x) (hx' : x ≤ 1) (hγ : 0 ≤ γ) (hp : 1 ≤ p) (hγp : γ * p ≤ 1 / 20)
    (hscale : Ql ≤ D * x ^ (1 / 10 : ℝ) * Qr)
    (hspeed : |U| / W ≤ H * (1 + 1 / x) ^ γ) (hmove : |V - U| ≤ W) :
    (1 + ε) * C * (1 + |V| / W) ^ p * Ql + 2 * E * (1 + 1 / x) ^ γ * Ql ≤
      (((1 + ε) * C * (2 + H) ^ p + 2 * E) * D * (2 : ℝ) ^ (γ * p)) *
        x ^ (1 / 20 : ℝ) * Qr := by
  let a := 1 + 1 / x
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have haγ : 1 ≤ a ^ γ := Real.one_le_rpow ha hγ
  have hv : |V| / W ≤ |U| / W + 1 := by
    apply (div_le_iff₀ hW).mpr
    rw [add_mul, div_mul_cancel₀ _ hW.ne', one_mul]
    have hh := abs_add_le U (V - U)
    rw [show U + (V - U) = V by ring] at hh
    exact hh.trans (add_le_add le_rfl hmove)
  have hfac : 1 + |V| / W ≤ (2 + H) * a ^ γ := by
    nlinarith only [hv, hspeed, haγ]
  have hfac' : (1 + |V| / W) ^ p ≤ (2 + H) ^ p * a ^ (γ * p) := by
    refine (Real.rpow_le_rpow (by positivity) hfac (zero_le_one.trans hp)).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 + H) (by positivity : 0 ≤ a ^ γ),
      ← Real.rpow_mul (by positivity : 0 ≤ a)]
  have he' : a ^ γ ≤ a ^ (γ * p) :=
    Real.rpow_le_rpow_of_exponent_le ha (le_mul_of_one_le_right hγ hp)
  change (1 + ε) * C * (1 + |V| / W) ^ p * Ql + 2 * E * a ^ γ * Ql ≤ _
  calc
    _ ≤ (1 + ε) * C * ((2 + H) ^ p * a ^ (γ * p)) * Ql + 2 * E * a ^ (γ * p) * Ql := by
      exact add_le_add (by gcongr) (by gcongr)
    _ = ((1 + ε) * C * (2 + H) ^ p + 2 * E) * a ^ (γ * p) * Ql := by ring
    _ ≤ ((1 + ε) * C * (2 + H) ^ p + 2 * E) *
        a ^ (γ * p) * (D * x ^ (1 / 10 : ℝ) * Qr) := by gcongr
    _ = (((1 + ε) * C * (2 + H) ^ p + 2 * E) * D) *
        (a ^ (γ * p) * x ^ (1 / 10 : ℝ)) * Qr := by ring
    _ ≤ (((1 + ε) * C * (2 + H) ^ p + 2 * E) * D) *
        ((2 : ℝ) ^ (γ * p) * x ^ (1 / 20 : ℝ)) * Qr := by
      apply mul_le_mul_of_nonneg_right _ hQ.le
      exact mul_le_mul_of_nonneg_left (compact_replacement_power hx hx' hγ hp hγp) (by positivity)
    _ = _ := by ring

end FPPCurvature
