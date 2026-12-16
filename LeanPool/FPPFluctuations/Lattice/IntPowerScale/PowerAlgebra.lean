/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real powers for the lattice scale tests

The test radius (k s^{(p-1)/(2p-1)}) has displacement
(k^2/s^{1/(2p-1)}). At this radius the power model of the scale equation
has a coefficient independent of (s).
-/

public section

namespace FPPLattice

private theorem int_powerExponent_den_pos {p : ℝ} (hp : 1 < p) : 0 < 2 * p - 1 := by
  linarith only [hp]

private theorem int_powerRadius_displacement_eq {p s k : ℝ} (hp : 1 < p)
    (hs : 0 < s) :
    (k * s ^ ((p - 1) / (2 * p - 1))) ^ 2 / s =
      k ^ 2 / s ^ (2 * p - 1)⁻¹ := by
  have hq := int_powerExponent_den_pos hp
  have he : 1 - (p - 1) / (2 * p - 1) * 2 = (2 * p - 1)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hq.ne').2
    rw [sub_mul, one_mul, mul_right_comm _ (2 : ℝ) (2 * p - 1), div_mul_cancel₀ _ hq.ne']
    ring
  have htwo := Real.rpow_mul_natCast hs.le ((p - 1) / (2 * p - 1)) 2
  rw [Nat.cast_ofNat] at htwo
  rw [← he, Real.rpow_sub hs, Real.rpow_one, htwo, mul_pow]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hs _).ne']

theorem int_powerRadius_displacement_le {p s k u₀ : ℝ} (hp : 1 < p) (hu₀ : 0 < u₀)
    (hs : 0 < s) (hlarge : (k ^ 2 / u₀) ^ (2 * p - 1) ≤ s) :
    (k * s ^ ((p - 1) / (2 * p - 1))) ^ 2 / s ≤ u₀ := by
  have hq := int_powerExponent_den_pos hp
  have hbase : 0 ≤ k ^ 2 / u₀ := div_nonneg (sq_nonneg _) hu₀.le
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hlarge (inv_nonneg.mpr hq.le)
  rw [Real.rpow_rpow_inv hbase hq.ne'] at h
  rw [int_powerRadius_displacement_eq hp hs]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hs _)).2
  exact (div_le_iff₀ hu₀).1 h |>.trans_eq (mul_comm _ _)

theorem int_powerRadius_model {p s k : ℝ} (hp : 1 < p) (hs : 0 < s) (hk : 0 < k) :
    s * ((k * s ^ ((p - 1) / (2 * p - 1))) ^ 2 / s) ^ p =
      k ^ (2 * p - 1) * (k * s ^ ((p - 1) / (2 * p - 1))) := by
  have hq := int_powerExponent_den_pos hp
  have hse : 1 - (2 * p - 1)⁻¹ * p = (p - 1) / (2 * p - 1) := by
    field_simp [hq.ne']
    ring
  have hke : (2 : ℝ) * p = (2 * p - 1) + 1 := by ring
  have hkpow : (k ^ 2) ^ p = k ^ (2 * p - 1) * k := by
    rw [← Real.rpow_natCast_mul hk.le 2 p, Nat.cast_ofNat]
    exact (congrArg (fun e : ℝ => k ^ e) hke).trans (Real.rpow_add_one hk.ne' _)
  rw [int_powerRadius_displacement_eq hp hs,
    Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hs.le _), hkpow,
    ← Real.rpow_mul hs.le, ← hse, Real.rpow_sub hs, Real.rpow_one]
  ring

theorem int_powerRadius_coefficient {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    b * (b⁻¹ ^ (2 * p - 1)⁻¹) ^ (2 * p - 1) = 1 := by
  rw [Real.rpow_inv_rpow (inv_nonneg.mpr hb.le) (int_powerExponent_den_pos hp).ne',
    mul_inv_cancel₀ hb.ne']

end FPPLattice

end
