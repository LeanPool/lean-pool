/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.ScScale.Rough
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing

/-! Scale comparisons for the collision error and the fourth-power estimate. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

theorem regGain_scale_bounds (μ : PtNorm 1) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s →
        r ≤ scaleR μ s t ∧ scaleR μ s t ≤ K * Real.sqrt s := by
  obtain ⟨r, K, hr, hK, hrough⟩ := scaleRA_rough μ
  refine ⟨r, 2 * K, hr, by positivity, fun t ht s hs => ?_⟩
  have hh := hrough t (ht.trans (by norm_num)) 1 s le_rfl (zero_lt_one.trans_le hs)
  rw [scaleRA_one, one_pow, one_mul, mul_one] at hh
  refine ⟨hh.1, hh.2.trans ?_⟩
  have hsq : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr hs
  nlinarith only [mul_le_mul_of_nonneg_left hsq hK.le]

/-- A tail of order (n^{-2}) takes at most half the collision mass per column. -/
theorem regGain_exception_le {A K c θ x Q : ℝ}
    (hA : 0 < A) (_hK : 0 < K) (hc : 0 < c) (hθ : 0 ≤ θ)
    (hx : 1 ≤ x) (hQ : 0 < Q) (hQmax : Q ≤ K * Real.sqrt x)
    (hlarge : 2 * A * K ^ 2 / c ≤ x) :
    A * x ^ (-(2 : ℝ)) ≤ (c * x ^ θ / Q ^ 2) / 2 := by
  have hx₀ := zero_lt_one.trans_le hx
  have hq := pow_le_pow_left₀ hQ.le hQmax 2
  rw [mul_pow, Real.sq_sqrt hx₀.le] at hq
  have hpow : 1 ≤ x ^ θ := Real.one_le_rpow hx hθ
  have hleft : 2 * A * Q ^ 2 ≤ c * x ^ 2 := calc
    _ ≤ 2 * A * (K ^ 2 * x) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (2 * A * K ^ 2) * x := by ring
    _ ≤ (x * c) * x := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hlarge) hx₀.le
    _ = _ := by ring
  have hmid := mul_le_mul_of_nonneg_right hpow (show 0 ≤ c * x ^ 2 by positivity)
  rw [one_mul] at hmid
  have hr := hleft.trans hmid
  rw [Real.rpow_neg hx₀.le, Real.rpow_ofNat, ← div_eq_mul_inv, div_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hx₀) (by positivity)).2
  convert hr using 1 <;> ring

/-- The two variance inequalities and a collision lower bound yield the improved scale power. -/
theorem regGain_power_from_variance {k C d τ x b Q S W : ℝ}
    (hk : 0 < k) (hC : 0 < C) (hd : 0 < d)
    (hx : 0 < x) (hb : 0 < b) (hQ : 0 < Q)
    (hwidth : b ≤ x ^ (τ / 4))
    (hcollision : d * x ^ (1 + τ) / Q ^ 2 ≤ S)
    (hvar : k * S / b ^ 2 ≤ W) (hupper : W ≤ (C * Q) ^ 2) :
    (k * d / C ^ 2) ^ (1 / 4 : ℝ) * x ^ (1 / 4 + τ / 8) ≤ Q := by
  have hcorr := (div_le_iff₀ (sq_pos_of_pos hQ)).1 hcollision
  have hw := (div_le_iff₀ (sq_pos_of_pos hb)).1 (hvar.trans hupper)
  have hraw : k * d * x ^ (1 + τ) ≤ b ^ 2 * C ^ 2 * Q ^ 4 := calc
    _ = k * (d * x ^ (1 + τ)) := by ring
    _ ≤ k * (S * Q ^ 2) := mul_le_mul_of_nonneg_left hcorr hk.le
    _ = (k * S) * Q ^ 2 := by ring
    _ ≤ ((C * Q) ^ 2 * b ^ 2) * Q ^ 2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring
  have hbpow := pow_le_pow_left₀ hb.le hwidth 2
  rw [← Real.rpow_natCast (x ^ (τ / 4)) 2, ← Real.rpow_mul hx.le] at hbpow
  have hbpow' : b ^ 2 ≤ x ^ (τ / 2) := by
    convert hbpow using 1
    push_cast
    ring_nf
  have hbig := hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbpow' (sq_nonneg C)) (pow_nonneg hQ.le 4))
  have hr : k * d * x ^ (1 + τ / 2) ≤ C ^ 2 * Q ^ 4 := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hx (τ / 2))).1
    calc
      _ = k * d * x ^ (1 + τ) := by
        rw [mul_assoc (k * d), ← Real.rpow_add hx]
        congr 1
        ring_nf
      _ ≤ _ := by convert hbig using 1; ring
  have hscaled : k * d / C ^ 2 * x ^ (1 + τ / 2) ≤ Q ^ 4 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (sq_pos_of_pos hC)).2 (by simpa only [mul_comm (Q ^ 4)] using hr)
  have hroot := (Real.rpow_inv_le_iff_of_pos
    (mul_nonneg (by positivity : 0 ≤ k * d / C ^ 2) (Real.rpow_nonneg hx.le _)) hQ.le
    (show (0 : ℝ) < 4 by norm_num)).2 (by simpa only [Real.rpow_ofNat] using hscaled :
      k * d / C ^ 2 * x ^ (1 + τ / 2) ≤ Q ^ (4 : ℝ))
  have hpow : (x ^ (1 + τ / 2)) ^ ((4 : ℝ)⁻¹) = x ^ (1 / 4 + τ / 8) := by
    rw [← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), hpow, inv_eq_one_div] at hroot
  exact hroot

/-- Monotonicity transfers the integer power bound to real lengths. -/
theorem regGain_real_lengths (μ : PtNorm 1) {β a r : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hr : 0 < r)
    (hsmall : ∀ t : ℝ, |t| ≤ 1 → r ≤ scaleR μ 1 t)
    (N : ℕ) (hnat : ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n → a * (n : ℝ) ^ β ≤ scaleR μ n t) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℝ, 1 ≤ s → c * s ^ β ≤ scaleR μ s t := by
  let L : ℝ := max 2 (N : ℝ)
  have hL₂ : 2 ≤ L := le_max_left _ _
  have hL : 0 < L := (by norm_num : (0 : ℝ) < 2).trans_le hL₂
  let c := min (a * (1 / 2 : ℝ) ^ β) (r / L ^ β)
  have hc : 0 < c := lt_min (mul_pos ha (by positivity))
    (div_pos hr (Real.rpow_pos_of_pos hL _))
  refine ⟨c, hc, fun t ht s hs => ?_⟩
  have hs₀ := zero_lt_one.trans_le hs
  by_cases hlarge : L ≤ s
  · have hs₂ := hL₂.trans hlarge
    have hfloor : s / 2 ≤ (⌊s⌋₊ : ℝ) := by
      linarith only [Nat.lt_floor_add_one s, hs₂]
    have hn₁ : (1 : ℝ) ≤ (⌊s⌋₊ : ℝ) := by linarith only [hs₂, hfloor]
    have hn : N ≤ ⌊s⌋₊ := Nat.le_floor ((le_max_right (2 : ℝ) (N : ℝ)).trans hlarge)
    calc
      c * s ^ β ≤ (a * (1 / 2 : ℝ) ^ β) * s ^ β :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs₀.le _)
      _ = a * (s / 2) ^ β := by
        rw [mul_assoc, ← Real.mul_rpow (by norm_num) hs₀.le,
          show (1 / 2 : ℝ) * s = s / 2 by ring]
      _ ≤ a * (⌊s⌋₊ : ℝ) ^ β :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfloor hβ) ha.le
      _ ≤ scaleR μ (⌊s⌋₊ : ℝ) t := hnat t ht _ hn
      _ ≤ scaleR μ s t := scaleR_mono μ (zero_lt_one.trans_le hn₁) (Nat.floor_le hs₀.le) t
  · calc
      c * s ^ β ≤ r / L ^ β * L ^ β := mul_le_mul (min_le_right _ _)
        (Real.rpow_le_rpow hs₀.le (le_of_not_ge hlarge) hβ) (by positivity) (by positivity)
      _ = r := div_mul_cancel₀ _ (Real.rpow_pos_of_pos hL _).ne'
      _ ≤ scaleR μ 1 t := hsmall t ht
      _ ≤ scaleR μ s t := scaleR_mono μ zero_lt_one hs t

end FPPLattice
