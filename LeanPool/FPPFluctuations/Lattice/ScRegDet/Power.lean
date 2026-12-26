/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import LeanPool.FPPFluctuations.Frozen.Lattice.ScaleRUnique
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From scale growth to a bound on second differences

The deterministic power estimates in the proof of Theorem B in the pinned
`scales.tex`, lines 640–650.
-/

public section

namespace FPPLattice

open CurvatureVariance

/-- Monotonicity transfers the integer scale estimate to all sufficiently large real lengths. -/
theorem scaleR_ge_rpow_of_nat (μ : PtNorm 1) {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (n₀ : ℕ)
    (hR : ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 → c * (n : ℝ) ^ β ≤ scaleR μ n t) :
    ∃ c' s₀ : ℝ, 0 < c' ∧ 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → ∀ t : ℝ, |t| ≤ 2 →
      c' * s ^ β ≤ scaleR μ s t := by
  refine ⟨c * (1 / 2 : ℝ) ^ β, max 2 (n₀ : ℝ), by positivity,
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), ?_⟩
  intro s hs t ht
  have hs₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have hs₀ : 0 ≤ s := by linarith only [hs₂]
  have hfloor : s / 2 ≤ (⌊s⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one s, hs₂]
  have hfloor_pos : 0 < (⌊s⌋₊ : ℝ) := by linarith only [hfloor, hs₂]
  have hn : n₀ ≤ ⌊s⌋₊ := Nat.le_floor ((le_max_right _ _).trans hs)
  calc
    c * (1 / 2 : ℝ) ^ β * s ^ β = c * (s / 2) ^ β := by
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) hs₀]
      congr 2
      ring
    _ ≤ c * (⌊s⌋₊ : ℝ) ^ β :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfloor hβ) hc.le
    _ ≤ scaleR μ (⌊s⌋₊ : ℝ) t := hR _ hn t ht
    _ ≤ scaleR μ s t := scaleR_mono μ hfloor_pos (Nat.floor_le hs₀) t

/-- Isolate the positive second difference in the scale inequality. -/
private theorem scRegDet_power_bound {u d a β : ℝ} (hu : 0 < u) (hd : 0 < d)
    (ha : 0 < a) (hβ : β < 1 / 2) (h : a * (u / d ^ 2) ^ β ≤ u / d) :
    d ≤ a⁻¹ ^ (1 - 2 * β)⁻¹ * u ^ ((1 - β) / (1 - 2 * β)) := by
  have hp : 0 < 1 - 2 * β := by linarith only [hβ]
  have huβ := Real.rpow_pos_of_pos hu β
  have hdβ := Real.rpow_pos_of_pos hd (2 * β)
  rw [Real.div_rpow hu.le (sq_nonneg d), ← Real.rpow_two d, ← Real.rpow_mul hd.le,
    ← mul_div_assoc] at h
  have hmul := (div_le_div_iff₀ hdβ hd).mp h
  have hscaled : d * (a * u ^ β) ≤ (u * d ^ (2 * β)) := by
    simpa only [mul_comm d] using hmul
  have hquot := (le_div_iff₀ (mul_pos ha huβ)).mpr hscaled
  have hcancel := div_le_div_of_nonneg_right hquot hdβ.le
  have hdz : d / d ^ (2 * β) = d ^ (1 - 2 * β) := by
    rw [Real.rpow_sub hd, Real.rpow_one]
  rw [hdz] at hcancel
  have hrhs : u * d ^ (2 * β) / (a * u ^ β) / d ^ (2 * β) = a⁻¹ * u ^ (1 - β) := by
    rw [Real.rpow_sub hu, Real.rpow_one]
    field_simp [ha.ne', huβ.ne', hdβ.ne']
  rw [hrhs] at hcancel
  have hroot := (Real.le_rpow_inv_iff_of_pos hd.le (by positivity) hp).2 hcancel
  rw [Real.mul_rpow (inv_nonneg.mpr ha.le) (Real.rpow_nonneg hu.le _),
    ← Real.rpow_mul hu.le, ← div_eq_mul_inv] at hroot
  exact hroot

/-- A lower power bound for the fluctuation scale bounds the second difference from above. -/
theorem secondDiff_le_rpow_of_scaleR_ge_rpow (μ : PtNorm 1) {β c : ℝ} (hβ : 0 ≤ β)
    (hβ' : β < 1 / 2) (hc : 0 < c) (n₀ : ℕ)
    (hR : ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, |t| ≤ 2 → c * (n : ℝ) ^ β ≤ scaleR μ n t) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 2 → ∀ u : ℝ, 0 < u → u ≤ 1 →
      secondDiff μ t u ≤ C * u ^ ((1 - β) / (1 - 2 * β)) := by
  obtain ⟨a, s₀, ha, hs₀, hscale⟩ := scaleR_ge_rpow_of_nat μ hβ hc n₀ hR
  let L : ℝ := max 1 (μ.val (pt2 0 1))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let u₁ : ℝ := 1 / (L ^ 2 * s₀)
  have hu₁ : 0 < u₁ := div_pos zero_lt_one (mul_pos (sq_pos_of_pos hL) (zero_lt_one.trans_le hs₀))
  let e : ℝ := (1 - β) / (1 - 2 * β)
  have hp : 0 < 1 - 2 * β := by linarith only [hβ']
  have he : 1 ≤ e := (le_div_iff₀ hp).mpr (by linarith only [hβ])
  let A : ℝ := a⁻¹ ^ (1 - 2 * β)⁻¹
  let B : ℝ := L * u₁ ^ (1 - e)
  have hA : 0 < A := Real.rpow_pos_of_pos (inv_pos.mpr ha) _
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  intro t ht u hu _hu_le
  change secondDiff μ t u ≤ max A B * u ^ e
  have hpow : 0 ≤ u ^ e := Real.rpow_nonneg hu.le _
  have hLip : secondDiff μ t u ≤ L * u := by
    simpa only [abs_of_pos hu] using (secondDiff_le_mul_abs μ t u).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (μ.val (pt2 0 1))) (abs_nonneg u))
  rcases (secondDiff_nonneg μ t u).eq_or_lt with hz | hd
  · rw [← hz]
    exact mul_nonneg (hA.le.trans (le_max_left _ _)) hpow
  by_cases hsmall : u ≤ u₁
  · let d := secondDiff μ t u
    have hs : s₀ ≤ u / d ^ 2 := by
      have hquad : d ^ 2 ≤ (L * u) ^ 2 := pow_le_pow_left₀ hd.le hLip 2
      have hlength : u * (L ^ 2 * s₀) ≤ 1 :=
        (le_div_iff₀ (mul_pos (sq_pos_of_pos hL) (zero_lt_one.trans_le hs₀))).mp hsmall
      apply (le_div_iff₀ (sq_pos_of_pos hd)).mpr
      calc
        s₀ * d ^ 2 ≤ s₀ * (L * u) ^ 2 :=
          mul_le_mul_of_nonneg_left hquad (zero_le_one.trans hs₀)
        _ = u * (u * (L ^ 2 * s₀)) := by ring
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left hlength hu.le
        _ = u := mul_one _
    have hroot := scaleR_unique μ (div_pos hu (sq_pos_of_pos hd)) t (u / d)
      (div_pos hu hd) (mul_secondDiff_sq_div_eq μ t hu hd)
    have hbound := hscale _ hs t ht
    rw [← hroot] at hbound
    exact (scRegDet_power_bound hu hd ha hβ' hbound).trans
      (mul_le_mul_of_nonneg_right (le_max_left A B) hpow)
  · have htail : u ^ (1 - e) ≤ u₁ ^ (1 - e) :=
      Real.rpow_le_rpow_of_nonpos hu₁ (le_of_not_ge hsmall) (sub_nonpos.mpr he)
    calc
      secondDiff μ t u ≤ L * u := hLip
      _ = L * (u ^ (1 - e) * u ^ e) := by
        rw [← Real.rpow_add hu, sub_add_cancel, Real.rpow_one]
      _ ≤ B * u ^ e := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htail hpow) hL.le
      _ ≤ max A B * u ^ e := mul_le_mul_of_nonneg_right (le_max_right A B) hpow

end FPPLattice
