/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Slow variation and the tangent error at windows selected in derivative coordinates. -/

public section

namespace FPPLattice

open CurvatureVariance Set Filter

private theorem pow_shrink_log_bound :
    ∀ᶠ l : ℝ in atTop, 2 * Real.exp (-l) ≤ (7 * l) ^ (-50 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_exp_div_rpow_atTop 50).eventually_ge_atTop (2 * (7 : ℝ) ^ (50 : ℝ))] with l hl he
  rw [Real.exp_neg, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hl.le,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  have he' : 2 * (7 : ℝ) ^ (50 : ℝ) ≤ Real.exp l / l ^ (50 : ℝ) := he
  simpa only [mul_assoc] using (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mp he'

private theorem pow_shrink_sqrt_error {w l L : ℝ} (hL : 0 ≤ L)
    (hw : Real.exp (2 * l - L) ≤ w) (hw' : w ≤ 2 * Real.exp (2 * l - L)) :
    w * Real.exp (-l) ≤ 2 * Real.sqrt w * Real.exp (-(2 / 5) * L) ∧
      w ^ (1 / 10 : ℝ) * Real.exp ((l - L) * (4 / 5)) ≤
        Real.sqrt w * Real.exp (-(2 / 5) * L) := by
  have hw₀ : 0 < w := (Real.exp_pos _).trans_le hw
  have hs : Real.exp (l - L / 2) ≤ Real.sqrt w := by
    have hh := Real.sqrt_le_sqrt hw
    rwa [Real.sqrt_eq_rpow, ← Real.exp_mul, show (2 * l - L) * (1 / 2) = l - L / 2 by ring] at hh
  constructor
  · calc
      _ ≤ (2 * Real.exp (2 * l - L)) * Real.exp (-l) :=
        mul_le_mul_of_nonneg_right hw' (Real.exp_pos _).le
      _ = 2 * Real.exp (l - L / 2) * Real.exp (-L / 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        congr 2; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num))
        (Real.exp_le_exp.mpr (by linarith only [hL])) (Real.exp_pos _).le (by positivity)
  · have hh := Real.rpow_le_rpow (Real.exp_pos _).le hw (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.exp_mul] at hh
    calc
      _ = w ^ (1 / 10 : ℝ) *
          (Real.exp ((2 * l - L) * (2 / 5)) * Real.exp (-(2 / 5) * L)) := by
        rw [← Real.exp_add]
        congr 2; ring
      _ ≤ w ^ (1 / 10 : ℝ) * (w ^ (2 / 5 : ℝ) * Real.exp (-(2 / 5) * L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le) (by
          positivity)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add hw₀, Real.sqrt_eq_rpow]; norm_num

/-- A window with small derivative gap is slow, and the endpoint envelopes bound its error. -/
theorem pow_shrink_window_error (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ))) :
    ∀ᶠ l : ℝ in atTop, ∀ (n : ℕ) (x y L η C : ℝ), 2 ≤ n → Real.log n ≤ 7 * l →
      x ≤ y → |x| ≤ 3 / 2 → |y| ≤ 3 / 2 →
      deriv (slopeCost μ) y - deriv (slopeCost μ) x = 2 * Real.exp (-l) →
      0 ≤ L → 0 ≤ η → 0 ≤ C →
      let w := (n : ℝ) * (y - x)
      Real.exp (2 * l - L) ≤ w → w ≤ 2 * Real.exp (2 * l - L) →
      (∀ s ∈ ({x, y} : Set ℝ), envelopeB μ (1 / 10) 1 n s ≤
        Real.sqrt (2 * η * w) + C * w ^ (1 / 10 : ℝ) * Real.exp ((l - L) * (4 / 5))) →
      let t := (x + y) / 2
      |t| ≤ 3 / 2 ∧ PowSlowWindow n t w μ ∧ 0 ≤ powErrorScale μ n t w ∧
        powErrorScale μ n t w ≤ (4 + 2 * C) * Real.sqrt w *
          (Real.sqrt η + Real.exp (-(2 / 5) * L)) := by
  filter_upwards [pow_shrink_log_bound] with l hl n x y L η C hn hnlog hxy hx hy hgap hL hη hC w hw
    hw' hB t
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnlog₀ := Real.log_pos hn₁
  have hw₀ : 0 < w := (Real.exp_pos _).trans_le hw
  have hdelt : w / (2 * n) = (y - x) / 2 := by dsimp [w]; field_simp
  have hleft : t - w / (2 * n) = x := by rw [hdelt]; dsimp [t]; ring
  have hright : t + w / (2 * n) = y := by rw [hdelt]; dsimp [t]; ring
  have hxt : x ≤ t := by dsimp [t]; linarith only [hxy]
  have hty : t ≤ y := by dsimp [t]; linarith only [hxy]
  have hgx := hm hxt
  have hgy := hm hty
  have hslow : PowSlowWindow n t w μ := by
    refine ⟨hn, fun u hu => ?_⟩
    have hx' : x ≤ t + u := by linarith only [hleft, (abs_le.mp hu).1]
    have hy' : t + u ≤ y := by linarith only [hright, (abs_le.mp hu).2]
    have hgx' := hm hx'
    have hgy' := hm hy'
    have hb : |deriv (slopeCost μ) (t + u) - deriv (slopeCost μ) t| ≤ 2 * Real.exp (-l) :=
      abs_le.mpr ⟨by linarith only [hgx', hgy, hgap], by linarith only [hgy', hgx, hgap]⟩
    exact hb.trans (hl.trans (Real.rpow_le_rpow_of_nonpos hnlog₀ hnlog (by norm_num)))
  have ht : |t| ≤ 3 / 2 :=
    abs_le.mpr ⟨(abs_le.mp hx).1.trans hxt, hty.trans (abs_le.mp hy).2⟩
  have hx' := reg_deriv_supporting_slope μ (hd x) t
  have hy' := reg_deriv_supporting_slope μ (hd y) t
  have ht' := reg_deriv_supporting_slope μ (hd t) x
  have hab : 0 ≤ w / (2 * n) := by positivity
  have hrel₁ : t - x = w / (2 * n) := by linarith only [hleft]
  have hrel₂ : t - y = -(w / (2 * n)) := by linarith only [hright]
  rw [hrel₁] at hx'
  rw [hrel₂, mul_neg] at hy'
  rw [show x - t = -(w / (2 * n)) by linarith only [hleft], mul_neg] at ht'
  have hexcess : max (slopeCost μ x - slopeCost μ t + deriv (slopeCost μ) t * (w / (2 * n)))
      (slopeCost μ y - slopeCost μ t - deriv (slopeCost μ) t * (w / (2 * n))) ≤
      2 * Real.exp (-l) * (w / (2 * n)) := by
    apply max_le
    · have h := mul_le_mul_of_nonneg_right
        (show deriv (slopeCost μ) t - deriv (slopeCost μ) x ≤ 2 * Real.exp (-l) by
          linarith only [hgy, hgap]) hab
      linarith only [hx', h]
    · have h := mul_le_mul_of_nonneg_right
        (show deriv (slopeCost μ) y - deriv (slopeCost μ) t ≤ 2 * Real.exp (-l) by
          linarith only [hgx, hgap]) hab
      linarith only [hy', h]
  have hE : (n : ℝ) * (2 * Real.exp (-l) * (w / (2 * n))) = w * Real.exp (-l) := by
    field_simp
  refine ⟨ht, hslow, ?_, ?_⟩
  · rw [powErrorScale, hleft, hright]
    have hmax : 0 ≤ max (slopeCost μ x - slopeCost μ t + deriv (slopeCost μ) t * (w / (2 * n)))
        (slopeCost μ y - slopeCost μ t - deriv (slopeCost μ) t * (w / (2 * n))) :=
      le_max_of_le_left (by linarith only [ht'])
    have henv (s : ℝ) : 0 ≤ envelopeB μ (1 / 10) 1 n s :=
      (scaleRA_spec μ zero_lt_one hn₀ s).1.le.trans
        (scaleRA_le_envelopeB μ (by norm_num) zero_lt_one hn₁.le s)
    exact add_nonneg (add_nonneg (mul_nonneg hn₀.le hmax) (henv x)) (henv y)
  · rw [powErrorScale, hleft, hright]
    have hE' := mul_le_mul_of_nonneg_left hexcess hn₀.le
    rw [hE] at hE'
    obtain ⟨htan, henv⟩ := pow_shrink_sqrt_error hL hw hw'
    have hxB := hB x (by simp)
    have hyB := hB y (by simp)
    have h := mul_le_mul_of_nonneg_left henv hC
    rw [← mul_assoc, ← mul_assoc] at h
    have hsmall : Real.sqrt (2 * η * w) ≤ 2 * Real.sqrt w * Real.sqrt η := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * η), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hs : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hs
        (mul_nonneg (Real.sqrt_nonneg η) (Real.sqrt_nonneg w))]
    have hnonneg : 0 ≤ 2 * C * Real.sqrt w * Real.sqrt η := by positivity
    have hnonneg' : 0 ≤ 2 * Real.sqrt w * Real.exp (-(2 / 5) * L) := by positivity
    nlinarith only [hE', hxB, hyB, htan, h, hsmall, hnonneg, hnonneg']

end FPPLattice
