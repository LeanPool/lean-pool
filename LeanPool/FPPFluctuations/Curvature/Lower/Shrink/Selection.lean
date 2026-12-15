/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowTree.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.RegFlat.Support
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Selection of the integer length and estimates for the error at the selected window
(pl:1719–1724).
-/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set Filter
open scoped Topology

/-- The chosen integer length has logarithm comparable to the window parameter. -/
theorem shrink_selected_length (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ l : ℝ in atTop, ∀ L u : ℝ, L ≤ l / 2 → c * Real.exp (-4 * l) ≤ u → u ≤ C →
      let n := ⌈Real.exp (2 * l - L) / u⌉₊
      2 ≤ n ∧ l ≤ Real.log n ∧ (L ≥ 0 → Real.log n ≤ 7 * l) ∧
        Real.exp (2 * l - L) ≤ (n : ℝ) * u ∧ (n : ℝ) * u ≤ 2 * Real.exp (2 * l - L) ∧
        (L ≥ 0 → (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) * u) := by
  filter_upwards [eventually_ge_atTop (max 2 (2 * Real.log C)),
    (Real.tendsto_exp_atTop.eventually_ge_atTop (2 / c))] with l hl hcl L u hL hu hu'
  have hl₂ : 2 ≤ l := (le_max_left ..).trans hl
  have hl₄ : Real.log C ≤ l / 2 := by
    have hlog := (le_max_right (2 : ℝ) (2 * Real.log C)).trans hl
    linarith only [hlog]
  have hu₀ : 0 < u := (mul_pos hc (Real.exp_pos _)).trans_le hu
  let W := Real.exp (2 * l - L)
  let n := ⌈W / u⌉₊
  have h4 : C ≤ Real.exp (l / 2) := by
    rw [← Real.exp_log hC]
    exact Real.exp_le_exp.mpr hl₄
  have hlow : Real.exp l * u ≤ W := by
    calc
      _ ≤ Real.exp l * Real.exp (l / 2) :=
        mul_le_mul_of_nonneg_left (hu'.trans h4) (Real.exp_pos _).le
      _ ≤ W := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hL])
  have hn := Nat.le_ceil (W / u)
  change W / u ≤ (n : ℝ) at hn
  have hW := (div_le_iff₀ hu₀).mp hn
  have hel : Real.exp l ≤ (n : ℝ) := le_of_mul_le_mul_right (hlow.trans hW) hu₀
  have h2 : (2 : ℝ) ≤ Real.exp l := by linarith only [Real.add_one_le_exp l, hl₂]
  have hn₂ : 2 ≤ n := by exact_mod_cast h2.trans hel
  have hn₀ : (0 : ℝ) < n := (Real.exp_pos _).trans_le hel
  have hlog := (Real.le_log_iff_exp_le hn₀).mpr hel
  have huW : u ≤ W := by
    have h1 : 1 ≤ Real.exp l := Real.one_le_exp (by linarith only [hl₂])
    exact (le_mul_of_one_le_left hu₀.le h1).trans hlow
  have hW' : (n : ℝ) * u ≤ 2 * W := by
    have hceil := (Nat.ceil_lt_add_one (div_nonneg (Real.exp_pos _).le hu₀.le) : (n : ℝ) < W / u +
      1)
    have h' := mul_le_mul_of_nonneg_right hceil.le hu₀.le
    rw [add_mul, div_mul_cancel₀ _ hu₀.ne', one_mul] at h'
    linarith only [h', huW]
  have hup (hL₀ : 0 ≤ L) : Real.log n ≤ 7 * l := by
    apply (Real.log_le_iff_le_exp hn₀).mpr
    apply le_of_mul_le_mul_right _ hu₀
    calc
      (n : ℝ) * u ≤ 2 * W := hW'
      _ ≤ 2 * Real.exp (2 * l) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hL₀])) (by norm_num)
      _ ≤ Real.exp (7 * l) * u := by
        have hce := (div_le_iff₀ hc).mp hcl
        have h := mul_le_mul_of_nonneg_right hce (Real.exp_pos (2 * l)).le
        calc
          _ ≤ Real.exp l * c * Real.exp (2 * l) := h
          _ = Real.exp (7 * l) * (c * Real.exp (-4 * l)) := by
            rw [mul_comm (Real.exp l) c, mul_assoc, ← Real.exp_add,
              mul_comm (Real.exp (7 * l)) _, mul_assoc, ← Real.exp_add]
            congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
  refine ⟨hn₂, hlog, hup, hW, hW', fun hL₀ => ?_⟩
  rw [Real.rpow_def_of_pos hn₀]
  exact (Real.exp_le_exp.mpr (by linarith only [hup hL₀, hL, hl₂])).trans hW

private theorem shrink_log_bound :
    ∀ᶠ l : ℝ in atTop, 2 * Real.exp (-l) ≤ (7 * l) ^ (-40 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_exp_div_rpow_atTop 40).eventually_ge_atTop (2 * (7 : ℝ) ^ (40 : ℝ))] with l hl he
  rw [Real.exp_neg, Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 7) hl.le,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  have he' : 2 * (7 : ℝ) ^ (40 : ℝ) ≤ Real.exp l / l ^ (40 : ℝ) := he
  simpa only [mul_assoc] using (le_div_iff₀ (Real.rpow_pos_of_pos hl _)).mp he'

private theorem shrink_sqrt_error {w l L : ℝ} (hL : 0 ≤ L)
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

/-- The selected window satisfies the obstruction conditions and its endpoint errors control
the full error scale, quantitatively as in pl:1724 and pl:1743–1745. -/
theorem shrink_selected_error (μ : PtNorm 1)
    (hd : Differentiable ℝ (slopeCost μ)) (hm : Monotone (deriv (slopeCost μ))) :
    ∀ᶠ l : ℝ in atTop, ∀ (n : ℕ) (x y L η C T K : ℝ), 2 ≤ n → Real.log n ≤ 7 * l →
      x ≤ y → |x| ≤ T → |y| ≤ T →
      |deriv (slopeCost μ) x| ≤ K → |deriv (slopeCost μ) y| ≤ K →
      deriv (slopeCost μ) y - deriv (slopeCost μ) x = 2 * Real.exp (-l) →
      0 ≤ L → 0 ≤ η → 0 ≤ C →
      let w := (n : ℝ) * (y - x)
      Real.exp (2 * l - L) ≤ w → w ≤ 2 * Real.exp (2 * l - L) →
      (∀ s ∈ ({x, y} : Set ℝ), envelopeB μ (1 / 10) 1 n s ≤
        Real.sqrt (2 * η * w) + C * w ^ (1 / 10 : ℝ) * Real.exp ((l - L) * (4 / 5))) →
      let t := (x + y) / 2
      |t| ≤ T ∧ |deriv (slopeCost μ) t| ≤ K ∧
        |deriv (slopeCost μ) (t - w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ ∧
        |deriv (slopeCost μ) (t + w / (2 * n)) - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ ∧
        0 ≤ powErrorScale μ n t w ∧
        powErrorScale μ n t w ≤ (4 + 2 * C) * Real.sqrt w *
          (Real.sqrt η + Real.exp (-(2 / 5) * L)) := by
  filter_upwards [shrink_log_bound] with l hl n x y L η C T K hn hnlog hxy hx hy hKx hKy hgap hL hη
    hC w hw hw' hB t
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
  have hslow (s : ℝ) (hxs : x ≤ s) (hsy : s ≤ y) :
      |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ (Real.log n ^ 40)⁻¹ := by
    have hgx' := hm hxs
    have hgy' := hm hsy
    have hb : |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ 2 * Real.exp (-l) :=
      abs_le.mpr ⟨by linarith only [hgx', hgy, hgap], by linarith only [hgy', hgx, hgap]⟩
    rw [← Real.rpow_natCast, ← Real.rpow_neg hnlog₀.le]
    exact hb.trans (hl.trans (Real.rpow_le_rpow_of_nonpos hnlog₀ hnlog (by norm_num)))
  have ht : |t| ≤ T :=
    abs_le.mpr ⟨(abs_le.mp hx).1.trans hxt, hty.trans (abs_le.mp hy).2⟩
  have htK : |deriv (slopeCost μ) t| ≤ K :=
    abs_le.mpr ⟨(abs_le.mp hKx).1.trans hgx, hgy.trans (abs_le.mp hKy).2⟩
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
  refine ⟨ht, htK, ?_, ?_, ?_, ?_⟩
  · rw [hleft]; exact hslow x le_rfl hxy
  · rw [hright]; exact hslow y hxy le_rfl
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
    obtain ⟨htan, henv⟩ := shrink_sqrt_error hL hw hw'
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

end FPPCurvature
