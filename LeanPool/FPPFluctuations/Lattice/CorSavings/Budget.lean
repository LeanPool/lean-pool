/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform numerical bounds for the cover, thinning probability, and saving window. -/

public section

open Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

private theorem corSavings_eventual_scale (θ p κ L aMax : ℝ)
    (hθ : 0 < θ) (hp : 0 < p) (hκ : 0 < κ) (_hL : 0 < L) (ha : 0 < aMax) :
    ∀ᶠ n : ℝ in atTop,
      8 ≤ θ * p ^ 2 * n ^ (3 / 5 : ℝ) ∧ n ^ (3 / 5 : ℝ) ≤ κ * n ^ (4 / 5 : ℝ) ∧
      4 * L ≤ κ * n ^ (4 / 5 : ℝ) ∧ κ * n ^ (-(1 / 20) : ℝ) / 2 < aMax ∧
      Real.log (2 * (n + 1)) ≤ n ^ (4 / 5 : ℝ) := by
  have h₁ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).const_mul_atTop
    (show 0 < θ * p ^ 2 by positivity)
  have h₂ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).const_mul_atTop hκ
  have h₃ := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).const_mul_atTop hκ
  have h₄ := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).const_mul (κ / 2)
  rw [mul_zero] at h₄
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).tendsto_div_nhds_zero
  have hlog₄ := (tendsto_const_nhds (x := Real.log 4)).div_atTop
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5))
  have h₅ := hlog₄.add hlog
  rw [add_zero] at h₅
  filter_upwards [h₁.eventually_ge_atTop 8, h₂.eventually_ge_atTop 1,
    h₃.eventually_ge_atTop (4 * L), h₄.eventually (gt_mem_nhds ha),
    h₅.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℝ)] with n hn₁ hn₂ hn₃ hn₄ hn₅ hn
  have hn₀ : 0 < n := by linarith
  refine ⟨hn₁, ?_, hn₃, by simpa only [div_mul_eq_mul_div, mul_comm κ] using hn₄, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hn₂ (Real.rpow_nonneg hn₀.le (3 / 5))
    rw [one_mul, mul_assoc, ← Real.rpow_add hn₀] at hh
    norm_num at hh ⊢
    exact hh
  · have hh : Real.log (2 * (n + 1)) ≤ Real.log 4 + Real.log n := by
      rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hn₀.ne']
      exact Real.log_le_log (by positivity) (by linarith)
    refine hh.trans ?_
    have hsum : (Real.log 4 + Real.log n) / n ^ (4 / 5 : ℝ) < 1 := by
      simpa only [add_div] using hn₅
    simpa only [one_mul] using ((div_lt_iff₀ (Real.rpow_pos_of_pos hn₀ _)).mp hsum).le

theorem corSavings_uniform_budget (θ p κ L aMax C N : ℝ)
    (hθ : 0 < θ) (hp : 0 < p) (hκ : 0 < κ) (_hL : 0 < L) (ha : 0 < aMax) (hC : 1 ≤ C) :
    ∃ D X : ℝ, 1 ≤ D ∧ 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → ∃ n : ℕ+,
      let η := (x ^ 4)⁻¹
      8 ≤ n.val ∧ N ≤ (n.val : ℝ) ∧ 0 < η ∧ η < 1 / 10 ∧
      C * η ^ (-(2 : ℝ)) ≤ Real.log n.val ∧
      ∀ s : ℝ, (n.val : ℝ) ^ (1 / 10 : ℝ) ≤ s → s ≤ (n.val : ℝ) ^ (1 / 5 : ℝ) →
        let α := x ^ 3 / s
        let H := κ * α * n.val
        0 < α ∧ α ≤ 1 ∧ 8 ≤ θ * n.val * (α * p) ^ 2 ∧
        (n.val : ℝ) ^ (3 / 5 : ℝ) ≤ H ∧ 4 * L ≤ H ∧
        H / (2 * n.val) < aMax ∧ Real.exp (-(x ^ 11 : ℝ)) ≤ H / (4 * n.val) ∧
        2 * (C * (n.val / s) * Real.log (C / η) + Real.log (2 * ((n.val : ℝ) + 1)) +
          Real.log 2) + C * n.val * η * s * α ^ 2 + Real.log 2 ≤ D * H / x := by
  let D := 1 + (2 * C * (C + 4) + C + 5) / κ
  have hD : 1 ≤ D := by
    have h : 0 ≤ C := by linarith
    dsimp [D]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (corSavings_eventual_scale θ p κ L aMax hθ hp hκ _hL ha)
  let X := max 60 (max C (max T (max N (Real.log (8 / κ)))))
  have hX : 60 ≤ X := le_max_left _ _
  refine ⟨D, X, hD, by linarith, fun x hx => ?_⟩
  have hx₆ : 60 ≤ x := hX.trans hx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hpow (m l : ℕ) (hm : m ≤ l) : x ^ m ≤ x ^ l := pow_le_pow_right₀ hx₁ hm
  let e := Real.exp (x ^ 10)
  have he : x ≤ e := by
    have he' : x ^ 10 ≤ e := by
      have hh := Real.add_one_le_exp (x ^ 10)
      dsimp only [e]
      linarith
    have hh := (hpow 1 10 (by norm_num)).trans he'
    simpa only [pow_one] using hh
  have he₁ : 1 ≤ e := hx₁.trans he
  let n : ℕ+ := ⟨⌈e⌉₊, Nat.ceil_pos.mpr (Real.exp_pos _)⟩
  let m : ℝ := n.val
  have hm₀ : e ≤ m := Nat.le_ceil e
  have hm₁ : 1 ≤ m := he₁.trans hm₀
  have hm : 0 < m := by linarith
  have hmU : m ≤ 2 * e := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ e)
    change m < e + 1 at hh
    linarith
  have hlog : x ^ 10 ≤ Real.log m := by
    simpa only [e, Real.log_exp] using Real.log_le_log (by positivity : 0 < e) hm₀
  have hTx : T ≤ m := le_trans (by dsimp [X] at hx; grind) (he.trans hm₀)
  obtain ⟨hvar, herr, hcost, hsmall, hlogm⟩ := hT m hTx
  let η := (x ^ 4)⁻¹
  have hη : 0 < η := by dsimp [η]; positivity
  have hx4 : 60 ≤ x ^ 4 := hx₆.trans (by simpa only [pow_one] using hpow 1 4 (by norm_num))
  have hη' : η < 1 / 10 := by
    rw [one_div]
    exact (inv_lt_inv₀ (pow_pos hx₀ 4) (by norm_num)).mpr (by linarith)
  have hCx : C ≤ x := le_trans (le_max_right _ _ |> fun h => (le_max_left _ _).trans h) hx
  have hcover : C * η ^ (-(2 : ℝ)) ≤ Real.log m := by
    rw [Real.rpow_neg hη.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    change C * (((x ^ 4)⁻¹) ^ (2 : ℕ))⁻¹ ≤ _
    rw [inv_pow, inv_inv, ← pow_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (hCx.trans (by simpa using hpow 1 2 (by norm_num)))
      (by positivity)) ?_
    exact (by rw [← pow_add] : x ^ 2 * x ^ 8 ≤ x ^ 10).trans hlog
  have hm₈ : 8 ≤ n.val := by
    exact_mod_cast (show (8 : ℝ) ≤ (n.val : ℝ) by change 8 ≤ m; linarith only [hx₆, he, hm₀])
  refine ⟨n, hm₈,
    by dsimp [X] at hx; grind, hη, hη', hcover, fun s hs₁ hs₂ => ?_⟩
  let α := x ^ 3 / s
  let H := κ * α * m
  have hs : 0 < s := (Real.rpow_pos_of_pos hm _).trans_le hs₁
  have hα : 0 < α := by dsimp [α]; positivity
  have hxpow : x ^ 3 ≤ m ^ (1 / 20 : ℝ) := by
    rw [← Real.exp_log (pow_pos hx₀ 3), Real.log_pow, Real.rpow_def_of_pos hm]
    apply Real.exp_le_exp.mpr
    have hh := (Real.log_le_sub_one_of_pos hx₀).trans (show x - 1 ≤ x by linarith)
    have hx₂ : 60 * x ≤ x ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_right hx₆ hx₀.le]
    linarith only [hh, hlog, hx₂, hpow 2 10 (by norm_num)]
  have hαU : α ≤ m ^ (-(1 / 20) : ℝ) := by
    refine (div_le_div₀ (by positivity) hxpow (Real.rpow_pos_of_pos hm _) hs₁).trans_eq ?_
    rw [← Real.rpow_sub hm]; norm_num
  have hαL : m ^ (-(1 / 5) : ℝ) ≤ α := by
    rw [Real.rpow_neg hm.le, ← one_div]
    refine div_le_div₀ (by positivity) ?_ hs hs₂
    exact one_le_pow₀ hx₁
  have hpow₁ (y : ℝ) : m ^ y * m = m ^ (y + 1) := by
    rw [Real.rpow_add hm, Real.rpow_one]
  have hH : κ * m ^ (4 / 5 : ℝ) ≤ H := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαL hκ.le) hm.le
    rw [mul_assoc κ, hpow₁] at hh
    norm_num at hh
    exact hh
  have hv : θ * p ^ 2 * m ^ (3 / 5 : ℝ) ≤ θ * m * (α * p) ^ 2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hm.le _) hαL 2
    have hh' : (m ^ (-(1 / 5 : ℝ))) ^ (2 : ℕ) = m ^ (-(2 / 5 : ℝ)) := by
      rw [pow_two, ← Real.rpow_add hm]
      norm_num
    have ht := mul_le_mul_of_nonneg_right (hh' ▸ hh) hm.le
    rw [hpow₁] at ht
    norm_num at ht
    calc
      _ ≤ θ * p ^ 2 * (α ^ 2 * m) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  have hHsmall : H / (2 * m) < aMax := by
    rw [show H / (2 * m) = κ * α / 2 by dsimp [H]; field_simp]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαU hκ.le) (by norm_num)).trans_lt
      hsmall
  have hwin : Real.exp (-(x ^ 11 : ℝ)) ≤ H / (4 * m) := by
    have hh : Real.log (8 / κ) ≤ x := by dsimp [X] at hx; grind
    have hgap : x ^ 10 + Real.log (8 / κ) ≤ x ^ 11 := by
      have hh' := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ x by linarith) (pow_nonneg hx₀.le 10)
      nlinarith only [hh', hh, hpow 1 10 (by norm_num)]
    have hegap := Real.exp_le_exp.mpr hgap
    rw [Real.exp_add, Real.exp_log (by positivity : 0 < 8 / κ)] at hegap
    have hh' : 4 * m ≤ κ * Real.exp (x ^ 11) := by
      dsimp only [e] at hmU
      calc
        _ ≤ 4 * (2 * Real.exp (x ^ 10)) := by gcongr
        _ = κ * (Real.exp (x ^ 10) * (8 / κ)) := by field_simp; norm_num
        _ ≤ _ := by gcongr
    have hHκ : κ ≤ H := (le_mul_of_one_le_right hκ.le (Real.one_le_rpow hm₁ (by norm_num))).trans hH
    apply (le_div_iff₀ (by positivity : 0 < 4 * m)).mpr
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact ((div_le_iff₀ (Real.exp_pos _)).mpr hh').trans hHκ
  have hα₁ : α ≤ 1 := hαU.trans (Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num))
  refine ⟨hα, hα₁, hvar.trans hv, herr.trans hH, hcost.trans hH, hHsmall, hwin, ?_⟩
  have hlogC : Real.log (C / η) ≤ (C + 4) * x ^ 2 := by
    have hC₀ : 0 < C := by linarith
    change Real.log (C / (x ^ 4)⁻¹) ≤ _
    rw [div_inv_eq_mul, Real.log_mul hC₀.ne' (pow_pos hx₀ 4).ne', Real.log_pow]
    have h₁ := Real.log_le_sub_one_of_pos hC₀
    have h₂ := Real.log_le_sub_one_of_pos hx₀
    have h₃ : x ≤ x ^ 2 := by simpa using hpow 1 2 (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_left (one_le_pow₀ hx₁ : 1 ≤ x ^ 2) hC₀.le
    push_cast
    nlinarith only [h₁, h₂, h₃, h₄]
  have hscale : m ^ (4 / 5 : ℝ) ≤ m / s := by
    refine le_trans ?_ (div_le_div_of_nonneg_left hm.le hs hs₂)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hm _), ← Real.rpow_add hm]
    norm_num
  have hmain : 1 ≤ m / s := (Real.one_le_rpow hm₁ (by norm_num)).trans hscale
  have hlog₂ : Real.log 2 ≤ m / s :=
    (by have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith : Real.log 2
      ≤ 1).trans hmain
  have hbudget : 1 ≤ m / s * x ^ 2 := one_le_mul_of_one_le_of_one_le hmain (one_le_pow₀ hx₁)
  have hC₀ : 0 ≤ C := by linarith
  have hb₁ := mul_le_mul_of_nonneg_left hlogC (show 0 ≤ C * (m / s) by positivity)
  have hb₂ := hlogm.trans hscale
  have hb₃ : m / s ≤ m / s * x ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hx₁)
  have hchange : C * m * η * s * α ^ 2 = C * (m / s) * x ^ 2 := by
    dsimp only [α, η]
    field_simp
  have hright : D * H / x = (κ + 2 * C * (C + 4) + C + 5) * (m / s * x ^ 2) := by
    dsimp only [D, H, α]
    field_simp
    ring
  change 2 * (C * (m / s) * Real.log (C / η) + Real.log (2 * (m + 1)) + Real.log 2) +
    C * m * η * s * α ^ 2 + Real.log 2 ≤ D * H / x
  rw [hchange, hright]
  nlinarith only [hb₁, hb₂, hb₃, hlog₂, mul_nonneg hκ.le (by linarith only [hbudget] :
    0 ≤ m / s * x ^ 2)]

end FPPLattice
