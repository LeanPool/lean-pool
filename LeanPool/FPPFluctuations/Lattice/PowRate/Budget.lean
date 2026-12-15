/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scale and cost estimates for minimum thinning of one rounded block. -/

public section

open Filter

namespace FPPLattice

/-- All numerical conditions are imposed before selecting a chart direction. -/
theorem powRate_eventual_budget {K J M θ p κ L aMax C N : ℝ}
    (hK : 0 < K) (hJ : K + 4 ≤ J) (hM : 2 * J + 2 ≤ M)
    (hθ : 0 < θ) (hp : 0 < p) (hκ : 0 < κ) (haMax : 0 < aMax) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop,
      let n := s ^ (5 : ℕ)
      let α := Real.log s ^ J / s
      let H := κ * α * n
      let B := C * (n / s) * Real.log s
      2 ≤ s ∧ 8 ≤ n ∧ N ≤ n ∧ 0 < α ∧ α ≤ 1 ∧
        8 ≤ θ * n * (α * p) ^ 2 ∧ n ^ (3 / 5 : ℝ) ≤ H ∧ 4 * L ≤ H ∧
        H / (2 * n) < aMax ∧ 1 / s ≤ H / (2 * n) / 2 ∧
        (2 * (B + Real.log 2) + C * n * s / Real.log s ^ M * α ^ 2 + Real.log 2) / n
          ≤ Real.log s ^ (-K) * (H / (2 * n) / 2) := by
  have hJ₀ : 0 < J := by linarith
  have hsmall : Tendsto (fun s : ℝ => Real.log s ^ J / s) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop J (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have hlimit (m : ℕ) (hm : 0 < m) (a : ℝ) (ha : 0 < a) :
      Tendsto (fun s : ℝ => a * s ^ m) atTop atTop :=
    (tendsto_pow_atTop hm.ne').const_mul_atTop ha
  have hlog := Real.tendsto_log_atTop
  have hfin := hsmall.const_mul (κ / 2)
  rw [mul_zero] at hfin
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (hlimit 5 (by decide) 1 zero_lt_one).eventually_ge_atTop (max 8 N),
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hfin.eventually (gt_mem_nhds haMax),
    (hlimit 3 (by decide) (θ * p ^ 2) (by positivity)).eventually_ge_atTop 8,
    (hlimit 1 (by decide) κ hκ).eventually_ge_atTop 1,
    (hlimit 4 (by decide) κ hκ).eventually_ge_atTop (4 * L),
    hlog.eventually_ge_atTop (max 1 (max (4 / κ) (4 * (3 * C + 3) / κ)))] with
    s hs hn hαU hfin htrial herr hcost hlog
  let n := s ^ (5 : ℕ)
  let l := Real.log s
  let α := l ^ J / s
  let H := κ * α * n
  let B := C * (n / s) * l
  have hs₀ : 0 < s := by linarith
  have hn₀ : 0 < n := by dsimp [n]; positivity
  have hl : 1 ≤ l := (le_max_left _ _).trans hlog
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hα : 0 < α := by dsimp [α]; positivity
  have hpow : 1 ≤ l ^ J := Real.one_le_rpow hl hJ₀.le
  have hαL : 1 / s ≤ α := div_le_div_of_nonneg_right hpow hs₀.le
  have hH : κ * s ^ 4 ≤ H := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαL hκ.le) hn₀.le
    convert hh using 1
    dsimp only [n]
    field_simp
  have hw : H / (2 * n) / 2 = κ * α / 4 := by dsimp [H]; field_simp; norm_num
  have hwindow : 1 / s ≤ κ * α / 4 := by
    have h₁ : 4 / κ ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hlog
    have h₂ : l ≤ l ^ J := by
      conv_lhs => rw [← Real.rpow_one l]
      exact Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    apply (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr
    have hh := ((div_le_iff₀ hκ).mp (h₁.trans h₂))
    dsimp [α]
    exact (by rw [mul_comm (1 / s), ← mul_div_assoc, mul_one, ← mul_div_assoc,
      mul_comm κ]; exact div_le_div_of_nonneg_right hh hs₀.le)
  change 2 ≤ s ∧ 8 ≤ n ∧ N ≤ n ∧ 0 < α ∧ α ≤ 1 ∧
    8 ≤ θ * n * (α * p) ^ 2 ∧ n ^ (3 / 5 : ℝ) ≤ H ∧ 4 * L ≤ H ∧
    H / (2 * n) < aMax ∧ 1 / s ≤ H / (2 * n) / 2 ∧ _
  simp only [one_mul] at hn
  refine ⟨hs, (le_max_left _ _).trans hn, (le_max_right _ _).trans hn, hα, hαU.le, ?_,
    ?_, hcost.trans hH, ?_, hw ▸ hwindow, ?_⟩
  · have hh := pow_le_pow_left₀ (show 0 ≤ 1 / s * p by positivity)
      (show 1 / s * p ≤ α * p from mul_le_mul_of_nonneg_right hαL hp.le) 2
    have hh' : θ * p ^ 2 * s ^ 3 = θ * n * (1 / s * p) ^ 2 := by
      dsimp only [n]
      field_simp
    rw [hh'] at htrial
    exact htrial.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  · have hpow₃ : n ^ (3 / 5 : ℝ) = s ^ (3 : ℕ) := by
      dsimp only [n]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs₀.le]
      norm_num
    rw [hpow₃]
    refine le_trans ?_ hH
    simp only [pow_one] at herr
    calc
      s ^ 3 = s ^ 3 * 1 := (mul_one _).symm
      _ ≤ s ^ 3 * (κ * s) := mul_le_mul_of_nonneg_left herr (by positivity)
      _ = κ * s ^ 4 := by ring
  · rw [show H / (2 * n) = (κ / 2) * α by dsimp [H]; field_simp]
    exact hfin
  have hl2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hh
    exact hh
  have hbase : 1 ≤ n / s * l := by
    have hh : n / s = s ^ 4 := by dsimp [n]; field_simp
    rw [hh]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hl
  have hmix : C * n * s / l ^ M * α ^ 2 ≤ C * (n / s) * l := by
    have he : C * n * s / l ^ M * α ^ 2 = C * (n / s) * l ^ (2 * J - M) := by
      dsimp only [α]
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hl₀.le, Real.rpow_sub hl₀]
      field_simp
      ring_nf
    rw [he]
    have hexp : 2 * J - M ≤ (1 : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hl hexp)
      (by positivity)
  have hbound : 2 * (B + Real.log 2) + C * n * s / l ^ M * α ^ 2 + Real.log 2 ≤
      (3 * C + 3) * (n / s * l) := by
    dsimp only [B]
    nlinarith only [hl2, hbase, hmix]
  rw [hw]
  refine (div_le_div_of_nonneg_right hbound hn₀.le).trans ?_
  have hleft : (3 * C + 3) * (n / s * l) / n = (3 * C + 3) * l / s := by
    field_simp
  rw [hleft]
  change (3 * C + 3) * l / s ≤ l ^ (-K) * (κ * α / 4)
  have hright : l ^ (-K) * (κ * α / 4) = (κ / 4) * l ^ (J - K) / s := by
    dsimp only [α]
    rw [sub_eq_add_neg, Real.rpow_add hl₀]
    ring
  rw [hright]
  apply div_le_div_of_nonneg_right _ hs₀.le
  have hpow₂ : l ^ (2 : ℕ) ≤ l ^ (J - K) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by push_cast; linarith)
  have hL : 4 * (3 * C + 3) / κ ≤ l :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlog
  have hh := (div_le_iff₀ hκ).mp hL
  have hh' := mul_le_mul_of_nonneg_right hh hl₀.le
  nlinarith only [hh', mul_le_mul_of_nonneg_left hpow₂ hκ.le]

end FPPLattice
