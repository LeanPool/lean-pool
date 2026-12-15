/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The determinant, speed and curvature of the reciprocal slope chart (pl:3319–3324). -/

public section

open Set
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem curve_deriv_reciprocal_chart {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hpos : ∀ t, 0 < g t) (t : ℝ) :
    deriv (fun u => 1 / g u) t = -deriv g t / g t ^ 2 ∧
    deriv (fun u => u / g u) t = (g t - t * deriv g t) / g t ^ 2 := by
  have hd := (hg.differentiable (by norm_num) t).hasDerivAt
  have hx := ((hasDerivAt_const t (1 : ℝ)).fun_div hd (hpos t).ne').deriv
  have hy := ((hasDerivAt_id t).fun_div hd (hpos t).ne').deriv
  exact ⟨by simpa only [zero_mul, one_mul, zero_sub] using hx,
    by simpa only [one_mul, id_eq] using hy⟩

private theorem curve_reciprocal_chart_det {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hpos : ∀ t, 0 < g t) (t : ℝ) :
    let x := fun u => 1 / g u
    let y := fun u => u / g u
    deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t =
      iteratedDeriv 2 g t / g t ^ 3 := by
  dsimp only
  have hx := fun u => (curve_deriv_reciprocal_chart hg hpos u).1
  have hy := fun u => (curve_deriv_reciprocal_chart hg hpos u).2
  simp only [iteratedDeriv_succ (n := 1), iteratedDeriv_one, funext hx, funext hy]
  have hd := (hg.differentiable (by norm_num) t).hasDerivAt
  have hdd := (hg.differentiable_deriv_two t).hasDerivAt
  have hden := hd.pow 2
  have hd₀ := pow_ne_zero 2 (hpos t).ne'
  have hx₂ := (hdd.fun_neg.fun_div hden hd₀).deriv
  have hy₂ := ((hd.fun_sub ((hasDerivAt_id t).mul hdd)).fun_div hden hd₀).deriv
  simp only [Pi.pow_apply, Pi.mul_apply, id_eq, Nat.cast_ofNat] at hx₂ hy₂
  rw [hx₂, hy₂]
  norm_num
  field_simp [(hpos t).ne']
  ring

private theorem curve_speed_sq_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hpos : ∀ t, 0 < g t) (t : ℝ) :
    0 < (deriv (fun u => 1 / g u) t) ^ 2 + (deriv (fun u => u / g u) t) ^ 2 := by
  obtain ⟨hx, hy⟩ := curve_deriv_reciprocal_chart hg hpos t
  rw [hx, hy]
  by_cases h : deriv g t = 0
  · rw [h, neg_zero, zero_div, zero_pow (by decide), zero_add, mul_zero, sub_zero]
    exact pow_pos (div_pos (hpos t) (pow_pos (hpos t) 2)) 2
  · exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr h) (pow_ne_zero _ (hpos t).ne')))
      (sq_nonneg _)

private theorem curve_holder_mul {f g : ℝ → ℝ} {a b K : ℝ≥0} {s : Set ℝ}
    (hs : IsCompact s) (hne : s.Nonempty) (hf : HolderOnWith a b f s)
    (hg : HolderOnWith K b g s) (hb : 0 < b) :
    ∃ K : ℝ≥0, HolderOnWith K b (fun t => f t * g t) s := by
  obtain ⟨u, _, hu⟩ := hs.exists_isMaxOn hne (hf.continuousOn hb).abs
  obtain ⟨v, _, hv⟩ := hs.exists_isMaxOn hne (hg.continuousOn hb).abs
  let A : ℝ≥0 := ⟨|f u|, abs_nonneg _⟩
  let B : ℝ≥0 := ⟨|g v|, abs_nonneg _⟩
  refine ⟨A * K + B * a, ?_⟩
  intro x hx y hy
  rw [edist_nndist, edist_nndist x y, ← ENNReal.coe_rpow_of_nonneg _ b.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_rpow, coe_nndist, Real.dist_eq]
  have hfd := hf.dist_le hx hy
  have hgd := hg.dist_le hx hy
  simp only [Real.dist_eq] at hfd hgd
  have h₁ : |f x| * |g x - g y| ≤ (A : ℝ) * (K * |x - y| ^ (b : ℝ)) :=
    mul_le_mul (hu hx) hgd (abs_nonneg _) A.coe_nonneg
  have h₂ : |g y| * |f x - f y| ≤ (B : ℝ) * (a * |x - y| ^ (b : ℝ)) :=
    mul_le_mul (hv hy) hfd (abs_nonneg _) B.coe_nonneg
  calc
    |f x * g x - f y * g y| = |f x * (g x - g y) + g y * (f x - f y)| := by
      congr 1
      ring
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ ≤ ((A : ℝ) * K + (B : ℝ) * a) * |x - y| ^ (b : ℝ) := by
      rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
      exact add_le_add h₁ h₂

/-- A positive second derivative bounded away from zero gives positive chart curvature.
Hölder regularity of the second derivative passes to the curvature on the compact chart. -/
theorem curve_curvature_pos_holder {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hpos : ∀ t, 0 < g t)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, c ≤ iteratedDeriv 2 g t)
    {γ K : ℝ≥0} (hγ : 0 < γ) (hholder : HolderOnWith K γ (iteratedDeriv 2 g) (Icc (-1) 1)) :
    let x : ℝ → ℝ := fun t => 1 / g t
    let y : ℝ → ℝ := fun t => t / g t
    let κ : ℝ → ℝ := fun t =>
      (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
        ((deriv x t) ^ 2 + (deriv y t) ^ 2) ^ ((3 : ℝ) / 2)
    ContDiff ℝ 2 x ∧ ContDiff ℝ 2 y ∧
    ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Icc (-1 : ℝ) 1, c ≤ κ t) ∧
      ∃ γ K : ℝ≥0, 0 < γ ∧ HolderOnWith K γ κ (Icc (-1) 1) := by
  intro x y κ
  have hne (t : ℝ) : g t ≠ 0 := (hpos t).ne'
  have hx : ContDiff ℝ 2 x := contDiff_const.div hg hne
  have hy : ContDiff ℝ 2 y := contDiff_id.div hg hne
  refine ⟨hx, hy, ?_⟩
  let s := Icc (-1 : ℝ) 1
  let q := fun t => (deriv x t) ^ 2 + (deriv y t) ^ 2
  let w := fun t => 1 / (g t ^ 3 * q t ^ ((3 : ℝ) / 2))
  have hqpos (t : ℝ) : 0 < q t := curve_speed_sq_pos hg hpos t
  have hdx : ContDiff ℝ 1 (deriv x) := ContDiff.deriv' (n := 1) (by
    rw [one_add_one_eq_two]
    exact hx)
  have hdy : ContDiff ℝ 1 (deriv y) := ContDiff.deriv' (n := 1) (by
    rw [one_add_one_eq_two]
    exact hy)
  have hq : ContDiff ℝ 1 q := (hdx.pow 2).add (hdy.pow 2)
  have hwpos (t : ℝ) : 0 < w t :=
    one_div_pos.mpr (mul_pos (pow_pos (hpos t) _) (Real.rpow_pos_of_pos (hqpos t) _))
  have hw : ContDiff ℝ 1 w := contDiff_const.div
    ((hg.of_le (by norm_num)).pow 3 |>.mul (hq.rpow_const_of_ne fun t => (hqpos t).ne'))
    (fun t => (mul_pos (pow_pos (hpos t) _) (Real.rpow_pos_of_pos (hqpos t) _)).ne')
  have hκ : κ = fun t => iteratedDeriv 2 g t * w t := by
    funext t
    change (deriv x t * iteratedDeriv 2 y t - deriv y t * iteratedDeriv 2 x t) /
      q t ^ ((3 : ℝ) / 2) = iteratedDeriv 2 g t * w t
    rw [curve_reciprocal_chart_det hg hpos t]
    simp only [w, div_div, mul_one_div]
  rw [hκ]
  have hs : IsCompact s := isCompact_Icc
  have hns : s.Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨t₀, _, hmin⟩ := hs.exists_isMinOn hns hw.continuous.continuousOn
  refine ⟨c * w t₀, mul_pos hc (hwpos t₀), ?_, ?_⟩
  · intro t ht
    exact mul_le_mul (hbound t ht) (hmin ht) (hwpos t₀).le (hc.trans_le (hbound t ht)).le
  · obtain ⟨L, hL⟩ := hw.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) hs
    have hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ ((2 : ℝ≥0) : ℝ≥0∞) := by
      intro x hx y hy
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.dist_eq, abs_le]
      norm_num
      exact ⟨by linarith only [hx.1, hy.2], by linarith only [hx.2, hy.1]⟩
    let β := min γ 1
    have hβ : 0 < β := lt_min hγ zero_lt_one
    obtain ⟨M, hM⟩ := curve_holder_mul hs hns (hholder.of_le hdiam (min_le_left γ 1))
      (hL.holderOnWith.of_le hdiam (min_le_right γ 1)) hβ
    exact ⟨β, M, hβ, hM⟩

end FPPCurvature
