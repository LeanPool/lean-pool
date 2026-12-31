/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.PowDeduce
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Regularity of dual maximizers from inverse control of primal supports. -/

public section

namespace FPPLattice

open CurvatureVariance Set
open scoped InnerProductSpace

private theorem pow_shrink_inv_smul_bound {x y : Pt 1} (hy : ‖y‖ = 1)
    {k a b H : ℝ} (hk : 0 < k) (ha : k ≤ a) (hb : k ≤ b) (hH : 0 ≤ H)
    (hab : |a - b| ≤ H * ‖x - y‖) :
    ‖a⁻¹ • x - b⁻¹ • y‖ ≤ (k⁻¹ + H / k ^ 2) * ‖x - y‖ := by
  have ha₀ := hk.trans_le ha
  have hb₀ := hk.trans_le hb
  have heq : a⁻¹ • x - b⁻¹ • y = a⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • y := by
    rw [smul_sub, sub_smul]
    abel
  have hscalar : |a⁻¹ - b⁻¹| = |a - b| / (a * b) := by
    rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp,
      abs_div, abs_of_pos (mul_pos ha₀ hb₀), abs_sub_comm]
  rw [heq]
  calc
    _ ≤ ‖a⁻¹ • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • y‖ := norm_add_le _ _
    _ = a⁻¹ * ‖x - y‖ + |a - b| / (a * b) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₀),
        hy, mul_one, hscalar]
    _ ≤ k⁻¹ * ‖x - y‖ + (H * ‖x - y‖) / k ^ 2 := by
      apply add_le_add (mul_le_mul_of_nonneg_right (inv_le_inv₀ ha₀ hk |>.mpr ha) (norm_nonneg _))
      exact (div_le_div_of_nonneg_right hab (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by rw [pow_two]; exact mul_le_mul ha hb hk.le ha₀.le))
    _ = _ := by ring

private theorem pow_shrink_maximizer_tests (μ : PtNorm 1) {z v : Pt 1}
    (hval : powDualCost μ z = inner ℝ z v) (K : ℝ)
    (hb : ∀ x : Pt 1, μ.val x ≤ 1 → ‖x‖ ≤ K) :
    ∀ x : Pt 1, μ.val x ≤ 1 → inner ℝ z x ≤ inner ℝ z v := by
  have hbdd : BddAbove ((fun x : Pt 1 => inner ℝ z x) '' {x | μ.val x ≤ 1}) := by
    refine ⟨‖z‖ * K, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans ((abs_real_inner_le_norm z x).trans
      (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)))
  intro x hx
  rw [← hval, powDualCost]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private theorem pow_shrink_dual_support (μ : PtNorm 1) {z v : Pt 1} {A : ℝ}
    (hA : 0 < A) (hv : μ.val v = 1) (hval : A = inner ℝ z v)
    (hmax : ∀ x : Pt 1, μ.val x ≤ 1 → inner ℝ z x ≤ inner ℝ z v)
    (hd : DifferentiableAt ℝ (fun x => μ.val x) v) :
    fderiv ℝ (fun z => μ.val z) v = innerSL ℝ (A⁻¹ • z) := by
  have hnonneg (x : Pt 1) : 0 ≤ μ.val x - innerSL ℝ (A⁻¹ • z) x := by
    by_cases hx : x = 0
    · simp [hx]
    have hx₀ : 0 < μ.val x := lt_of_le_of_ne (apply_nonneg _ _) (fun h => hx (μ.property _ h.symm))
    have hunit : μ.val ((μ.val x)⁻¹ • x) = 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀.le), inv_mul_cancel₀ hx₀.ne']
    have h := hmax ((μ.val x)⁻¹ • x) hunit.le
    rw [← hval, real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hx₀] at h
    rw [sub_nonneg, innerSL_apply_apply, real_inner_smul_left, ← div_eq_inv_mul, div_le_iff₀ hA]
    exact h.trans_eq (mul_comm _ _)
  have heq : μ.val v - innerSL ℝ (A⁻¹ • z) v = 0 := by
    rw [hv, innerSL_apply_apply, real_inner_smul_left, ← hval, inv_mul_cancel₀ hA.ne', sub_self]
  have hmin : IsMinOn (fun x => μ.val x - innerSL ℝ (A⁻¹ • z) x) univ v :=
    isMinOn_iff.mpr fun x _ => by rw [heq]; exact hnonneg x
  exact sub_eq_zero.mp (hmin.isLocalMin Filter.univ_mem |>.hasFDerivAt_eq_zero
    (hd.hasFDerivAt.sub (innerSL ℝ (A⁻¹ • z)).hasFDerivAt))

/-- The Hölder estimate on primal support inversion yields Hölder regularity of the dual derivative.
-/
theorem pow_shrink_dual_holder (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (hd : ∀ x : Pt 1, x ≠ 0 → DifferentiableAt ℝ (fun y => μ.val y) x)
    {A α : ℝ} (hA : 0 < A)
    (hinv : ∀ e e' : Pt 1, ‖e‖ = 1 → ‖e'‖ = 1 →
      ∀ d : ℝ, 0 < d → ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ d →
        ‖e - e'‖ ≤ A * d ^ α) :
    (∀ z : Pt 1, z ≠ 0 → DifferentiableAt ℝ (powDualCost μ) z) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ z z' : Pt 1, ‖z‖ = 1 → ‖z'‖ = 1 →
        ‖fderiv ℝ (powDualCost μ) z - fderiv ℝ (powDualCost μ) z'‖ ≤ C * ‖z - z'‖ ^ α := by
  obtain ⟨lo, hi, hlo, hhi, hbounds⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  have hball (x : Pt 1) (hx : μ.val x ≤ 1) : ‖x‖ ≤ 1 / lo :=
    (le_div_iff₀ hlo).mpr (by rw [mul_comm]; exact (hbounds x).1.trans hx)
  have hnorm (x y : Pt 1) : |μ.val x - μ.val y| ≤ hi * ‖x - y‖ :=
    (abs_sub_map_le_sub μ.val x y).trans (hbounds _).2
  let k := 1 / hi
  let B := k⁻¹ + (1 / lo) / k ^ 2
  let D := lo⁻¹ + hi / lo ^ 2
  have hk : 0 < k := by dsimp [k]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨fun z hz => ?_, D * A * B ^ α, by positivity, fun z z' hz hz' => ?_⟩
  · obtain ⟨v, ⟨_, _, hv⟩, _⟩ := pow_dualCost_hasFDerivAt_of_argmax μ hS z hz
    exact hv.differentiableAt
  by_cases hsame : z = z'
  · subst z'
    rw [sub_self, norm_zero]
    positivity
  have hz₀ : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; norm_num at hz
  have hz₀' : z' ≠ 0 := by intro h; rw [h, norm_zero] at hz'; norm_num at hz'
  obtain ⟨v, ⟨hv, hvval, hvder⟩, _⟩ := pow_dualCost_hasFDerivAt_of_argmax μ hS z hz₀
  obtain ⟨v', ⟨hv', hvval', hvder'⟩, _⟩ := pow_dualCost_hasFDerivAt_of_argmax μ hS z' hz₀'
  have hv₀ : v ≠ 0 := by intro h; rw [h, map_zero] at hv; norm_num at hv
  have hv₀' : v' ≠ 0 := by intro h; rw [h, map_zero] at hv'; norm_num at hv'
  have hmax := pow_shrink_maximizer_tests μ hvval (1 / lo) hball
  have hmax' := pow_shrink_maximizer_tests μ hvval' (1 / lo) hball
  have hmin (w : Pt 1) (hw : ‖w‖ = 1) (v₀ : Pt 1)
      (hm : ∀ x : Pt 1, μ.val x ≤ 1 → inner ℝ w x ≤ inner ℝ w v₀) :
      k ≤ inner ℝ w v₀ := by
    have hu : μ.val (k • w) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg hk.le]
      have h := (hbounds w).2
      rw [hw, mul_one] at h
      exact (mul_le_mul_of_nonneg_left h hk.le).trans_eq (one_div_mul_cancel hhi.ne')
    have h := hm (k • w) hu
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one] at h
  let a := powDualCost μ z
  let b := powDualCost μ z'
  have ha : k ≤ a := by dsimp [a]; rw [hvval]; exact hmin z hz v hmax
  have hb : k ≤ b := by dsimp [b]; rw [hvval']; exact hmin z' hz' v' hmax'
  have hab : |a - b| ≤ (1 / lo) * ‖z - z'‖ := by
    have hcross (x y : Pt 1) (u : Pt 1) (hu : μ.val u ≤ 1) :
        inner ℝ x u - inner ℝ y u ≤ (1 / lo) * ‖x - y‖ := by
      rw [← inner_sub_left]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm (x - y) u).trans
        (by rw [mul_comm (1 / lo)]; exact mul_le_mul_of_nonneg_left (hball u hu) (norm_nonneg _)))
    dsimp [a, b]
    rw [hvval, hvval']
    have hl := (sub_le_sub_left (hmax' v hv.le) (inner ℝ z v)).trans (hcross z z' v hv.le)
    have hr := (sub_le_sub_left (hmax v' hv'.le) (inner ℝ z' v')).trans (hcross z' z v' hv'.le)
    rw [norm_sub_rev z' z] at hr
    exact abs_le.mpr ⟨by linarith only [hr], hl⟩
  let e := ‖v‖⁻¹ • v
  let e' := ‖v'‖⁻¹ • v'
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv₀
  have he' : ‖e'‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv₀'
  have hF : fderiv ℝ (fun z => μ.val z) e = innerSL ℝ (a⁻¹ • z) :=
    (fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hv₀))).trans
      (pow_shrink_dual_support μ (hk.trans_le ha) hv hvval hmax (hd _ hv₀))
  have hF' : fderiv ℝ (fun z => μ.val z) e' = innerSL ℝ (b⁻¹ • z') :=
    (fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hv₀'))).trans
      (pow_shrink_dual_support μ (hk.trans_le hb) hv' hvval' hmax' (hd _ hv₀'))
  have hFgap : ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) e'‖ ≤ B * ‖z - z'‖ := by
    rw [hF, hF', ← map_sub (innerSL ℝ), innerSL_apply_norm]
    exact pow_shrink_inv_smul_bound hz' hk ha hb (by positivity) hab
  have hegap := hinv e e' he he' (B * ‖z - z'‖) (mul_pos hB (norm_sub_pos_iff.mpr hsame)) hFgap
  have hv_eq (v₀ : Pt 1) (hv₀ : v₀ ≠ 0) (h : μ.val v₀ = 1) :
      (μ.val (‖v₀‖⁻¹ • v₀))⁻¹ • (‖v₀‖⁻¹ • v₀) = v₀ := by
    have hn := norm_pos_iff.mpr hv₀
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), h, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [hvder.fderiv, hvder'.fderiv, ← map_sub (innerSL ℝ), innerSL_apply_norm]
  calc
    ‖v - v'‖ = ‖(μ.val e)⁻¹ • e - (μ.val e')⁻¹ • e'‖ :=
      congrArg norm (congrArg₂ (· - ·) (hv_eq v hv₀ hv).symm (hv_eq v' hv₀' hv').symm)
    _ ≤ D * ‖e - e'‖ := by
      apply pow_shrink_inv_smul_bound he' hlo _ _ hhi.le (hnorm e e')
      · simpa only [he, mul_one] using (hbounds e).1
      · simpa only [he', mul_one] using (hbounds e').1
    _ ≤ D * (A * (B * ‖z - z'‖) ^ α) := mul_le_mul_of_nonneg_left hegap hD.le
    _ = _ := by rw [Real.mul_rpow hB.le (norm_nonneg _)]; ring

end FPPLattice
