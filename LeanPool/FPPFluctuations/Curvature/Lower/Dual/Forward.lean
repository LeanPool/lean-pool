/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Slope bounds and forward directions for the support of a reflection-symmetric planar norm. -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

private theorem dual_pt2_ext {u v : Pt 1} (h₁ : u.fst = v.fst)
    (h₂ : u.snd 0 = v.snd 0) : u = v := by
  apply WithLp.ofLp_injective
  apply Prod.ext h₁
  apply PiLp.ext
  intro i
  fin_cases i
  exact h₂

private theorem dual_pt2_basis (a b : ℝ) : pt2 a b = a • pt2 1 0 + b • pt2 0 1 := by
  apply dual_pt2_ext
  · change a = a * 1 + b * 0
    ring
  · change b = a * 0 + b * 1
    ring

private theorem dual_pt2_one_ne_zero (t : ℝ) : pt2 1 t ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg WithLp.fst h : (1 : ℝ) = 0)

private theorem dual_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) fun h => ?_
  have he := μ.property _ h.symm
  exact one_ne_zero (congrArg (fun z : Pt 1 => z.snd 0) he : (1 : ℝ) = 0)

private theorem dual_vertical_le (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (a b : ℝ) :
    μ.val (pt2 0 1) * |b| ≤ μ.val (pt2 a b) := by
  have href : μ.val (pt2 (-a) b) = μ.val (pt2 a b) := by
    have hneg : pt2 (-a) (-b) = -pt2 a b := dual_pt2_ext rfl rfl
    rw [hrefl (-a) b, hneg, map_neg_eq_map]
  have hsum : pt2 a b + pt2 (-a) b = (2 : ℝ) • (b • pt2 0 1) := by
    apply dual_pt2_ext
    · change a + -a = 2 * (b * 0)
      ring
    · change b + b = 2 * (b * 1)
      ring
  have h := map_add_le_add μ.val (pt2 a b) (pt2 (-a) b)
  rw [hsum, href, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h]

private theorem dual_slopeCost_hasDerivAt (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t : ℝ) :
    HasDerivAt (slopeCost μ) (fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 0 1)) t := by
  have hchart : HasDerivAt (fun s : ℝ => pt2 1 s) (pt2 0 1) t := by
    have hchart_eq (s : ℝ) : pt2 1 s = pt2 1 0 + s • pt2 0 1 := by
      rw [dual_pt2_basis 1 s, one_smul]
    have hfun : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := funext hchart_eq
    rw [hfun]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (pt2 0 1)).const_add (pt2 1 0))
  exact (hC1.1 _ (dual_pt2_one_ne_zero t)).hasFDerivAt.comp_hasDerivAt t hchart

private theorem dual_support_apply_pt2 (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t a b : ℝ) :
    fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 a b) =
      a * fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 1 0) + b * deriv (slopeCost μ) t := by
  have hpt := dual_pt2_basis a b
  conv_lhs => rw [hpt]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    (dual_slopeCost_hasDerivAt μ hC1 t).deriv]

/-- At pl:1290, every slope in the interior vertical band has a preimage under the slope
derivative, and all its preimages lie in a bounded window. -/
theorem exists_deriv_slopeCost_eq_bounded (μ : PtNorm 1) {α : ℝ} (_hα : 0 < α)
    (hC1 : IsC1HolderOnCircle μ α)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (κ : ℝ) (hκ : 0 < κ) :
    ∃ T : ℝ, 0 < T ∧ ∀ p : ℝ, |p| ≤ μ.val (pt2 0 1) - κ →
      (∃ t : ℝ, deriv (slopeCost μ) t = p) ∧
      ∀ t : ℝ, deriv (slopeCost μ) t = p → |t| ≤ T := by
  let A := μ.val (pt2 1 0)
  let m := μ.val (pt2 0 1)
  let T := (A + 1) / κ
  have hA : 0 ≤ A := apply_nonneg _ _
  have hT : 0 < T := by dsimp [T]; positivity
  have hκT : κ * T = A + 1 := by
    dsimp [T]
    rw [mul_comm κ, div_mul_cancel₀ _ hκ.ne']
  -- Euler’s identity and the vertical projection bound control the endpoint slopes.
  have htangent (t : ℝ) : m * |t| ≤ A + t * deriv (slopeCost μ) t := by
    have ht := dual_pt2_one_ne_zero t
    have hd := hC1.1 _ ht
    have he := fderiv_apply_self μ ht hd
    rw [dual_support_apply_pt2 μ hC1, one_mul] at he
    have hl := dual_vertical_le μ hrefl 1 t
    rw [← he] at hl
    exact hl.trans (add_le_add_left (fderiv_apply_le_norm μ ht hd _) _)
  refine ⟨T, hT, fun p hp => ⟨?_, ?_⟩⟩
  · have hl := htangent (-T)
    have hr := htangent T
    rw [abs_neg, abs_of_pos hT] at hl
    rw [abs_of_pos hT] at hr
    have hp' : |p| ≤ m - κ := hp
    have hmul₁ := mul_le_mul_of_nonneg_left (abs_le.mp hp').1 hT.le
    have hmul₂ := mul_le_mul_of_nonneg_left (abs_le.mp hp').2 hT.le
    have hleft : deriv (slopeCost μ) (-T) < p := by
      apply lt_of_mul_lt_mul_left _ hT.le
      nlinarith only [hl, hmul₁, hκT]
    have hright : p < deriv (slopeCost μ) T := by
      apply lt_of_mul_lt_mul_left _ hT.le
      nlinarith only [hr, hmul₂, hκT]
    obtain ⟨t, _, ht⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt
      (f := slopeCost μ) (f' := deriv (slopeCost μ))
      (neg_le_self hT.le) (fun s _ =>
        (dual_slopeCost_hasDerivAt μ hC1 s).differentiableAt.hasDerivAt.hasDerivWithinAt)
      hleft hright
    exact ⟨t, ht⟩
  · intro t ht
    have hh := htangent t
    rw [ht] at hh
    have hp' : |p| ≤ m - κ := hp
    have hprod : t * p ≤ |t| * (m - κ) := by
      calc
        t * p ≤ |t * p| := le_abs_self _
        _ = |t| * |p| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
    apply le_of_mul_le_mul_left _ hκ
    nlinarith only [hh, hprod, hκT]

/-- The uniform forward bound of s:forward (pl:1290–1296). -/
theorem exists_fst_ge_of_fderiv_close (μ : PtNorm 1) {α : ℝ} (_hα : 0 < α)
    (hC1 : IsC1HolderOnCircle μ α)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (κ : ℝ) (hκ : 0 < κ) :
    ∃ β : ℝ, 0 < β ∧ ∀ (t : ℝ) (e : Pt 1), ‖e‖ = 1 →
      |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ →
      ‖fderiv ℝ (fun z => μ.val z) e - fderiv ℝ (fun z => μ.val z) (pt2 1 t)‖ ≤ β →
      β ≤ e.fst := by
  obtain ⟨lo, _, hlo, _, hbounds⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  let A := μ.val (pt2 1 0)
  let m := μ.val (pt2 0 1)
  let β := (κ / m * lo) / (A + 1)
  have hA : 0 ≤ A := apply_nonneg _ _
  have hm : 0 < m := dual_vertical_pos μ
  have hden : 0 < A + 1 := by positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβeq : β * (A + 1) = κ / m * lo := div_mul_cancel₀ _ hden.ne'
  refine ⟨β, hβ, fun t e he hp hclose => ?_⟩
  let p := deriv (slopeCost μ) t
  let q := fderiv ℝ (fun z => μ.val z) (pt2 1 t)
  let x := e.fst
  let y := e.snd 0
  have hp' : |p| ≤ m - κ := hp
  have hmκ : 0 ≤ m - κ := (abs_nonneg _).trans hp'
  have ht := dual_pt2_one_ne_zero t
  have hd := hC1.1 _ ht
  have hqA : q (pt2 1 0) ≤ A := fderiv_apply_le_norm μ ht hd _
  have hqt : q (pt2 1 0) + t * p = μ.val (pt2 1 t) := by
    have hh := fderiv_apply_self μ ht hd
    rwa [dual_support_apply_pt2 μ hC1, one_mul] at hh
  have hqpos : 0 < q (pt2 1 0) := by
    by_cases hz : t = 0
    · rw [hz, zero_mul, add_zero] at hqt
      have hpos : 0 < μ.val (pt2 1 0) := lt_of_le_of_ne (apply_nonneg μ.val _) (fun h =>
        dual_pt2_one_ne_zero 0 (μ.property _ h.symm))
      rw [hqt]
      exact hpos
    · have hvert : m * |t| ≤ μ.val (pt2 1 t) := dual_vertical_le μ hrefl 1 t
      have hprod : t * p ≤ |t| * (m - κ) := by
        calc
          _ ≤ |t * p| := le_abs_self _
          _ = |t| * |p| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hp' (abs_nonneg _)
      nlinarith only [hqt, hvert, hprod, mul_pos hκ (abs_pos.mpr hz)]
  have he' : pt2 x y = e := dual_pt2_ext rfl rfl
  have hqe : q e = x * q (pt2 1 0) + y * p := by
    conv_lhs => rw [← he']
    exact dual_support_apply_pt2 μ hC1 t x y
  have he₀ : e ≠ 0 := norm_pos_iff.mp (by rw [he]; exact one_pos)
  have hgap : μ.val e - q e ≤ β := by
    let D := fderiv ℝ (fun z => μ.val z) e
    have hself : D e = μ.val e := fderiv_apply_self μ he₀ (hC1.1 _ he₀)
    calc
      _ = (D - q) e := by rw [sub_apply, hself]
      _ ≤ ‖(D - q) e‖ := le_abs_self _
      _ ≤ β := by
        rw [← mul_one β, ← he]
        exact ((D - q).le_opNorm e).trans (mul_le_mul_of_nonneg_right hclose (norm_nonneg e))
  have hy : |y| ≤ μ.val e / m := by
    apply (le_div_iff₀ hm).mpr
    rw [mul_comm, ← he']
    exact dual_vertical_le μ hrefl x y
  -- The slope margin keeps the vertical term below the norm by a fixed fraction.
  have hprod : y * p ≤ (m - κ) * (μ.val e / m) := by
    calc
      _ ≤ |y * p| := le_abs_self _
      _ = |p| * |y| := by rw [abs_mul, mul_comm]
      _ ≤ _ := mul_le_mul hp' hy (abs_nonneg _) hmκ
  have hlow : lo ≤ μ.val e := by simpa only [he, mul_one] using (hbounds e).1
  have hscale := mul_le_mul_of_nonneg_left hlow (div_nonneg hκ.le hm.le)
  have hsplit : (m - κ) * (μ.val e / m) + κ / m * μ.val e = μ.val e := by
    field_simp
    ring
  by_contra! hxb
  have hqx : x * q (pt2 1 0) < β * A :=
    (mul_lt_mul_of_pos_right hxb hqpos).trans_le (mul_le_mul_of_nonneg_left hqA hβ.le)
  nlinarith only [hgap, hqe, hprod, hscale, hsplit, hqx, hβeq]

end FPPCurvature
