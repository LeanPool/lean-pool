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
public import LeanPool.FPPFluctuations.Lattice.Dual.Support
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import Mathlib.Analysis.Calculus.Darboux
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.TimeConstantNorm
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Coordinates and uniform bounds for the supports used at a switch. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem cone_pt2_ext {u v : Pt 1} (h₁ : u.fst = v.fst)
    (h₂ : u.snd 0 = v.snd 0) : u = v := by
  apply WithLp.ofLp_injective
  apply Prod.ext h₁
  apply PiLp.ext
  intro i
  fin_cases i
  exact h₂

private theorem cone_pt2_basis (a b : ℝ) : pt2 a b = a • pt2 1 0 + b • pt2 0 1 := by
  apply cone_pt2_ext
  · change a = a * 1 + b * 0
    ring
  · change b = a * 0 + b * 1
    ring

theorem cone_pt2_one_ne_zero (t : ℝ) : pt2 1 t ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg WithLp.fst h : (1 : ℝ) = 0)

private theorem cone_vertical_pos (μ : PtNorm 1) : 0 < μ.val (pt2 0 1) := by
  refine lt_of_le_of_ne (apply_nonneg _ _) fun h => ?_
  have he := μ.property _ h.symm
  exact one_ne_zero (congrArg (fun z : Pt 1 => z.snd 0) he : (1 : ℝ) = 0)

private theorem cone_vertical_le (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (a b : ℝ) :
    μ.val (pt2 0 1) * |b| ≤ μ.val (pt2 a b) := by
  have href : μ.val (pt2 (-a) b) = μ.val (pt2 a b) := by
    have hneg : pt2 (-a) (-b) = -pt2 a b := cone_pt2_ext rfl rfl
    rw [hrefl (-a) b, hneg, map_neg_eq_map]
  have hsum : pt2 a b + pt2 (-a) b = (2 : ℝ) • (b • pt2 0 1) := by
    apply cone_pt2_ext
    · change a + -a = 2 * (b * 0)
      ring
    · change b + b = 2 * (b * 1)
      ring
  have h := map_add_le_add μ.val (pt2 a b) (pt2 (-a) b)
  rw [hsum, href, map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith only [h]

private theorem cone_slopeCost_hasDerivAt (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t : ℝ) :
    HasDerivAt (slopeCost μ) (fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 0 1)) t := by
  have hchart : HasDerivAt (fun s : ℝ => pt2 1 s) (pt2 0 1) t := by
    have hchart_eq (s : ℝ) : pt2 1 s = pt2 1 0 + s • pt2 0 1 := by
      rw [cone_pt2_basis 1 s, one_smul]
    have hfun : (fun s : ℝ => pt2 1 s) = fun s => pt2 1 0 + s • pt2 0 1 := funext hchart_eq
    rw [hfun]
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id t).smul_const (pt2 0 1)).const_add (pt2 1 0))
  exact (hC1.1 _ (cone_pt2_one_ne_zero t)).hasFDerivAt.comp_hasDerivAt t hchart

theorem cone_support_apply_pt2 (μ : PtNorm 1) {α : ℝ}
    (hC1 : IsC1HolderOnCircle μ α) (t a b : ℝ) :
    fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 a b) =
      a * fderiv ℝ (fun z => μ.val z) (pt2 1 t) (pt2 1 0) + b * deriv (slopeCost μ) t := by
  have hpt := cone_pt2_basis a b
  conv_lhs => rw [hpt]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    (cone_slopeCost_hasDerivAt μ hC1 t).deriv]

/-- The Euclidean coordinate vector represents the given functional on the whole plane. -/
theorem cone_support_coordinates (D : Pt 1 →L[ℝ] ℝ) (v : Pt 1) :
    inner ℝ (pt2 (D (pt2 1 0)) (D (pt2 0 1))) v = D v := by
  rw [powPatch_inner_coords]
  change D (pt2 1 0) * v.fst + D (pt2 0 1) * v.snd 0 = D v
  have hv : v = pt2 v.fst (v.snd 0) := cone_pt2_ext rfl rfl
  conv_rhs => rw [hv, cone_pt2_basis, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- A dominated functional's coordinate vector has the same uniform norm bound. -/
theorem cone_support_norm_le (μ : PtNorm 1) (D : Pt 1 →L[ℝ] ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hμ : ∀ v, μ.val v ≤ L * ‖v‖) (hD : ∀ v, D v ≤ μ.val v) :
    ‖pt2 (D (pt2 1 0)) (D (pt2 0 1))‖ ≤ L := by
  let q := pt2 (D (pt2 1 0)) (D (pt2 0 1))
  change ‖q‖ ≤ L
  by_cases h : q = 0
  · simpa only [h, norm_zero] using hL
  have hq : ‖q‖ ^ 2 ≤ L * ‖q‖ := by
    rw [← real_inner_self_eq_norm_sq, cone_support_coordinates]
    exact (hD q).trans (hμ q)
  exact le_of_mul_le_mul_right (by simpa only [pow_two] using hq) (norm_pos_iff.mpr h)

/-- The horizontal coordinate of the price-selected support stays uniformly positive. -/
theorem cone_exists_terminal_support_lower (μ : PtNorm 1)
    (hC1 : IsC1HolderOnCircle μ (1 / 4))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) {κ : ℝ} (hκ : 0 < κ) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, |deriv (slopeCost μ) t| ≤ μ.val (pt2 0 1) - κ →
      b ≤ fderiv ℝ (fun v => μ.val v) (pt2 1 t) (pt2 1 0) := by
  obtain ⟨lo, _, hlo, _, hμ⟩ := CurvatureVariance.Infra.FPP.PtNorm.exists_bounds μ
  let m := μ.val (pt2 0 1)
  have hm : 0 < m := cone_vertical_pos μ
  refine ⟨min (lo / 2) (κ * (lo / (2 * m))), lt_min (by positivity) (by positivity), ?_⟩
  intro t hp
  let D := fderiv ℝ (fun v => μ.val v) (pt2 1 t)
  let p := deriv (slopeCost μ) t
  have he := fderiv_apply_self μ (cone_pt2_one_ne_zero t) (hC1.1 _ (cone_pt2_one_ne_zero t))
  rw [cone_support_apply_pt2 μ hC1, one_mul] at he
  change D (pt2 1 0) + t * p = μ.val (pt2 1 t) at he
  have hprod : t * p ≤ |t| * (m - κ) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  have hprod' : t * p ≤ |t| * m := hprod.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ hκ.le) (abs_nonneg _))
  have hvert : m * |t| ≤ μ.val (pt2 1 t) := cone_vertical_le μ hrefl 1 t
  have hunit := stripCompare_abs_fst_le_norm (pt2 1 t)
  change |(1 : ℝ)| ≤ _ at hunit
  rw [abs_one] at hunit
  have hlow : lo ≤ μ.val (pt2 1 t) :=
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit hlo.le :
      lo ≤ lo * ‖pt2 1 t‖).trans (hμ _).1
  by_cases ht : |t| ≤ lo / (2 * m)
  · apply (min_le_left _ _).trans
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * m)).mp ht
    linarith only [he, hprod', hlow, hh]
  · apply (min_le_right _ _).trans
    have hh := mul_le_mul_of_nonneg_left (le_of_not_ge ht) hκ.le
    linarith only [he, hprod, hvert, hh]

end FPPCurvature
