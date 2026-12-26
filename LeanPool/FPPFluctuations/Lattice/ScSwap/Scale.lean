/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Testing
import LeanPool.FPPFluctuations.Lattice.ScSwap.Core
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection and reciprocal comparison for the scale

Reflection preserves the entire admissible set defining the scale. In the
reciprocal comparison we test a multiple of the positive solution, using the
linear growth inequality for convex second differences.
-/

public section

namespace FPPLattice

open CurvatureVariance Set

private theorem scSwap_secondDiff_neg_left (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (t u : ℝ) :
    secondDiff μ (-t) u = secondDiff μ t u := by
  have h (x : ℝ) : slopeCost μ (-x) = slopeCost μ x := (hrefl 1 x).symm
  rw [secondDiff, secondDiff, show -t + u = -(t - u) by ring,
    show -t - u = -(t + u) by ring, h, h, h, add_comm (slopeCost μ (t - u))]

/-- Reflection in the horizontal axis preserves the scale at every amplitude and length. -/
theorem scSwap_scaleRA_neg (μ : PtNorm 1)
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b))) (A s t : ℝ) :
    scaleRA μ A s (-t) = scaleRA μ A s t := by
  unfold scaleRA scaleR
  simp_rw [scSwap_secondDiff_neg_left μ hrefl]

private theorem scSwap_scaleRA_le (μ : PtNorm 1) {t t' A s c₁ c₂ C : ℝ}
    (hA : 0 < A) (hs : 0 < s) (hC : 1 ≤ C) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁C : 1 ≤ c₁ * C) (hc₁c₂C : 1 ≤ c₁ * c₂ * C)
    (hcompare : ∀ u : ℝ, 0 < u → c₂ * secondDiff μ t (c₁ * u) ≤ secondDiff μ t' u) :
    scaleRA μ A s t' ≤ C * scaleRA μ A s t := by
  let R := scaleRA μ A s t
  obtain ⟨hR, hR_eq⟩ := scaleRA_spec μ hA hs t
  change 0 < R at hR
  change s * secondDiff μ t (R ^ 2 / (A ^ 2 * s)) = R at hR_eq
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCR := mul_pos hC₀ hR
  let u := (C * R) ^ 2 / (A ^ 2 * s)
  have hu : 0 < u := div_pos (pow_pos hCR _) (mul_pos (pow_pos hA _) hs)
  let k := c₁ * C ^ 2
  have hk : 1 ≤ k := by
    change 1 ≤ c₁ * C ^ 2
    rw [sq, ← mul_assoc]
    exact hc₁C.trans (le_mul_of_one_le_right (zero_le_one.trans hc₁C) hC)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have harg : c₁ * u / k = R ^ 2 / (A ^ 2 * s) := by
    dsimp only [u, k]
    field_simp [hc₁.ne', hC₀.ne']
  have hgrow := secondDiff_div_le μ t (mul_pos hc₁ hu).le hk
  rw [harg] at hgrow
  have hscaled := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk₀).mp hgrow) hs.le
  rw [← mul_assoc, hR_eq] at hscaled
  have hkC : C ≤ c₂ * k := by
    calc
      C = 1 * C := (one_mul C).symm
      _ ≤ (c₁ * c₂ * C) * C := mul_le_mul_of_nonneg_right hc₁c₂C hC₀.le
      _ = c₂ * k := by dsimp only [k]; ring
  apply scaleRA_le_of_le_mul_secondDiff μ hA hs t' hCR
  change C * R ≤ s * secondDiff μ t' u
  calc
    C * R ≤ (c₂ * k) * R := mul_le_mul_of_nonneg_right hkC hR.le
    _ = c₂ * (R * k) := by ring
    _ ≤ c₂ * (s * secondDiff μ t (c₁ * u)) := mul_le_mul_of_nonneg_left hscaled hc₂.le
    _ = s * (c₂ * secondDiff μ t (c₁ * u)) := by ring
    _ ≤ s * secondDiff μ t' u := mul_le_mul_of_nonneg_left (hcompare u hu) hs.le

/-- The scales at a slope and at its reflected reciprocal are comparable uniformly in amplitude
and length. -/
theorem scaleRA_swap (μ : PtNorm 1) (hswap : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 b a))
    (hrefl : ∀ a b : ℝ, μ.val (pt2 a b) = μ.val (pt2 a (-b)))
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 1 ≤ |t| → |t| ≤ 4 → ∀ A s : ℝ, 0 < A → 0 < s →
      scaleRA μ A s t ≤ C * scaleRA μ A s (1 / |t|) ∧
        scaleRA μ A s (1 / |t|) ≤ C * scaleRA μ A s t := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hcompare⟩ := scSwap_secondDiff_inv μ hswap hrefl hS
  let C := max 1 (max c₁⁻¹ (c₁ * c₂)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hfactor (x : ℝ) (hx : 0 < x) (h : x⁻¹ ≤ C) : 1 ≤ x * C := by
    calc
      1 = x * x⁻¹ := (mul_inv_cancel₀ hx.ne').symm
      _ ≤ x * C := mul_le_mul_of_nonneg_left h hx.le
  have hc₁C := hfactor c₁ hc₁ ((le_max_left _ _).trans (le_max_right _ _))
  have hc₁c₂C := hfactor (c₁ * c₂) (mul_pos hc₁ hc₂)
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun t ht ht' A s hA hs => ?_⟩
  have habs : scaleRA μ A s t = scaleRA μ A s |t| := by
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), scSwap_scaleRA_neg μ hrefl]
  rw [habs, one_div]
  have hmem : |t| ∈ Icc (1 / 4 : ℝ) 4 :=
    ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1).trans ht, ht'⟩
  have ht₀ := zero_lt_one.trans_le ht
  have hrec : |t|⁻¹ ∈ Icc (1 / 4 : ℝ) 4 := by
    constructor
    · rw [← one_div, le_div_iff₀ ht₀]
      linarith only [ht']
    · exact (inv_le_one_of_one_le₀ ht).trans (by norm_num)
  have hreverse := hcompare _ hrec
  simp only [inv_inv] at hreverse
  exact ⟨scSwap_scaleRA_le μ hA hs hC hc₁ hc₂ hc₁C hc₁c₂C hreverse,
    scSwap_scaleRA_le μ hA hs hC hc₁ hc₂ hc₁C hc₁c₂C (hcompare _ hmem)⟩

end FPPLattice
