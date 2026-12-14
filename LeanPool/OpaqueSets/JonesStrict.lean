/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.AllTriangles
public import LeanPool.OpaqueSets.FiniteBodyGap
public import LeanPool.OpaqueSets.PlanarNontriangle
public import LeanPool.OpaqueSets.PlanarCauchy

/-! Strict Jones gaps for unrestricted rectifiable all-line barriers. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory
open scoped ENNReal Pointwise

/-- Every planar convex body has strictly positive excess over half its perimeter. -/
theorem planarJonesGap_positive (K : Set (Space 2)) (hK : FullBody K) : 0 < planarJonesGap K := by
  classical
  let d := diam K
  have hd : 0 ≤ d := diam_nonneg
  let s := (1 + d)⁻¹
  have hs : 0 < s := inv_pos.mpr (by linarith)
  let L := s • K
  have hL : FullBody L := by
    refine ⟨hK.1.image (continuous_const_smul s), hK.2.1.smul s,?_⟩
    change (interior ((fun x : Space 2 => s • x) '' K)).Nonempty
    rw [← (isHomeomorph_smul₀ hs.ne').image_interior]
    exact hK.2.2.image _
  have hdiam (x) (hx : x ∈ L) (y) (hy : y ∈ L) : dist x y ≤ 4 := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    apply (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hK.1.isBounded ha hb) hs.le).trans
    change (1 + d)⁻¹ * d ≤ 4
    rw [← div_eq_inv_mul, div_le_iff₀ (by linarith)]
    linarith
  have hpos : 0 < planarJonesGap L := by
    by_cases htri : ∃ a b c : Space 2, L = convexHull ℝ {a, b, c}
    · obtain ⟨a, b, c, he⟩ := htri
      exact triangle_planarJonesGap_pos hL a b c he
    · push Not at htri
      obtain ⟨ε, hε, he⟩ := nontriangle_angular_barrier_gap hL.1 hL.2.1
        (hL.2.2.mono interior_subset) hdiam htri
      have hper := planar_cauchy_real_of_polytopes polygon_cauchy_perimeter hL
      have hInf := (finite_planar_costs hL.1 (hL.2.2.mono interior_subset) hL.2.1).1
      have hreal := ENNReal.toReal_mono hInf he
      rw [ENNReal.toReal_ofReal (by positivity)] at hreal
      unfold planarJonesGap
      linarith
  change 0 < planarJonesGap (s • K) at hpos
  rw [planarJonesGap_pos_smul hs] at hpos
  exact pos_of_mul_pos_right hpos hs.le

/-- For each fixed compact convex body with nonempty interior, one positive
additive gap works for every countably rectifiable barrier meeting all its lines. -/
theorem fixedBodyJonesGap {m : ℕ} {K : Set (Space (m + 2))} (hK : FullBody K) :
    ∃ g : ℝ, 0 < g ∧ hmeasure (m + 1) (frontier K) / 2 + ENNReal.ofReal g ≤ barrierInf K :=
  fixedBodyGap_of_planar_strict planarJonesGap_positive hK

end OpaqueSets
