/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import LeanPool.RareDistances.Plane
public import Mathlib.Analysis.LocallyConvex.Separation

/-! Strict supporting lines for vertices of finite planar convex hulls. -/

@[expose] public section

open Finset

namespace RareDistances

open scoped Classical in
/-- A vertex of the convex hull of `S` is the strict maximum over `S` of some non-zero
linear functional. -/
theorem exists_strict_supporting_normal {S : Finset ℂ} {p : ℂ} (hp : p ∈ hullVertices S) :
    ∃ ν : ℂ, ν ≠ 0 ∧ ∀ q ∈ S, q ≠ p → q.re * ν.re + q.im * ν.im < p.re * ν.re + p.im * ν.im := by
  obtain ⟨-, hpc⟩ := mem_filter.1 hp
  by_cases hne : ∃ q ∈ S, q ≠ p
  · obtain ⟨q₀, hq₀, hq₀p⟩ := hne
    have hconv : Convex ℝ (convexHull ℝ (↑(S.erase p) : Set ℂ)) := convex_convexHull ℝ _
    have hclosed : IsClosed (convexHull ℝ (↑(S.erase p) : Set ℂ)) :=
      ((S.erase p).finite_toSet.isCompact_convexHull ℝ).isClosed
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv hclosed hpc
    have hlt : ∀ q ∈ S, q ≠ p → f q < f p := fun q hq hqp =>
      (hf q (subset_convexHull ℝ _ (mem_coe.2 (mem_erase.2 ⟨hqp, hq⟩)))).trans hu
    have hfz : ∀ z : ℂ, f z = z.re * f 1 + z.im * f Complex.I := by
      intro z
      have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
    refine ⟨⟨f 1, f Complex.I⟩, ?_, ?_⟩
    · intro h0
      have h1 : f 1 = 0 := congrArg Complex.re h0
      have h2 : f Complex.I = 0 := congrArg Complex.im h0
      have := hlt q₀ hq₀ hq₀p
      rw [hfz q₀, hfz p, h1, h2] at this
      simp at this
    · intro q hq hqp
      have := hlt q hq hqp
      rw [hfz q, hfz p] at this
      exact this
  · exact ⟨1, one_ne_zero, fun q hq hqp => absurd ⟨q, hq, hqp⟩ hne⟩

end RareDistances
