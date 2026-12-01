/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.ConstructionInterface

/-! # The joint immediate ingredients of the successor-rank induction

These are proof interfaces only. The canonical operations and mathematical
objects remain deferred. The normalization and geometric laws share the same
objects and must be developed in the same breadth-first frontier pass.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The canonical representative and quotient laws at one rank, before
choosing its coherent product triangles. -/
structure RankNormalizationHypotheses (m n r : ℕ) : Prop where
  image : canonicalWords (m := m) n r = Set.range (rankCanonicalForm n r)
  nested : 0 < r → canonicalWords (m := m) n r ⊆ canonicalWords n (r - 1)
  immediate : 0 < r → ∀ x ∈ canonicalWords (m := m) n (r - 1),
    ¬HasLargeRankPower n r (rankImmediateThreshold n : ℚ) x → x ∈ canonicalWords n r
  fixed : ∀ x ∈ canonicalWords (m := m) n r, rankCanonicalForm n r x = x
  inv : ∀ x : FreeGroup (Fin m), rankCanonicalForm n r x⁻¹ = (rankCanonicalForm n r x)⁻¹
  classify : ∀ x y : FreeGroup (Fin m),
    rankCanonicalForm n r x = rankCanonicalForm n r y ↔
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) x =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) y
  subword_ne_one : ∀ A ∈ canonicalWords (m := m) n r, ∀ b : FreeGroup (Fin m),
    b ≠ 1 → b.toWord <:+: A.toWord → b ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i)

/-- The selected triangle, gluing and prefix laws at one rank. The triangle
family is a parameter and its coherent selection is a Higher obligation. -/
structure RankGeometryHypotheses (m n r : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop where
  triangle : ∀ A ∈ canonicalWords (m := m) n r, ∀ B ∈ canonicalWords n r,
    let (p, q, X, d₁, d₂, d₃) := triangles r A B
    TriangleRealizes n r A B p q X d₁ d₂ d₃ ∧
      (0 < r →
        let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles (r - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))
  extend : ∀ a : FreeGroup (Fin m), IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ r, relators n i) → ∀ L₁ R₁ L₂ R₂ : FreeGroup (Fin m),
      FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n r → L₂ * a ^ 15 * R₂ ∈ canonicalWords n r →
      ∀ N, 15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n r ∧
        FreeGroup.IsReduced (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)
  prefix_triangle : ∀ A ∈ canonicalWords (m := m) n r, ∀ a : FreeGroup (Fin m),
    a.toWord <+: A.toWord → ∃ p d₁ d₃ : FreeGroup (Fin m),
      IsCanonicalTriangle n r d₁ 1 d₃ ∧ a.toWord = p.toWord ++ d₁.toWord ∧
      (rankCanonicalForm n r a).toWord = p.toWord ++ d₃.toWord

end BurnsideX.Proof
