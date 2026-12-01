/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface

/-! # The partial successor geometry stage

These proof bundles carry the same selected objects as the rank induction.
They contain no implementations or automatic existence assumptions.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Periodic gluing before the product witnesses have been selected. -/
structure RankPeriodicGluingHypotheses (m n s : ℕ) : Prop where
  extend : ∀ a : FreeGroup (Fin m), IsPrimitive a →
    a ^ n ∉ (⋃ i ≤ s, relators n i) → ∀ L₁ R₁ L₂ R₂ : FreeGroup (Fin m),
      FreeGroup.IsReduced (L₁.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₁.toWord) →
      FreeGroup.IsReduced (L₂.toWord ++ (List.replicate 15 a.toWord).flatten ++ R₂.toWord) →
      L₁ * a ^ 15 * R₁ ∈ canonicalWords n s → L₂ * a ^ 15 * R₂ ∈ canonicalWords n s →
      ∀ N, 15 ≤ N → L₁ * a ^ N * R₂ ∈ canonicalWords n s ∧
        FreeGroup.IsReduced (L₁.toWord ++ (List.replicate N a.toWord).flatten ++ R₂.toWord)

/-- The product stage deliberately does not assume its later prefix law. -/
structure RankProductGeometryHypotheses (m n s : ℕ)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)) : Prop extends
      RankPeriodicGluingHypotheses m n s where
  triangle : ∀ A ∈ canonicalWords (m := m) n s, ∀ B ∈ canonicalWords n s,
    let (p, q, X, d₁, d₂, d₃) := triangles s A B
    TriangleRealizes n s A B p q X d₁ d₂ d₃ ∧
      (0 < s →
        let (p₀, q₀, X₀, e₁, e₂, e₃) := triangles (s - 1) A B
        X = X₀ ∧ p.toWord <+: p₀.toWord ∧ q.toWord <:+ q₀.toWord ∧
          (d₁ = e₁ → d₂ = e₂ → d₃ = e₃))

/-- The preliminary multiplication proposition has a free output seam; its
input seams need not yet be free. In particular this is not a triangle law. -/
structure RankProductSeamHypotheses (m n s : ℕ)
    (A B p q X M₁ M₂ M₃ : FreeGroup (Fin m)) : Prop where
  left : A.toWord = p.toWord ++ M₁.toWord ++ X.toWord
  right : B.toWord = X⁻¹.toWord ++ M₂.toWord ++ q.toWord
  reduced : FreeGroup.IsReduced (p.toWord ++ M₁.toWord ++ M₂.toWord ++ q.toWord)
  output : (rankCanonicalForm n s (A * B)).toWord = p.toWord ++ M₃.toWord ++ q.toWord
  output_free : IsPowerFreeModulo n s 15 M₃

/-- The actual inherited prefix witness, including its rank-one provenance. -/
structure RankPrefixBoundaryHypotheses (m n r : ℕ)
    (a p₀ e₁ e₃ : FreeGroup (Fin m)) : Prop where
  triangle : IsCanonicalTriangle n r e₁ 1 e₃
  left : a.toWord = p₀.toWord ++ e₁.toWord
  output : (rankCanonicalForm n r a).toWord = p₀.toWord ++ e₃.toWord
  rankOne : r = 1 → e₁ = 1 ∧ e₃ = 1

end BurnsideX.Proof
