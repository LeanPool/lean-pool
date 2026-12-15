/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryStageInterface
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds

/-! # Definition-independent assembly of geometric seams

Literal decompositions and quotient preservation supply the algebraic side
of a triangle. Geometric existence and freeness are kept separate.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Normalization preserves the quotient class already at the partial stage. -/
theorem RankNormalizationHypotheses.preserves_coset {m n s : ℕ}
    (h : RankNormalizationHypotheses m n s) (x : FreeGroup (Fin m)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i))
        (rankCanonicalForm n s x) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators n i)) x := by
  have hmem : rankCanonicalForm n s x ∈ canonicalWords n s := by
    rw [h.image]
    exact ⟨x, rfl⟩
  exact (h.classify _ _).mp (h.fixed _ hmem)

/-- A literal two-sided seam satisfies the triangle's group relation; this
uses quotient equality, not membership in the generating relator set. -/
theorem rank_product_seam_mem_normalClosure {m n s : ℕ}
    (h : RankNormalizationHypotheses m n s)
    (A B p q X d₁ d₂ d₃ : FreeGroup (Fin m))
    (hleft : A.toWord = p.toWord ++ d₁.toWord ++ X.toWord)
    (hright : B.toWord = X⁻¹.toWord ++ d₂.toWord ++ q.toWord)
    (hout : (rankCanonicalForm n s (A * B)).toWord =
      p.toWord ++ d₃.toWord ++ q.toWord) :
    d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure (⋃ i ≤ s, relators n i) := by
  have hA : A = p * d₁ * X := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hB : B = X⁻¹ * d₂ * q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hright
  have hC : rankCanonicalForm n s (A * B) = p * d₃ * q := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hout
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators (m := m) n i))
  have hcoset := h.preserves_coset (A * B)
  rw [hC, hA, hB] at hcoset
  have hmiddle : f d₃ = f d₁ * f d₂ := by
    have hc := congrArg (fun t => (f p)⁻¹ * t * (f q)⁻¹) hcoset
    simpa only [f, map_mul, map_inv, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel, mul_inv_cancel_left, mul_one] using hc
  apply (QuotientGroup.eq_one_iff _).mp
  change f (d₁ * d₂ * d₃⁻¹) = 1
  rw [map_mul, map_mul, map_inv, ← hmiddle, mul_inv_cancel]

/-- The same quotient argument for a one-sided seam. -/
theorem rank_prefix_seam_mem_normalClosure {m n s : ℕ}
    (h : RankNormalizationHypotheses m n s)
    (a p d₁ d₃ : FreeGroup (Fin m))
    (hleft : a.toWord = p.toWord ++ d₁.toWord)
    (hout : (rankCanonicalForm n s a).toWord = p.toWord ++ d₃.toWord) :
    d₁ * 1 * d₃⁻¹ ∈ Subgroup.normalClosure (⋃ i ≤ s, relators n i) := by
  have ha : a = p * d₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hleft
  have hc : rankCanonicalForm n s a = p * d₃ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hout
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ s, relators (m := m) n i))
  have hcoset := h.preserves_coset a
  rw [hc, ha] at hcoset
  have hmiddle : f d₃ = f d₁ := by
    have hq := congrArg (fun t => (f p)⁻¹ * t) hcoset
    simpa only [f, map_mul, inv_mul_cancel_left] using hq
  apply (QuotientGroup.eq_one_iff _).mp
  change f (d₁ * 1 * d₃⁻¹) = 1
  rw [mul_one, map_mul, map_inv, ← hmiddle, mul_inv_cancel]

end BurnsideX.Proof
