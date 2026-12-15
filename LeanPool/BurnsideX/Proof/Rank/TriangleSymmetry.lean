/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-! # Symmetry of canonical triangles -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reversing the boundary orientation reverses the incoming sides and
inverts all three labels. Normal-closure membership is checked in its quotient. -/
theorem IsCanonicalTriangle.reverse {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    {d₁ d₂ d₃ : FreeGroup (Fin m)} (h : IsCanonicalTriangle n i d₁ d₂ d₃) :
    IsCanonicalTriangle n i d₂⁻¹ d₁⁻¹ d₃⁻¹ := by
  obtain ⟨h₁, h₂, h₃, hrel⟩ := (isCanonicalTriangle_iff n i d₁ d₂ d₃).mp h
  apply (isCanonicalTriangle_iff n i d₂⁻¹ d₁⁻¹ d₃⁻¹).mpr
  refine ⟨h₂.inv_upto hcore, h₁.inv_upto hcore, h₃.inv_upto hcore, ?_⟩
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have heq : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using hrel
  apply (QuotientGroup.eq_one_iff _).mp
  change f (d₂⁻¹ * d₁⁻¹ * (d₃⁻¹)⁻¹) = 1
  calc
    _ = (f (d₁ * d₂))⁻¹ * f d₃ := by
      simp only [map_mul, map_inv, inv_inv, mul_inv_rev]
    _ = 1 := by rw [heq, inv_mul_cancel]

/-- Reversing a realized product gives a realized inverse product. The
cancelled word stays the same; the input order and all boundary sides reverse. -/
theorem TriangleRealizes.reverse {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    {A B p q X d₁ d₂ d₃ : FreeGroup (Fin m)}
    (h : TriangleRealizes n i A B p q X d₁ d₂ d₃) :
    TriangleRealizes n i B⁻¹ A⁻¹ q⁻¹ p⁻¹ X d₂⁻¹ d₁⁻¹ d₃⁻¹ := by
  obtain ⟨htri, hleft, hright, hred, hprod⟩ :=
    (triangleRealizes_iff n i A B p q X d₁ d₂ d₃).mp h
  apply (triangleRealizes_iff n i B⁻¹ A⁻¹ q⁻¹ p⁻¹ X d₂⁻¹ d₁⁻¹ d₃⁻¹).mpr
  refine ⟨htri.reverse hcore, ?_, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev hright
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev hleft
  · have hredinv : FreeGroup.IsReduced
        (FreeGroup.invRev (p.toWord ++ d₁.toWord ++ d₂.toWord ++ q.toWord)) := by
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      rw [FreeGroup.reduce_invRev, hred.reduce_eq]
    simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv, List.append_assoc]
      using hredinv
  · have hinv : rankCanonicalForm n i (B⁻¹ * A⁻¹) =
        (rankCanonicalForm n i (A * B))⁻¹ := by
      rw [← mul_inv_rev, (hcore i le_rfl).inv]
    rw [hinv, FreeGroup.toWord_inv, hprod]
    simp only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv, List.append_assoc]

end BurnsideX.Proof
