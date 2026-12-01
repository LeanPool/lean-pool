/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PrefixClasses

/-! # Coherence of a surviving cut under two turn orders -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- If normalization of a left action retains a suffix, its remaining
prefix has exactly the quotient class obtained by that left action. -/
theorem prefix_coset_of_normalized_left_action {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A B H : FreeGroup (Fin m))
    (P Q T : List (Fin m × Bool)) (hA : A.toWord = P ++ T) (hB : B.toWord = Q ++ T)
    (hnormal : B = rankCanonicalForm n i (H * A)) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (FreeGroup.mk Q) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (H * FreeGroup.mk P) := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have hAfactor : A = FreeGroup.mk P * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hA
  have hBfactor : B = FreeGroup.mk Q * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hB
  apply mul_right_cancel (b := f (FreeGroup.mk T))
  calc
    f (FreeGroup.mk Q) * f (FreeGroup.mk T) = f B := by rw [hBfactor, map_mul]
    _ = f (H * A) := by rw [hnormal]; exact rankCanonicalForm_preserves_coset hcore _
    _ = f (H * FreeGroup.mk P) * f (FreeGroup.mk T) := by simp only [hAfactor, map_mul, mul_assoc]

/-- Two commuting turn orders transport a retained cut to the same position.
The right action leaves its prefix intact; the left action retains its suffix.
Prefix-class injectivity in the common final canonical word identifies both
positions, even if its letters occur elsewhere in that word. -/
theorem marked_cut_eq_of_commuting_contexts {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n i triangles) (A B₁ B₂ C H : FreeGroup (Fin m))
    (hC : C ∈ canonicalWords n i) (P₀ T₀ P₁ T₁ P₂ T₂ : List (Fin m × Bool))
    (hA : A.toWord = P₀ ++ T₀) (hB₁ : B₁.toWord = P₁ ++ T₀)
    (hB₂ : B₂.toWord = P₀ ++ T₂) (hC₁ : C.toWord = P₁ ++ T₁) (hC₂ : C.toWord = P₂ ++ T₂)
    (hnormal₁ : B₁ = rankCanonicalForm n i (H * A))
    (hnormal₂ : C = rankCanonicalForm n i (H * B₂)) : P₁ = P₂ ∧ T₁ = T₂ := by
  have hprefix₁ := prefix_coset_of_normalized_left_action hcore A B₁ H P₀ P₁ T₀ hA hB₁ hnormal₁
  have hprefix₂ := prefix_coset_of_normalized_left_action hcore B₂ C H P₀ P₂ T₂ hB₂ hC₂ hnormal₂
  have hP : P₁ = P₂ := hcore.eq_of_prefixes_of_coset_eq C hC P₁ P₂
    ⟨T₁, hC₁.symm⟩ ⟨T₂, hC₂.symm⟩ (hprefix₁.trans hprefix₂.symm)
  refine ⟨hP, ?_⟩
  apply List.append_cancel_left (as := P₁)
  simpa only [← hP] using hC₁.symm.trans hC₂

end BurnsideX.Proof
