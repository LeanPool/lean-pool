/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.CanonicalPrefixTrace
public import LeanPool.BurnsideX.Proof.Turns.ProductCommutation

/-! # Turning the corresponding occurrence in a canonicalized prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long prefix occurrence can be turned before the canonical suffix is
reattached. The actual turn in the canonical prefix and the product diagram
are constructed, rather than assumed as a splitting hypothesis. -/
theorem exists_turn_in_canonical_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B P Q a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (hP : P.toWord <+: A.toWord) (hsplit : A = P * Q)
    (ha : a ^ n ∈ relators n r) (L x y R T : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L (x ++ y) R)
    (hperiod : x ++ y <+: (List.replicate K a.toWord).flatten)
    (hword : P.toWord = L ++ x ++ T)
    (hlong : 31 * a.toWord.length ≤ x.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk (x ++ y) * FreeGroup.mk R)) :
    ∃ W : FreeGroup (Fin m), ∃ v S : List (Fin m × Bool), ∃ J : ℕ,
      IsMaximalRankOccurrence n r (rankCanonicalForm n (r - 1) P) L v S ∧
      v <+: (List.replicate J a.toWord).flatten ∧
      x.length < v.length + 15 * a.toWord.length ∧
      W = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk S) ∧
      IsRankTurn n r (rankCanonicalForm n (r - 1) P) W ∧
      A = rankCanonicalForm n (r - 1)
        (rankCanonicalForm n (r - 1) P * rankCanonicalForm n (r - 1) Q) ∧
      B = rankCanonicalForm n (r - 1) (W * rankCanonicalForm n (r - 1) Q) := by
  obtain ⟨v, S, J, hmaxV, hv, hloss⟩ := exists_maximal_occurrence_in_canonical_prefix
    m n hm hn hbound r hr hprev A P a hA hP ha L x y R T K hmax hperiod hword hlong
  let W := rankCanonicalForm n (r - 1)
    (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk S)
  have hproduct : A = rankCanonicalForm n (r - 1)
      (rankCanonicalForm n (r - 1) P * rankCanonicalForm n (r - 1) Q) := by
    rw [rankCanonicalForm_mul_left (hprev (r - 1) le_rfl),
      rankCanonicalForm_mul_right (hprev (r - 1) le_rfl), ← hsplit,
      (hprev (r - 1) le_rfl).fixed A hA]
  have hprefixGroup : rankCanonicalForm n (r - 1) P =
      FreeGroup.mk L * FreeGroup.mk v * FreeGroup.mk S := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r _ L v S).mp hmaxV).2.1
  have hAGroup : A = FreeGroup.mk L * FreeGroup.mk (x ++ y) * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r A L (x ++ y) R).mp hmax).2.1
  have hdiagram := canonicalForm_turn_mul_of_retained_left_context (hprev (r - 1) le_rfl)
    (rankCanonicalForm n (r - 1) P) W (rankCanonicalForm n (r - 1) Q) A
    (FreeGroup.mk L) (FreeGroup.mk v) (FreeGroup.mk S) (FreeGroup.mk (x ++ y))
    (FreeGroup.mk R) ((a ^ n)⁻¹) hprefixGroup hproduct hAGroup rfl
  refine ⟨W, v, S, J, hmaxV, hv, hloss, rfl, ?_, hproduct, ?_⟩
  · exact (isRankTurn_iff n r _ W).mpr
      ⟨rankCanonicalForm_mem (hprev (r - 1) le_rfl) P,
        L, v, S, a, J, hmaxV, ha, hv, rfl⟩
  · exact hB.trans hdiagram

end BurnsideX.Proof
