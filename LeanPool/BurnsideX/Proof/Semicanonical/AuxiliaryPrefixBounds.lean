/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinedLetterRepresentative

/-! # Every old-normalized prefix of a lambda input stays in the auxiliary band -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The raw normalized prefix stays in the old 61 band. Its retained
prefix and free correcting cap also give a directed refinement into the
auxiliary carrier. -/
theorem exists_rank_normalized_prefix_auxiliary_refinement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (s - 1))
    (hsmall : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) A)
    (hpre : a.toWord <+: A.toWord) :
    ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61) (rankCanonicalForm n (s - 1) a) ∧
      ∃ B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
        IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) a) B.val ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
          (rankCanonicalForm n (s - 1) a) B.val := by
  obtain ⟨p, d₁, d₃, htri, ha, hword⟩ :=
    (hprev (s - 1) le_rfl).prefix_triangle A hA a hpre
  have hpA : p.toWord <+: A.toWord :=
    (show p.toWord <+: a.toWord from ⟨d₁.toWord, ha.symm⟩).trans hpre
  have hpSmall := not_hasLargeRankPower_of_infix hsmall hpA.isInfix
  have hbound' := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound s hs
    hprev ((n : ℚ) / 2 + 46) p d₃ (rankCanonicalForm n (s - 1) a)
      hword hpSmall htri.free.2.2
  have hsum : (n : ℚ) / 2 + 46 + 15 = (n : ℚ) / 2 + 61 := by
    rw [add_assoc]
    exact congrArg ((n : ℚ) / 2 + ·) (Nat.cast_add (R := ℚ) 46 15).symm
  rw [hsum] at hbound'
  obtain ⟨B, hB, hsmallB, heq, hpath⟩ :=
    exists_refined_representative_of_correction_cap m n hm hn hbound s hs hprev
      (rankCanonicalForm n (s - 1) a) p d₃ 1
      (rankCanonicalForm_mem (hprev (s - 1) le_rfl) _)
      (by simpa only [FreeGroup.toWord_one, List.append_nil] using hword)
      hpSmall htri.free.2.2
      (by rw [FreeGroup.toWord_one, List.length_nil]; exact Nat.zero_le 1)
  exact ⟨hbound', ⟨B, hB, hsmallB⟩, heq, hpath⟩

end BurnsideX.Proof
