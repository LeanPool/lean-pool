/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CapLetterBound

/-! # The old-normalized product with one literal signed letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- In the old product triangle the retained suffix of a single letter has
length at most one. The free output cap and this suffix cost at most fifteen
periods together, without claiming their concatenation is power-free. -/
theorem not_hasLargeRankPower_normalized_mul_letter (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : 0 ≤ κ) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hsmall : ¬HasLargeRankPower n s κ A)
    (x : Fin m × Bool) (hx : FreeGroup.mk [x] ∈ canonicalWords n (s - 1)) :
    ¬HasLargeRankPower n s (κ + 15)
      (rankCanonicalForm n (s - 1) (A * FreeGroup.mk [x])) := by
  rcases hselected : triangles (s - 1) A (FreeGroup.mk [x]) with ⟨p, q, X, d₁, d₂, d₃⟩
  have hreal : TriangleRealizes n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃ := by
    simpa only [hselected] using ((hprev (s - 1) le_rfl).triangle A hA _ hx).1
  obtain ⟨htri, hleft, hright, _, hout⟩ :=
    (triangleRealizes_iff n (s - 1) A (FreeGroup.mk [x]) p q X d₁ d₂ d₃).mp hreal
  have hpA : p.toWord <+: A.toWord :=
    ⟨d₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hsmallp := not_hasLargeRankPower_of_infix hsmall hpA.isInfix
  have hxword : (FreeGroup.mk [x]).toWord = [x] := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq FreeGroup.IsReduced.singleton]
  have hqlen : q.toWord.length ≤ 1 := by
    have hlen := congrArg List.length hright
    simp only [hxword, List.length_singleton, List.length_append] at hlen
    omega
  exact not_hasLargeRankPower_of_cap_and_last_letter m n hm hn hbound s hs
    hprev κ hκ p d₃ q _ hout hsmallp htri.free.2.2 hqlen

end BurnsideX.Proof
