/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundedInverse
public import LeanPool.BurnsideX.Proof.Turns.Quotients

/-! # The auxiliary equivalence relation from bounded measured turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The auxiliary relation: a possibly empty directed chain of
rank-r turns of measure at least 15, with both endpoints and every intermediate
word in the n/2+77 semicanonical band. -/
def IsSemicanonicalTurnEquivalent {m : ℕ} (n r : ℕ)
    (A B : FreeGroup (Fin m)) : Prop :=
  let P := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
    ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) X
  P A ∧ P B ∧
    Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y) A B

/-- The defining bounded-chain meaning. Symmetry, finite
classes, and identification with quotient equality are not part of this fact. -/
theorem isSemicanonicalTurnEquivalent_iff {m : ℕ} (n r : ℕ) (A B : FreeGroup (Fin m)) :
    let P := fun X : FreeGroup (Fin m) => X ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) X;
    IsSemicanonicalTurnEquivalent n r A B ↔ P A ∧ P B ∧
      Relation.ReflTransGen (fun X Y => P X ∧ P Y ∧ IsRankTurnAtLeast n r 15 X Y) A B := by
  rfl

/-- Reflexivity on the intended domain is a consequence of the empty chain. -/
theorem IsSemicanonicalTurnEquivalent.refl {m : ℕ} (n r : ℕ) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (hsmall : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) A) :
    IsSemicanonicalTurnEquivalent n r A A :=
  (isSemicanonicalTurnEquivalent_iff n r A A).mpr ⟨⟨hA, hsmall⟩, ⟨hA, hsmall⟩, .refl⟩

/-- A single designated turn is a bounded chain when both of its endpoints
belong to the defining domain. No bound on another intermediate word is used. -/
theorem IsSemicanonicalTurnEquivalent.of_measured_turn {m : ℕ} (n r : ℕ)
    (A B : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1))
    (hsmallA : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) A)
    (hB : B ∈ canonicalWords n (r - 1))
    (hsmallB : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 77) B)
    (hturn : IsRankTurnAtLeast n r 15 A B) :
    IsSemicanonicalTurnEquivalent n r A B := by
  exact (isSemicanonicalTurnEquivalent_iff n r A B).mpr
    ⟨⟨hA, hsmallA⟩, ⟨hB, hsmallB⟩,
      Relation.ReflTransGen.single ⟨⟨hA, hsmallA⟩, ⟨hB, hsmallB⟩, hturn⟩⟩

/-- Concatenating bounded measured chains proves transitivity. -/
theorem IsSemicanonicalTurnEquivalent.trans {m n r : ℕ} {A B C : FreeGroup (Fin m)}
    (hAB : IsSemicanonicalTurnEquivalent n r A B) (hBC : IsSemicanonicalTurnEquivalent n r B C) :
    IsSemicanonicalTurnEquivalent n r A C := by
  obtain ⟨hA, _, hpathAB⟩ := (isSemicanonicalTurnEquivalent_iff n r A B).mp hAB
  obtain ⟨_, hC, hpathBC⟩ := (isSemicanonicalTurnEquivalent_iff n r B C).mp hBC
  exact (isSemicanonicalTurnEquivalent_iff n r A C).mpr ⟨hA, hC, hpathAB.trans hpathBC⟩

/-- Symmetry is proved from actual measured inverse turns, rather than
assumed in the defining characterization or hidden in a Setoid instance. -/
theorem IsSemicanonicalTurnEquivalent.symm (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A B : FreeGroup (Fin m)} (hAB : IsSemicanonicalTurnEquivalent n r A B) :
    IsSemicanonicalTurnEquivalent n r B A := by
  obtain ⟨hA, hB, hpath⟩ := (isSemicanonicalTurnEquivalent_iff n r A B).mp hAB
  apply (isSemicanonicalTurnEquivalent_iff n r B A).mpr
  refine ⟨hB, hA, ?_⟩
  clear hAB hA hB
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih =>
    have hback := IsRankTurnAtLeast.inverse_of_auxiliary_bound m n hm hn hbound r hr hprev
      _ _ hstep.2.2 hstep.1.2
    exact (Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, hback⟩).trans ih

/-- The independently proved equivalence laws apply to every smaller
semicanonical domain, including the n/2+46 group carrier. No new
Setoid implementation or instance is assembled in phase one. -/
theorem equivalence_semicanonical_turns_on_subtype (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hκ : κ ≤ (n : ℚ) / 2 + 77) :
    Equivalence (fun A B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r κ X} => IsSemicanonicalTurnEquivalent n r A.val B.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    exact IsSemicanonicalTurnEquivalent.refl n r A.val A.property.1
      (fun hlarge => A.property.2 (hlarge.mono_threshold hκ))
  · intro A B h
    exact h.symm m n hm hn hbound r hr hprev
  · intro A B C hAB hBC
    exact hAB.trans hBC

/-- Forgetting the bounds gives a chain of actual rank turns. -/
theorem IsSemicanonicalTurnEquivalent.rankTurn_chain {m n r : ℕ} {A B : FreeGroup (Fin m)}
    (h : IsSemicanonicalTurnEquivalent n r A B) : Relation.ReflTransGen (IsRankTurn n r) A B := by
  have hpath := ((isSemicanonicalTurnEquivalent_iff n r A B).mp h).2.2
  clear h
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail hstep.2.2.isRankTurn

/-- Bounded equivalence preserves the rank-r quotient class. The converse
still requires the paper's substantive auxiliary-group construction. -/
theorem IsSemicanonicalTurnEquivalent.preserves_coset {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    {A B : FreeGroup (Fin m)} (h : IsSemicanonicalTurnEquivalent n r A B) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B :=
  (rankTurn_chain_preserves_coset hprev h.rankTurn_chain).symm

end BurnsideX.Proof
