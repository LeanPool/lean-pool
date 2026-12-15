/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiamondLadders

/-!
# Club guessing by cofinal intersections

The combinatorial principle used by Good supplies a ladder at every nonzero
countable limit ordinal. Every uncountable set meets these ladders cofinally on
a club of stages. The principle is an explicit hypothesis, not a topological
existence assumption. Good, *Dowker spaces, anti-Dowker spaces, products and
manifolds*, section 1, derives it from diamond-star, hence from constructibility.
No implication from ordinary diamond is asserted here.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.OrdinalCombinatorics

/-- A ladder meets a set cofinally below its limit stage. -/
def Ladder.HitsCofinally {a : OmegaOne} (L : Ladder a) (A : Set OmegaOne) : Prop :=
  ∀ b < a, ∃ n, b < L.point n ∧ L.point n ∈ A

/-- Cofinal intersection with a ladder is preserved by enlarging the set. -/
theorem Ladder.HitsCofinally.mono {a : OmegaOne} {L : Ladder a} {A B : Set OmegaOne}
    (h : L.HitsCofinally A) (hAB : A ⊆ B) : L.HitsCofinally B := by
  intro b hb
  obtain ⟨n, hn, hnA⟩ := h b hb
  exact ⟨n, hn, hAB hnA⟩

/-- A ladder's cofinal intersections meet every tail of the ladder. -/
theorem Ladder.HitsCofinally.exists_ge {a : OmegaOne} {L : Ladder a} {A : Set OmegaOne}
    (h : L.HitsCofinally A) (k : ℕ) : ∃ n ≥ k, L.point n ∈ A := by
  obtain ⟨n, hn, hnA⟩ := h (L.point k) (L.below k)
  exact ⟨n, (L.strictMono.lt_iff_lt.1 hn).le, hnA⟩

/-- Good's club-guessing-star sequence, with no topological data. -/
structure ClubGuessingStarSequence where
  /-- An increasing cofinal ladder at every nonzero countable limit stage. -/
  ladder : ∀ a : LimitStage, Ladder a.val
  /-- Every uncountable set has cofinal ladder intersections on a club. -/
  guesses : ∀ A : Set OmegaOne, ¬A.Countable →
    ∃ C : Set OmegaOne, IsClub C ∧ ∀ a ∈ C,
      ∃ h : IsSuccLimit a, (ladder ⟨a, h⟩).HitsCofinally A

/-- The club-guessing-star principle on the first uncountable ordinal. -/
def ClubGuessingStar : Prop := Nonempty ClubGuessingStarSequence

/-- The first uncountable ordinal has uncountable cofinality. -/
theorem omegaOne_cof_ne_aleph0 : Order.cof OmegaOne ≠ ℵ₀ := by
  simpa only [RudinDowker.cof_index, Nat.cast_zero, zero_add] using
    Cardinal.aleph0_lt_aleph_one.ne'

/-- Every stationary subset of the first uncountable ordinal is uncountable. -/
theorem uncountable_of_isStationary {S : Set OmegaOne} (hS : IsStationary S) :
    ¬S.Countable := by
  intro hc
  obtain ⟨b, hb⟩ := exists_bound_of_countable hc
  obtain ⟨a, ha, hba⟩ := hS (isClub_Ioi b)
  exact (not_lt_of_ge (show b ≤ a from hba.le)) (show a < b from hb ha)

/-- Intersecting a stationary set with a club leaves a stationary set. -/
theorem isStationary_inter_club {S C : Set OmegaOne} (hS : IsStationary S)
    (hC : IsClub C) : IsStationary (S ∩ C) := by
  intro D hD
  obtain ⟨a, haS, haC, haD⟩ := hS (hC.inter omegaOne_cof_ne_aleph0 hD)
  exact ⟨a, ⟨haS, haC⟩, haD⟩

/-- Two uncountable sets are simultaneously guessed on a club. -/
theorem ClubGuessingStarSequence.guesses_pair (G : ClubGuessingStarSequence)
    {A B : Set OmegaOne} (hA : ¬A.Countable) (hB : ¬B.Countable) :
    ∃ C : Set OmegaOne, IsClub C ∧ ∀ a ∈ C, ∃ h : IsSuccLimit a,
      (G.ladder ⟨a, h⟩).HitsCofinally A ∧ (G.ladder ⟨a, h⟩).HitsCofinally B := by
  obtain ⟨C, hC, hCA⟩ := G.guesses A hA
  obtain ⟨D, hD, hDB⟩ := G.guesses B hB
  refine ⟨C ∩ D, hC.inter omegaOne_cof_ne_aleph0 hD, ?_⟩
  intro a ha
  obtain ⟨halim, hA⟩ := hCA a ha.1
  obtain ⟨_, hB⟩ := hDB a ha.2
  exact ⟨halim, hA, hB⟩

/-- Any prescribed stationary level contains simultaneous guessing stages. -/
theorem ClubGuessingStarSequence.stationary_guesses_pair (G : ClubGuessingStarSequence)
    {A B S : Set OmegaOne} (hA : ¬A.Countable) (hB : ¬B.Countable)
    (hS : IsStationary S) :
    IsStationary {a | a ∈ S ∧ ∃ h : IsSuccLimit a,
      (G.ladder ⟨a, h⟩).HitsCofinally A ∧ (G.ladder ⟨a, h⟩).HitsCofinally B} := by
  obtain ⟨C, hC, hAB⟩ := G.guesses_pair hA hB
  exact (isStationary_inter_club hS hC).mono fun a ha ↦ ⟨ha.1, hAB a ha.2⟩

end TopologyByExample.OrdinalCombinatorics
