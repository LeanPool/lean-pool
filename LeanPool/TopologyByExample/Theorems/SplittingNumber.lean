/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Towers
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Splitting families and the splitting number

The splitting number is the least size of a family that splits every infinite
subset of the naturals. Countable families fail by a decreasing-set recursion
and the canonical countable pseudointersection lemma. The small-family
interface returns an actual infinite set almost contained in or almost
disjoint from each member, as needed in countably compact extensions.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Cardinal

namespace TopologyByExample.CardinalCharacteristics

/-- A subset splits another set when both resulting pieces are infinite. -/
def Splits (S A : Set ℕ) : Prop := (A ∩ S).Infinite ∧ (A \ S).Infinite

/-- Every infinite set is split by some member of the family. -/
def IsSplitting (𝒮 : Set (Set ℕ)) : Prop :=
  ∀ A : Set ℕ, A.Infinite → ∃ S ∈ 𝒮, Splits S A

/-- A splitter must itself be infinite. -/
theorem Splits.infinite_left {S A : Set ℕ} (h : Splits S A) : S.Infinite :=
  h.1.mono inter_subset_right

/-- The family of all infinite subsets splits every infinite set. -/
theorem isSplitting_infinite : IsSplitting {S : Set ℕ | S.Infinite} := by
  intro A hA
  obtain ⟨S, hSA, hS, hAS⟩ := exists_infinite_subset_infinite_sdiff hA
  refine ⟨S, hS, ?_, hAS⟩
  exact hS.mono (fun _ h ↦ ⟨hSA h, h⟩)

/-- Discarding finite members preserves a splitting family. -/
theorem IsSplitting.infinite_members {𝒮 : Set (Set ℕ)} (h : IsSplitting 𝒮) :
    IsSplitting {S ∈ 𝒮 | S.Infinite} := by
  intro A hA
  obtain ⟨S, hS, hs⟩ := h A hA
  exact ⟨S, ⟨hS, hs.infinite_left⟩, hs⟩

namespace SplittingNumber

/-- Select an infinite side of a two-part division. -/
def side (A S : Set ℕ) : Set ℕ := by
  classical
  exact if (A ∩ S).Infinite then A ∩ S else A \ S

/-- The selected side is a subset of the original set. -/
theorem side_subset (A S : Set ℕ) : side A S ⊆ A := by
  classical
  unfold side
  split_ifs <;> exact fun _ h ↦ h.1

/-- Dividing an infinite set always leaves an infinite selected side. -/
theorem infinite_side {A : Set ℕ} (hA : A.Infinite) (S : Set ℕ) : (side A S).Infinite := by
  classical
  unfold side
  split_ifs with h
  · exact h
  · have hf : (A ∩ S).Finite := not_infinite.mp h
    apply (hA.sdiff hf).mono
    rintro x ⟨hxA, hx⟩
    exact ⟨hxA, fun hxS ↦ hx ⟨hxA, hxS⟩⟩

/-- Successively decide the sides of an enumerated family. -/
def decisions (S : ℕ → Set ℕ) : ℕ → Set ℕ
  | 0 => univ
  | n + 1 => side (decisions S n) (S n)

/-- Every decision set is infinite. -/
theorem infinite_decisions (S : ℕ → Set ℕ) (n : ℕ) : (decisions S n).Infinite := by
  induction n with
  | zero => exact infinite_univ
  | succ n ih => exact infinite_side ih (S n)

/-- Decision sets decrease with their index. -/
theorem antitone_decisions (S : ℕ → Set ℕ) : Antitone (decisions S) :=
  antitone_nat_of_succ_le (fun _ ↦ side_subset _ _)

/-- A countable sequence of subsets misses an infinite set it can split. -/
theorem exists_unsplit_sequence (S : ℕ → Set ℕ) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ n, ¬Splits (S n) A := by
  classical
  obtain ⟨A, hA, ha⟩ := exists_infinite_forall_almostSubset
    (infinite_decisions S) (fun _ _ h ↦ almostSubset_of_subset (antitone_decisions S h))
  refine ⟨A, hA, ?_⟩
  intro n hs
  have hsub := ha (n + 1)
  change (A \ side (decisions S n) (S n)).Finite at hsub
  unfold side at hsub
  split_ifs at hsub with h
  · exact hs.2 (hsub.subset (fun x hx ↦ ⟨hx.1, fun h' ↦ hx.2 h'.2⟩))
  · exact hs.1 (hsub.subset (fun x hx ↦ ⟨hx.1, fun h' ↦ h'.2 hx.2⟩))

end SplittingNumber

/-- No countable family is splitting. -/
theorem not_isSplitting_of_countable {𝒮 : Set (Set ℕ)} (h𝒮 : 𝒮.Countable) :
    ¬IsSplitting 𝒮 := by
  classical
  intro hs
  obtain ⟨S, hS, _⟩ := hs univ infinite_univ
  let : Nonempty 𝒮 := ⟨⟨S, hS⟩⟩
  let : Countable 𝒮 := h𝒮.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat 𝒮
  obtain ⟨A, hA, ha⟩ := SplittingNumber.exists_unsplit_sequence (fun n ↦ (e n).val)
  obtain ⟨T, hT, ht⟩ := hs A hA
  obtain ⟨n, hn⟩ := he ⟨T, hT⟩
  exact ha n (by simpa only [hn] using ht)

/-- The least cardinality of a splitting family. -/
def splittingNumber : Cardinal := sInf {κ | ∃ 𝒮 : Set (Set ℕ), IsSplitting 𝒮 ∧ #𝒮 = κ}

/-- A splitting family attains the defining minimum. -/
theorem exists_splitting_cardinal_eq :
    ∃ 𝒮 : Set (Set ℕ), IsSplitting 𝒮 ∧ #𝒮 = splittingNumber := by
  change splittingNumber ∈ {κ | ∃ 𝒮 : Set (Set ℕ), IsSplitting 𝒮 ∧ #𝒮 = κ}
  exact csInf_mem ⟨_, {S | S.Infinite}, isSplitting_infinite, rfl⟩

/-- Every splitting family has size at least the splitting number. -/
theorem IsSplitting.splittingNumber_le {𝒮 : Set (Set ℕ)} (h𝒮 : IsSplitting 𝒮) :
    splittingNumber ≤ #𝒮 := csInf_le' ⟨𝒮, h𝒮, rfl⟩

/-- The splitting number is uncountable. -/
theorem aleph0_lt_splittingNumber : ℵ₀ < splittingNumber := by
  obtain ⟨𝒮, h𝒮, hc⟩ := exists_splitting_cardinal_eq
  rw [← hc]
  by_contra! h
  exact not_isSplitting_of_countable (le_aleph0_iff_set_countable.mp h) h𝒮

/-- The splitting number is at least aleph one. -/
theorem aleph_one_le_splittingNumber : aleph 1 ≤ splittingNumber := by
  rw [← succ_aleph0]
  exact Order.succ_le_of_lt aleph0_lt_splittingNumber

/-- The splitting number does not exceed the continuum. -/
theorem splittingNumber_le_continuum : splittingNumber ≤ continuum := by
  apply isSplitting_infinite.splittingNumber_le.trans
  exact (mk_set_le _).trans (by simp)

/-- A small family has an infinite set almost lying on one side of each member. -/
theorem exists_unsplit_of_cardinal_lt {𝒮 : Set (Set ℕ)} (h𝒮 : #𝒮 < splittingNumber) :
    ∃ A : Set ℕ, A.Infinite ∧ ∀ S ∈ 𝒮, A ⊆* S ∨ A ⊆* Sᶜ := by
  have hn : ¬IsSplitting 𝒮 := fun h ↦ h𝒮.not_ge h.splittingNumber_le
  simp only [IsSplitting, not_forall, not_exists, not_and] at hn
  obtain ⟨A, hA, hs⟩ := hn
  refine ⟨A, hA, ?_⟩
  intro S hS
  have h := hs S hS
  by_cases hfin : (A \ S).Finite
  · exact Or.inl hfin
  · right
    have hf : (A ∩ S).Finite := by
      by_contra hn
      exact h ⟨hn, hfin⟩
    exact hf.subset (fun x hx ↦ ⟨hx.1, not_not.mp hx.2⟩)

/-- CH identifies the splitting number with the continuum. -/
theorem splittingNumber_eq_of_ch (hCH : continuum.{0} = aleph 1) :
    splittingNumber = continuum := by
  apply splittingNumber_le_continuum.antisymm
  rw [hCH]
  exact aleph_one_le_splittingNumber

end TopologyByExample.CardinalCharacteristics
