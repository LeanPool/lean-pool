/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Hitting non-coprime products of at most two primes -/

@[expose] public section
open Finset
namespace Chowla.Forbidden

variable {P : Finset ℕ}

private lemma coprime_of_avoid (hp : ∀ p ∈ P, Nat.Prime p)
    {B : Finset ℕ} {p q : ℕ} (ha : p ∈ insert 1 P) (hb : q ∈ insert 1 P)
    (hx : p ∈ B) (hy : q ∉ B.erase 1) : Nat.Coprime p q := by
  rcases mem_insert.mp ha with rfl | h
  · exact Nat.coprime_one_left _
  rcases mem_insert.mp hb with rfl | g
  · exact Nat.coprime_one_right _
  apply (Nat.coprime_primes (hp _ h) (hp _ g)).2
  rintro rfl
  exact hy (mem_erase.mpr ⟨(hp _ h).ne_one, hx⟩)

/-- If no two offending products are coprime, the prime factors of any
one offending product hit all of them. The dummy label 1 is never deleted. -/
theorem hit (hp : ∀ p ∈ P, Nat.Prime p) (bad : ℕ → Prop)
    (hex : ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P,
      bad (p * q) → bad (r * s) → Nat.Coprime (p * q) (r * s) → False) :
    ∃ B : Finset ℕ, B.card ≤ 2 ∧ 1 ∉ B ∧
      ∀ r ∈ insert 1 P, ∀ s ∈ insert 1 P, r ∉ B → s ∉ B → ¬bad (r * s) := by
  by_cases ha : ∃ p ∈ insert 1 P, ∃ q ∈ insert 1 P, bad (p * q)
  · obtain ⟨p, hp', q, hq, hb⟩ := ha
    let B : Finset ℕ := {p, q}
    refine ⟨B.erase 1, card_erase_le.trans ?_, notMem_erase _ _, ?_⟩
    · exact (card_insert_le p {q}).trans (by simp)
    intro r hr s hs hx hy ht
    apply hex p hp' q hq r hr s hs hb ht
    have aux (v : ℕ) (hv : v ∈ insert 1 P) (hu : v ∉ B.erase 1) :
        Nat.Coprime (p * q) v :=
      (coprime_of_avoid hp hp' hv (by simp [B]) hu).mul_left
        (coprime_of_avoid hp hq hv (by simp [B]) hu)
    exact (aux r hr hx).mul_right (aux s hs hy)
  refine ⟨∅, by simp, by simp, ?_⟩
  exact fun r hr s hs _ _ ht => ha ⟨r, hr, s, hs, ht⟩

/-- Combine finite lists of forbidden labels for any family of tests on
a pair. A test is allowed to have the label 1 in either place. -/
theorem combine {ι : Type*} (A : Finset ι) {k : ℕ} (f : ι → ℕ → ℕ → Prop)
    (h : ∀ i ∈ A, ∃ B : Finset ℕ, B.card ≤ k ∧ 1 ∉ B ∧
      ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q) :
    ∃ B : Finset ℕ, B.card ≤ k * A.card ∧ 1 ∉ B ∧
      ∀ i ∈ A, ∀ p ∈ insert 1 P, ∀ q ∈ insert 1 P, p ∉ B → q ∉ B → f i p q := by
  classical
  choose! b hb using h
  refine ⟨A.biUnion b, card_biUnion_le.trans ?_, ?_, ?_⟩
  · exact (sum_le_card_nsmul A _ k (fun i hi => (hb i hi).1)).trans (by
      change A.card * k ≤ k * A.card
      rw [Nat.mul_comm])
  · intro hu
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hu
    exact (hb i hi).2.1 hx
  intro i hi p hp q hq hx hy
  exact (hb i hi).2.2 p hp q hq (fun h' => hx (mem_biUnion.mpr ⟨i, hi, h'⟩))
    (fun h' => hy (mem_biUnion.mpr ⟨i, hi, h'⟩))

end Chowla.Forbidden
