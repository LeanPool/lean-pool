/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Induction
public import LeanPool.OrdinaryChowla.Law.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite lists and prime exceptions in the descent

One branch suffices for the quotient. Each possible subgroup from
local factorization contributes a branch, with a list of global
factor pairs and (possibly varying) finitely many lattice choices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.LocalLift.Problem
open Minimax (Exceptions fraction)
open Law (primes)

universe u

/-- Predicate selecting the local lifts to treat in one branch. -/
abbrev Case (D : Problem.{u}) :=
  ∀ p : ℕ, Fin p → (ℕ → D.X → ℂ) → (ℕ → D.X) → Prop

/-- Transfer the selected lifts to a bounded family of problems outside a small exceptional
set of primes. -/
def Branch (D : Problem.{u}) (P N : ℕ) (gap : ℝ) (T c M : ℕ)
    (A : Problem.{u} → Prop) (R : D.Case) : Prop :=
  ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset Problem.{u}, S.card ≤ M ∧ (∀ D' ∈ S, A D') ∧
      ∀ p ∈ primes P, p ∉ E → ∀ (b : Fin p) F, D.allowed F →
        ∀ h ∈ D.localLifts p b, R p b F h →
          ∃ D' ∈ S, D.Transfer D' N b F h gap

variable {D : Problem.{u}} {P N T c M : ℕ} {gap : ℝ} {A : Problem.{u} → Prop} {R : D.Case}

lemma Branch.singleton (D' : Problem.{u}) (ha : A D')
    (h : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u → D.Transfer D' N b F u gap) :
    D.Branch P N gap T 0 1 A R := by
  classical
  refine ⟨∅, empty_subset _, by simp, {D'}, le_of_eq (card_singleton _), ?_, ?_⟩
  · simpa using ha
  · exact fun p hp _ b F hF u hu hR =>
      ⟨D', mem_singleton_self _, h p hp b F hF u hu hR⟩

lemma Branch.pair {c' M' : ℕ} {R' : D.Case}
    (h : D.Branch P N gap T c M A R) (h' : D.Branch P N gap T c' M' A R') :
    D.Branch P N gap T (c + c') (M + M') A (fun p b F u => R p b F u ∨ R' p b F u) := by
  classical
  obtain ⟨E, hE, he, S, hS, hA, h⟩ := h
  obtain ⟨E', hE', he', S', hS', hA', h'⟩ := h'
  refine ⟨E ∪ E', union_subset hE hE', ?_, S ∪ S',
    (card_union_le ..).trans (Nat.add_le_add hS hS'), ?_, ?_⟩
  · rw [add_mul]
    exact (Nat.mul_le_mul_left _ (card_union_le ..)).trans
      ((mul_add ..).trans_le (Nat.add_le_add he he'))
  · intro D' hd
    exact (mem_union.mp hd).elim (hA D') (hA' D')
  · intro p hp ne b F hF u hu hr
    rcases hr with hr|hr
    · obtain ⟨D', hD', ht⟩ := h p hp (fun he => ne (mem_union_left _ he)) b F hF u hu hr
      exact ⟨D', mem_union_left _ hD', ht⟩
    · obtain ⟨D', hD', ht⟩ := h' p hp (fun he => ne (mem_union_right _ he)) b F hF u hu hr
      exact ⟨D', mem_union_right _ hD', ht⟩

lemma Branch.collect {ι : Type*} [Fintype ι] (R : ι → D.Case)
    (h : ∀ i, D.Branch P N gap T c M A (R i)) :
    D.Branch P N gap T (Fintype.card ι * c) (Fintype.card ι * M) A
      (fun p b F u => ∃ i, R i p b F u) := by
  classical
  unfold Branch at h
  choose E hE he S hS hA h using h
  refine ⟨univ.biUnion E, ?_, ?_, univ.biUnion S, ?_, ?_, ?_⟩
  · exact biUnion_subset.mpr fun i _ => hE i
  · calc
      _ ≤ T * ∑ i, (E i).card := Nat.mul_le_mul_left T card_biUnion_le
      _ = ∑ i, T * (E i).card := mul_sum ..
      _ ≤ ∑ _ : ι, c * (primes P).card := sum_le_sum fun i _ => he i
      _ = _ := by simp [mul_assoc]
  · refine card_biUnion_le.trans ?_
    simpa using sum_le_sum (s := univ) fun i _ => hS i
  · intro D' hd
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hd
    exact hA i _ hi
  · rintro p hp ne b F hF u hu ⟨i, hr⟩
    obtain ⟨D', hD', ht⟩ := h i p hp
      (fun hi => ne (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)) b F hF u hu hr
    exact ⟨D', mem_biUnion.mpr ⟨i, mem_univ _, hD'⟩, ht⟩

/-- Lift a bad prime to all its residues. No assumption on nonemptiness
of the prime band is needed. -/
def bad (S E : Finset ℕ) : Exceptions S :=
  fun p => if p.val ∈ E then univ else ∅

lemma fraction_bad (S E : Finset ℕ) :
    fraction S.card (bad S E) ≤ (E.card : ℝ) / S.card := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  let s : Finset S := univ.filter (fun p => p.val ∈ E)
  have hcard : s.card ≤ E.card := by
    refine card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn)
    exact fun p hp => (mem_filter.mp hp).2
  calc
    _ ≤ ∑ p : S, if p.val ∈ E then (1 : ℝ) else 0 := by
      refine sum_le_sum fun p _ => ?_
      by_cases hp : p.val ∈ E
      · simp only [bad, ite_eq_left hp, card_univ, Fintype.card_fin]
        exact div_self_le_one _
      · simp [bad, hp]
    _ = s.card := by rw [← sum_filter]; simp [s]
    _ ≤ _ := Nat.cast_le.mpr hcard

lemma Branch.step {t : ℕ} (h : D.Branch P N gap T c M A R)
    (ht : 0 < t) (hT : 0 < T) (hbudget : 2 * t * c ≤ T)
    (hall : ∀ p ∈ primes P, ∀ (b : Fin p) F, D.allowed F →
      ∀ u ∈ D.localLifts p b, R p b F u) :
    D.Step (primes P) N gap (1 / (2 * (t : ℝ))) M A := by
  obtain ⟨E, hE, he, S, hS, hA, h⟩ := h
  refine ⟨bad (primes P) E, ?_, S, hS, hA, ?_⟩
  · refine (fraction_bad ..).trans ?_
    have hn : 2 * t * E.card ≤ (primes P).card := by
      apply Nat.le_of_mul_le_mul_left _ hT
      calc
        _ = 2 * t * (T * E.card) := by ring
        _ ≤ 2 * t * (c * (primes P).card) := Nat.mul_le_mul_left _ he
        _ ≤ _ := by rw [← mul_assoc (2 * t)]; exact Nat.mul_le_mul_right _ hbudget
    rcases (primes P).card.eq_zero_or_pos with hz|hz
    · simp [hz]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hz) (by positivity), one_mul, mul_comm]
    exact_mod_cast hn
  · intro p b hb F hF u hu
    have hp : p.val ∉ E := fun he => hb (by simp [bad, he])
    exact h _ p.property hp b F hF u hu (hall _ p.property b F hF u hu)

end Chowla.LocalLift.Problem
