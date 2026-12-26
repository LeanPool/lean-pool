/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.HankelInverse
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Minimal dimensions over nontrivial commutative rings

Both series agree with the state minimum on legal shifts. One leaves the value on
an illegal shift free and the other fixes it to zero. A single rank argument uses
rectangular samples with integral right inverses.
-/

@[expose] public section

namespace FibShift.Over

/-- State vector obtained by reading the digits from most to least significant. -/
def applyDigits {R : Type*} [Semiring R] {m : ℕ} (M : Bool → Fin m → Fin m → R)
    (v : Fin m → R) (w : Word) : Fin m → R :=
  w.foldr (fun b u i => ∑ j, M b i j * u j) v

/-- Linear output of the digit representation. -/
def score {R : Type*} [Semiring R] {m : ℕ} (M : Bool → Fin m → Fin m → R)
    (v t : Fin m → R) (w : Word) : R :=
  ∑ i, t i * applyDigits M v w i

/-- The least number of states is taken in ℕ and only then cast to R.
The empty shift and all padded legal shifts are included. -/
def Represents {R : Type*} [Semiring R] {m : ℕ} (M : Bool → Fin m → Fin m → R)
    (v t : Fin m → R) : Prop :=
  ∀ w, OK w → ∃ n : ℕ, IsLeast {k : ℕ | ∃ A : Machine k, Generates A (value w)} n ∧
    score M v t w = (n : R)

/-- Invalid shift strings are unconstrained. -/
def LegalDimensions (R : Type*) [Semiring R] : Set ℕ :=
  {m | ∃ (M : Bool → Fin m → Fin m → R) (v t : Fin m → R), Represents M v t}

/-- Every invalid shift string must score zero. -/
def ZeroDimensions (R : Type*) [Semiring R] : Set ℕ :=
  {m | ∃ (M : Bool → Fin m → Fin m → R) (v t : Fin m → R),
    Represents M v t ∧ ∀ w, ¬ OK w → score M v t w = 0}

section Upper

/-- Casting each coefficient commutes with reading a word. -/
lemma cast_digits (R : Type*) [Semiring R] {m : ℕ}
    (M : Bool → Fin m → Fin m → ℕ) (v : Fin m → ℕ) (w : Word) (i : Fin m) :
    applyDigits (fun b i j => (M b i j : R)) (fun j => (v j : R)) w i =
      (applyDigits (R := ℕ) M v w i : R) := by
  induction w generalizing i with
  | nil => rfl
  | cons b w ih =>
    simp only [applyDigits, List.foldr_cons] at ih ⊢
    simp only [Nat.cast_sum, Nat.cast_mul, ih]

lemma cast_score (R : Type*) [Semiring R] {m : ℕ}
    (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ) (w : Word) :
    score (fun b i j => (M b i j : R)) (fun j => (v j : R)) (fun j => (t j : R)) w =
      (score (R := ℕ) M v t w : R) := by
  simp only [score, Nat.cast_sum, Nat.cast_mul, cast_digits]

lemma cast_represents (R : Type*) [Semiring R] {m : ℕ}
    (M : Bool → Fin m → Fin m → ℕ) (v t : Fin m → ℕ)
    (h : ∀ w, OK w → IsLeast {k : ℕ | ∃ A : Machine k, Generates A (value w)}
      (score M v t w)) :
    Represents (fun b i j => (M b i j : R)) (fun i => (v i : R)) (fun i => (t i : R)) := by
  intro w hw
  exact ⟨_, h w hw, cast_score R M v t w⟩

theorem nine_possible (R : Type*) [Semiring R] : 9 ∈ ZeroDimensions R := by
  obtain ⟨M, v, t, h⟩ := ZeroExtension.nine_possible
  refine ⟨_, _, _, cast_represents R M v t (fun w => (h w).1), ?_⟩
  intro w hw
  rw [cast_score]
  exact (congrArg (fun n : ℕ => (n : R)) ((h w).2 hw)).trans Nat.cast_zero

theorem six_possible (R : Type*) [Semiring R] : 6 ∈ LegalDimensions R := by
  obtain ⟨M, v, t, h⟩ := LegalSeries.six_possible
  exact ⟨_, _, _, cast_represents R M v t h⟩

end Upper

section Hankel

variable {R : Type*} [CommRing R] {m d : ℕ}
  (M : Bool → Fin m → Fin m → R) (v : Fin m → R) (lead : Fin d → Word)

/-- A linear combination of prefix vectors, all read with the same continuation. -/
def combined (w : Word) (a : Fin d → R) (k : Fin m) : R :=
  ∑ i, a i * applyDigits M v (w ++ lead i) k

lemma transform (w : Word) (b : Bool) (a : Fin d → R) (k : Fin m) :
    combined M v lead (b :: w) a k = ∑ j, M b k j * combined M v lead w a j := by
  simp only [combined, List.cons_append, applyDigits, List.foldr_cons, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma propagate (a b : Fin d → R)
    (h : combined M v lead [] a = combined M v lead [] b) (w : Word) :
    combined M v lead w a = combined M v lead w b := by
  induction w with
  | nil => exact h
  | cons c u ih =>
    funext k
    rw [transform, transform, ih]

/-- The linear map sending coefficients to a combination of prefix vectors. -/
def prefixMap : (Fin d → R) →ₗ[R] (Fin m → R) where
  toFun := combined M v lead []
  map_add' := by
    intro a b
    funext i
    simp [combined, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro r a
    funext i
    simp [combined, mul_assoc, Finset.mul_sum]

variable (trail : Fin d → Word) (A : Fin d → Fin d → ℕ) (B : Fin d → Fin d → ℤ)

/-- Reconstructing the coefficients works after reduction to any characteristic. -/
lemma unmix (hi : ∀ i j, ∑ k, (A i k : ℤ) * B k j = if i = j then 1 else 0)
    (a : Fin d → R) (k : Fin d) :
    ∑ j, (∑ i, a i * (A i j : R)) * (B j k : R) = a k := by
  have hiR (i j : Fin d) :
      ∑ l, (A i l : R) * (B l j : R) = if i = j then 1 else 0 := by
    have e := congrArg (fun z : ℤ => (z : R)) (hi i j)
    by_cases h : i = j <;> simpa [h] using e
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hiR]
  simp

/-- Only the sampled scores are needed. Thus every sampled concatenation for
a partial specification must belong to its prescribed domain. -/
theorem le_of_block [Nontrivial R] (t : Fin m → R)
    (hs : ∀ i j, score M v t (trail j ++ lead i) = (A i j : R))
    (hi : ∀ i j, ∑ k, (A i k : ℤ) * B k j = if i = j then 1 else 0) : d ≤ m := by
  have decode (a : Fin d → R) (j : Fin d) :
      ∑ k, t k * combined M v lead (trail j) a k = ∑ i, a i * (A i j : R) := by
    simp only [← hs, score, combined, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  apply le_of_fin_injective R (prefixMap M v lead)
  intro a b he
  funext k
  have e (j : Fin d) : ∑ i, a i * (A i j : R) = ∑ i, b i * (A i j : R) := by
    rw [← decode, ← decode, propagate M v lead a b he]
  rw [← unmix A B hi a k, ← unmix A B hi b k]
  simp_rw [e]

lemma score_eq (t : Fin m → R) (h : Represents M v t) (w : Word) (hw : OK w)
    {n : ℕ} (hn : IsLeast {k : ℕ | ∃ A : Machine k, Generates A (value w)} n) :
    score M v t w = (n : R) := by
  obtain ⟨s, hs, e⟩ := h w hw
  exact e.trans (congrArg (fun k : ℕ => (k : R)) (hs.unique hn))

end Hankel

open ZeroExtension in
theorem minimal_zero (R : Type*) [CommRing R] [Nontrivial R] :
    IsLeast (ZeroDimensions R) 9 := by
  refine ⟨nine_possible R, ?_⟩
  rintro m ⟨M, v, t, h, hz⟩
  refine le_of_block M v leading trailing table recoveryInt t ?_ right_inverse_int
  intro i j
  rw [← values]
  by_cases ok : OK (trailing j ++ leading i)
  · exact score_eq M v t h _ ok (correct _ ok)
  · rw [hz _ ok, answer, illegal _ ok]
    exact Nat.cast_zero.symm

open LegalSeries in
theorem minimal_legal (R : Type*) [CommRing R] [Nontrivial R] :
    IsLeast (LegalDimensions R) 6 := by
  refine ⟨six_possible R, ?_⟩
  rintro m ⟨M, v, t, h⟩
  refine le_of_block M v leading trailing table recoveryInt t ?_ right_inverse_int
  intro i j
  rw [← values]
  exact score_eq M v t h _ (rectangle i j) (correct _ (rectangle i j))

end FibShift.Over
