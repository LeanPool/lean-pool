/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Cosets

/-!
# Star sums across a split of the labels

The square of a sum of transpositions around a label consists of diagonal terms
and oriented three-cycles. Counting these cycles gives the identities for the second content moment.
-/

public section

namespace Lieb.Tableau

open Equiv Finset MonoidAlgebra

variable {n : ℕ}

/-- The transposition of two labels, as an element of the group algebra. -/
@[expose] noncomputable def edge (i j : Fin n) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  single (swap i j) 1

theorem edge_comm (i j : Fin n) : edge i j = edge j i := by rw [edge, swap_comm]; rfl

@[simp] theorem edge_sq (i j : Fin n) : edge i j * edge i j = 1 := by
  rw [edge, single_mul_single, swap_mul_self, mul_one]
  rfl

theorem edge_move {a b c : Fin n} (ha : a ≠ b) (hc : a ≠ c) :
    edge a b * edge b c = edge b c * edge a c := by
  rw [edge, edge, edge, single_mul_single, single_mul_single, swap_mul_eq_mul_swap, swap_inv,
    swap_apply_of_ne_of_ne ha hc, swap_apply_left]

theorem edge_move' {a b c : Fin n} (ha : a ≠ b) (hc : a ≠ c) :
    edge b c * edge a b = edge a c * edge b c := by
  rw [edge_comm b c, edge_move hc ha]

theorem starSum_eq (B : Finset (Fin n)) (i : Fin n) :
    starSum B i = ∑ j ∈ B, edge j i := rfl

theorem starSum_union (A B : Finset (Fin n)) (h : Disjoint A B) (i : Fin n) :
    starSum (A ∪ B) i = starSum A i + starSum B i := by
  rw [starSum, sum_union h]
  rfl

/-- The sum of all internal stars, each undirected edge counted twice. -/
@[expose] noncomputable def starTotal (A : Finset (Fin n)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ i ∈ A, starSum (A.erase i) i

/-- Sum of squares of all stars from `A` into `B`. -/
@[expose] noncomputable def crossSq (A B : Finset (Fin n)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ i ∈ A, starSum B i ^ 2

/-- Sum of squares of all internal stars. -/
@[expose] noncomputable def starSq (A : Finset (Fin n)) : MonoidAlgebra ℂ (Perm (Fin n)) :=
  ∑ i ∈ A, starSum (A.erase i) i ^ 2

theorem starSum_mul_edge {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A)
    (i : Fin n) :
    starSum (A.erase i) i * edge i j = edge i j * starSum (A.erase i) j ∧
      edge i j * starSum (A.erase i) i = starSum (A.erase i) j * edge i j := by
  simp only [starSum_eq, sum_mul, mul_sum]
  constructor
  · refine sum_congr rfl fun a ha => edge_move (mem_erase.1 ha).1 ?_
    exact fun e => hj (e ▸ (mem_erase.1 ha).2)
  · refine sum_congr rfl fun a ha => edge_move' (mem_erase.1 ha).1 ?_
    exact fun e => hj (e ▸ (mem_erase.1 ha).2)

theorem sum_starSum_mul_edge {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A) :
    ∑ i ∈ A, (starSum (A.erase i) i * edge i j + edge i j * starSum (A.erase i) i) =
      2 * (starSum A j ^ 2 - (A.card : ℂ) • 1) := by
  have hi : ∀ i ∈ A, starSum (A.erase i) i * edge i j + edge i j * starSum (A.erase i) i =
      (edge i j * starSum A j - 1) + (starSum A j * edge i j - 1) := by
    intro i hi
    have h : starSum A j = edge i j + starSum (A.erase i) j :=
      (add_sum_erase A (fun a => edge a j) hi).symm
    rw [(starSum_mul_edge hj i).1, (starSum_mul_edge hj i).2, h, mul_add, add_mul,
      edge_sq, add_sub_cancel_left, add_sub_cancel_left]
  rw [sum_congr rfl hi, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, ← starSum_eq, sum_const, Nat.cast_smul_eq_nsmul, sq, two_mul]

theorem sum_cross_terms (A B : Finset (Fin n)) (h : Disjoint A B) :
    ∑ i ∈ A, (starSum (A.erase i) i * starSum B i + starSum B i * starSum (A.erase i) i) =
      2 * (crossSq B A - ((A.card : ℂ) * B.card) • 1) := by
  have hB : ∀ i, starSum B i = ∑ j ∈ B, edge i j := by
    intro i
    rw [starSum_eq]
    exact sum_congr rfl fun j _ => edge_comm j i
  simp only [hB, mul_sum, sum_mul, ← sum_add_distrib]
  rw [sum_comm, sum_congr rfl fun j hj => sum_starSum_mul_edge (A := A)
    (show j ∉ A from fun ha => disjoint_left.1 h ha hj), ← mul_sum, sum_sub_distrib,
    sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (B.card : ℂ)]
  rfl

theorem starSum_erase_union {A B : Finset (Fin n)} (h : Disjoint A B) {i : Fin n}
    (hi : i ∈ A) :
    starSum ((A ∪ B).erase i) i = starSum (A.erase i) i + starSum B i := by
  have he : (A ∪ B).erase i = A.erase i ∪ B := by
    ext x
    have hnot : i ∉ B := disjoint_left.1 h hi
    by_cases hx : x = i
    · simp [hx, hnot]
    · simp [hx]
  rw [he, starSum_union _ _ (h.mono_left (erase_subset _ _))]

private theorem sum_starSq_union (A B : Finset (Fin n)) (h : Disjoint A B) :
    ∑ i ∈ A, starSum ((A ∪ B).erase i) i ^ 2 =
      starSq A + crossSq A B + 2 * (crossSq B A - ((A.card : ℂ) * B.card) • 1) := by
  rw [← sum_cross_terms A B h, starSq, crossSq, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [starSum_erase_union h hi]
  noncomm_ring

theorem starSq_union (A B : Finset (Fin n)) (h : Disjoint A B) :
    starSq (A ∪ B) = starSq A + starSq B + 3 * (crossSq A B + crossSq B A) -
      4 * (((A.card : ℂ) * B.card) • 1) := by
  rw [starSq, sum_union h, sum_starSq_union A B h, union_comm, sum_starSq_union B A h.symm,
    mul_comm (B.card : ℂ)]
  noncomm_ring

theorem starTotal_union (A B : Finset (Fin n)) (h : Disjoint A B) :
    starTotal (A ∪ B) = starTotal A + starTotal B + 2 * ∑ j ∈ B, starSum A j := by
  rw [starTotal, sum_union h, sum_congr rfl fun i hi => starSum_erase_union h hi, union_comm,
    sum_congr rfl fun i hi => starSum_erase_union h.symm hi, sum_add_distrib, sum_add_distrib]
  have he : ∑ i ∈ A, starSum B i = ∑ j ∈ B, starSum A j := by
    simp only [starSum_eq]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => edge_comm _ _
  rw [he, starTotal, starTotal, two_mul]
  abel

theorem starSq_insert {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A) :
    starSq (insert j A) = starSq A + 3 * starSum A j ^ 2 - (A.card : ℂ) • 1 := by
  have hsingle : crossSq A {j} = (A.card : ℂ) • 1 := by
    simp only [crossSq, starSum_eq, sum_singleton, sq, edge_sq, sum_const, Nat.cast_smul_eq_nsmul]
  rw [← singleton_union, starSq_union _ _ (disjoint_singleton_left.2 hj), hsingle,
    show crossSq {j} A = _ by rw [crossSq, sum_singleton],
    show starSq {j} = 0 by simp [starSq, starSum], card_singleton, Nat.cast_one, one_mul]
  noncomm_ring

end Lieb.Tableau
