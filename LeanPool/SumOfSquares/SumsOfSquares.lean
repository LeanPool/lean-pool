/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import TauCeti.Algebra.Ring.Semireal

/-!
# Sums of squares in rings

General facts about Mathlib's `IsSumSq` that the library uses and Mathlib lacks.

* `IsSumSq.exists_list`: a sum of squares is `∑ q ∈ L, q * q` for a list `L`, and
  `IsSumSq.list_sum_mul_self`: every such sum is one.
* `IsSumSq.sq`, `IsSumSq.pow`: squares, and powers of sums of squares; `IsSumSq.ofNat`: numerals;
  `IsSumSq.smul`: a sum of squares of scalars times a sum of squares. Ring homomorphisms preserve
  sums of squares by `IsSumSq.map`.
* `IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero`: in a formally real ring, a vanishing sum
  of the squares of a list has every term zero.
-/

@[expose] public section

/-- A sum of squares is the sum of the squares of the elements of a list. -/
theorem IsSumSq.exists_list {R : Type*} [AddMonoid R] [Mul R] {h : R} (hh : IsSumSq h) :
    ∃ L : List R, h = (L.map fun q ↦ q * q).sum := by
  induction hh with
  | zero => exact ⟨[], by simp⟩
  | sq_add a _ ih =>
    obtain ⟨L, rfl⟩ := ih
    exact ⟨a :: L, by simp⟩

/-- The sum of the squares of the elements of a list is a sum of squares. -/
theorem IsSumSq.list_sum_mul_self {R : Type*} [AddMonoid R] [Mul R] (L : List R) :
    IsSumSq (L.map fun q ↦ q * q).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simpa using IsSumSq.sq_add a ih

/-- A square is a sum of squares. -/
theorem IsSumSq.sq {R : Type*} [CommSemiring R] (x : R) : IsSumSq (x ^ 2) :=
  (IsSquare.sq x).isSumSq

/-- A numeral is a sum of squares. -/
theorem IsSumSq.ofNat {R : Type*} [NonAssocSemiring R] (n : ℕ) [n.AtLeastTwo] :
    IsSumSq (ofNat(n) : R) :=
  Nat.cast_ofNat (R := R) (n := n) ▸ IsSumSq.natCast n

/-- A power of a sum of squares is a sum of squares. -/
theorem IsSumSq.pow {R : Type*} [CommSemiring R] {x : R} (hx : IsSumSq x) (n : ℕ) :
    IsSumSq (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsSumSq.one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

/-- Maps preserving multiplication and addition, such as ring homomorphisms, preserve sums of
squares. Tau Ceti's `IsSumSq.map` is the case of homomorphisms of non-unital semirings. -/
theorem IsSumSq.map_of_mulHomClass {R S F : Type*} [Mul R] [AddZeroClass R] [Mul S] [AddZeroClass S]
    [FunLike F R S] [MulHomClass F R S] [AddMonoidHomClass F R S] {s : R} (hs : IsSumSq s)
    (f : F) : IsSumSq (f s) := by
  induction hs with
  | zero => simp
  | sq_add a _ ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add _ ih

/-- A sum of squares of scalars times a sum of squares is a sum of squares, such as `c • s` for a
real `c ≥ 0` (`(Real.isSquare_iff.2 hc).isSumSq`). -/
theorem IsSumSq.smul {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] {c : R} {s : A}
    (hc : IsSumSq c) (hs : IsSumSq s) : IsSumSq (c • s) := by
  rw [Algebra.smul_def]
  exact (hc.map (algebraMap R A)).mul hs

/-- A nontrivial formally real ring has characteristic zero: `n + 1` is `1` plus a sum of squares,
so it is not `0`. -/
theorem IsFormallyReal.charZero (R : Type*) [CommRing R] [Nontrivial R] [IsFormallyReal R] :
    CharZero R := by
  refine charZero_of_inj_zero fun n hn ↦ ?_
  rcases n with _ | k
  · rfl
  have h1 : (1 : R) + k = 0 := by rw [add_comm, ← Nat.cast_succ]; exact hn
  exact absurd (IsFormallyReal.eq_zero_of_add_right (by simp)
    (IsSumSq.natCast k) h1) one_ne_zero

/-- In a formally real ring, if the sum of the squares of the elements of a list vanishes, every
element vanishes. -/
theorem IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero {R : Type*} [Ring R]
    [IsFormallyReal R] {L : List R} (h : (L.map fun a ↦ a * a).sum = 0) : ∀ a ∈ L, a = 0 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hL := IsSumSq.list_sum_mul_self L
    have hb := eq_zero_of_add_right (IsSumSq.mul_self b) hL h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact IsReduced.eq_zero a ⟨2, by rwa [sq]⟩
    · exact ih (eq_zero_of_add_left (IsSumSq.mul_self b) hL h) a ha
