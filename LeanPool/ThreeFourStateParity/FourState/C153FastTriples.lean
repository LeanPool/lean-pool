/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Tactic
/-! # The actual pathwise split into eligible triples

Appendix D.1 partitions the reset sequence into disjoint triples. It retains
the between-triple edges and trailing bits in the fixed count. This module
checks that decomposition before imposing a probability law on the bits.
-/

@[expose] public section

open scoped BigOperators

namespace C153.FastSmoothing

/-- A null reset contributes zero; a change of bit contributes one. -/
def flip (bits : ℕ → Bool) (j : ℕ) : ℕ :=
  if bits j = bits (j + 1) then 0 else 1

/-- Interior center is free precisely when both endpoints of its triple are zero. -/
def eligible (bits : ℕ → Bool) (i : ℕ) : Prop :=
  bits (3 * i) = false ∧ bits (3 * i + 2) = false

instance (bits : ℕ → Bool) (i : ℕ) : Decidable (eligible bits i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Ignore the sentinel edge after the last bit, keeping a multiple-of-three prefix. -/
def paddedFlip (bits : ℕ → Bool) (n j : ℕ) : ℕ :=
  if j < n then flip bits j else 0

/-- All contributions that depend only on retained bits. -/
def fixedCount (bits : ℕ → Bool) (n : ℕ) : ℕ :=
  let m := (n + 1) / 3
  (∑ i ∈ Finset.range m,
    ((if eligible bits i then 0 else flip bits (3 * i) + flip bits (3 * i + 1)) +
    paddedFlip bits n (3 * i + 2))) +
    ∑ j ∈ Finset.range (n + 1 - 3 * m), paddedFlip bits n (3 * m + j)

private theorem sum_triples (a : ℕ → ℕ) (m : ℕ) :
    ∑ j ∈ Finset.range (3 * m), a j =
      ∑ i ∈ Finset.range m, (a (3 * i) + a (3 * i + 1) + a (3 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = (3 * m + 1) + 1 + 1 by omega]
    simp only [Finset.sum_range_succ]
    rw [ih]
    omega

private theorem internal_flips (bits : ℕ → Bool) (i : ℕ) (h : eligible bits i) :
    flip bits (3 * i) + flip bits (3 * i + 1) =
      2 * (if bits (3 * i + 1) then 1 else 0) := by
  rcases h with ⟨h₀, h₂⟩
  unfold flip
  rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega, h₀, h₂]
  cases bits (3 * i + 1) <;> decide

/-- The literal displacement equals a retained count plus twice the
number of occupied eligible centers. The identity includes zero attempts. -/
theorem flip_count_decomposition (bits : ℕ → Bool) (n : ℕ) :
    ∑ j ∈ Finset.range n, flip bits j =
      fixedCount bits n +
        2 * ∑ i ∈ Finset.range ((n + 1) / 3),
          if eligible bits i ∧ bits (3 * i + 1) = true then 1 else 0 := by
  let m := (n + 1) / 3
  have hm : 3 * m ≤ n + 1 := by dsimp [m]; omega
  have hpad : (∑ j ∈ Finset.range (n + 1), paddedFlip bits n j) =
      ∑ j ∈ Finset.range n, flip bits j := by
    rw [Finset.sum_range_succ]
    simp only [paddedFlip, lt_self_iff_false, ite_false, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  have hsplit := Finset.sum_range_add (f := paddedFlip bits n) (3 * m) (n + 1 - 3 * m)
  rw [show 3 * m + (n + 1 - 3 * m) = n + 1 by omega, hpad, sum_triples] at hsplit
  rw [hsplit, fixedCount, Finset.mul_sum]
  change _ + _ = (_ + _) + _
  rw [add_right_comm]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hlast : 3 * i + 1 < n := by
    have := Finset.mem_range.mp hi
    omega
  simp only [paddedFlip, ite_eq_left hlast, ite_eq_left (show 3 * i < n by omega)]
  by_cases h : eligible bits i
  · rw [internal_flips bits i h]
    cases bits (3 * i + 1) <;> simp [h, Nat.add_comm]
  · simp [h]

/-- The bits that are not fixed by the conditioning in Appendix D.1. -/
def freeCenters (bits : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  ((Finset.range ((n + 1) / 3)).filter (eligible bits)).image (fun i ↦ 3 * i + 1)

private theorem not_free {bits : ℕ → Bool} {n j : ℕ}
    (h : ∀ i < (n + 1) / 3, eligible bits i → j ≠ 3 * i + 1) :
    j ∉ freeCenters bits n := by
  simp only [freeCenters, Finset.mem_image, Finset.mem_filter, Finset.mem_range, not_exists]
  rintro i ⟨⟨hi, he⟩, hij⟩
  exact h i hi he hij.symm

/-- Replacing any subset of the free center bits preserves both eligibility
and the entire fixed count. In particular, changing the centers cannot change
any contribution involving a trailing bit. -/
theorem conditioning_fixes_count {bits other : ℕ → Bool} {n : ℕ}
    (h : ∀ j, j ∉ freeCenters bits n → other j = bits j) :
    (∀ i, eligible other i ↔ eligible bits i) ∧ fixedCount other n = fixedCount bits n := by
  have hleft (i : ℕ) : other (3 * i) = bits (3 * i) :=
    h _ (not_free fun _ _ _ ↦ by omega)
  have hright (i : ℕ) : other (3 * i + 2) = bits (3 * i + 2) :=
    h _ (not_free fun _ _ _ ↦ by omega)
  have htest (i : ℕ) : eligible other i ↔ eligible bits i := by
    unfold eligible
    rw [hleft, hright]
  refine ⟨htest, ?_⟩
  simp only [fixedCount]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hnext : other (3 * i + 2 + 1) = bits (3 * i + 2 + 1) :=
      h _ (not_free fun _ _ _ ↦ by omega)
    have hborder : paddedFlip other n (3 * i + 2) = paddedFlip bits n (3 * i + 2) := by
      simp only [paddedFlip, flip, hright, hnext]
    rw [hborder]
    by_cases he : eligible bits i
    · simp [he, (htest i).mpr he]
    · have hc : other (3 * i + 1) = bits (3 * i + 1) := h _
        (not_free fun j _ hj eq ↦ he (by simpa only [show j = i by omega] using hj))
      simp [he, (htest i).not.mpr he, flip, hleft, hc, hright,
        show 3 * i + 1 + 1 = 3 * i + 2 by omega]
  · apply Finset.sum_congr rfl
    intro j _
    have h₀ : other (3 * ((n + 1) / 3) + j) = bits (3 * ((n + 1) / 3) + j) :=
      h _ (not_free fun _ _ _ ↦ by omega)
    have h₁ : other (3 * ((n + 1) / 3) + j + 1) = bits (3 * ((n + 1) / 3) + j + 1) :=
      h _ (not_free fun _ _ _ ↦ by omega)
    simp only [paddedFlip, flip, h₀, h₁]

end C153.FastSmoothing
