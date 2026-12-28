/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FibonacciShifts.DigitMass

/-!
# Attainable numbers of ones in the correction word

Alternating low digits and high zero padding realize the admissible weights.
-/

@[expose] public section

namespace FibShift.Distribution
open Nat Finset

/-- Alternating low digits of prescribed weight, with zero padding at the
high end. Both the value and the value after one shift are explicit. -/
theorem weight_word (n h : ℕ) (le : 2 * h ≤ n + 1) :
    ∃ w : Word, OK w ∧ w.length = n ∧ (w.filter id).length = h ∧
      value w + 1 = fib (2 * h + 1) ∧ raise w + 1 = fib (2 * h + 2) := by
  induction h generalizing n with
  | zero =>
    have aux (r : ℕ) : ∃ w : Word, OK w ∧ w.length = r ∧ (w.filter id).length = 0 ∧
        value w = 0 ∧ raise w = 0 := by
      induction r with
      | zero => exact ⟨[], trivial, rfl, rfl, rfl, rfl⟩
      | succ r ih =>
        obtain ⟨w, hw, hn, hd, hv, hr⟩ := ih
        exact ⟨false :: w, ⟨hw, by simp⟩, by simp [hn], by simp [hd],
          by simp [vc, digit, hr], by simp [rc, digit, hv, hr]⟩
    obtain ⟨w, hw, hn, hd, hv, hr⟩ := aux n
    exact ⟨w, hw, hn, hd, by rw [hv]; decide, by rw [hr]; decide⟩
  | succ h ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        have e : h = 0 := by omega
        subst h
        exact ⟨[true], ⟨trivial, fun _ => rfl⟩, rfl, rfl, by decide, by decide⟩
      | succ n =>
        obtain ⟨w, hw, hn, hd, hv, hr⟩ := ih n (by omega)
        have a : fib (2 * h + 3) = fib (2 * h + 1) + fib (2 * h + 2) := fib_add_two
        have b : fib (2 * h + 4) = fib (2 * h + 2) + fib (2 * h + 3) := fib_add_two
        refine ⟨true :: false :: w, ⟨⟨hw, by simp⟩, fun _ => rfl⟩,
          by simp [hn], by simp [hd], ?_, ?_⟩
        · rw [vc, rc, show 2 * (h + 1) + 1 = 2 * h + 3 by omega]
          simp [digit]
          omega
        · rw [rc, vc, rc, show 2 * (h + 1) + 2 = 2 * h + 4 by omega]
          simp [digit]
          omega

theorem weight_iff (n h : ℕ) :
    (∃ w : Word, OK w ∧ w.length = n ∧ (w.filter id).length = h) ↔ 2 * h ≤ n + 1 := by
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    exact ones_bound w hw
  · intro le
    obtain ⟨w, hw, hn, hd, _⟩ := weight_word n h le
    exact ⟨w, hw, hn, hd⟩

/-- The cutoff lies before the final shift of block k. A legal word with h ones
has value F(k+2) - x - 2, where x is the cutoff. -/
theorem weight_cutoff (k h : ℕ) (le : 2 * h + 3 ≤ k) :
    let x := fib (k + 2) - 1 - fib (2 * h + 1)
    x ∈ Ico (fib (k + 1)) (fib (k + 2)) ∧ x < fib (k + 2) - 1 ∧
    ∃ w : Word, OK w ∧ w.length = k - 2 ∧ (w.filter id).length = h ∧
      x + 2 + value w = fib (k + 2) ∧
      (∑ i ∈ range (k - 2), value (w.drop (i + 1))) + 2 * h + 1 = fib (2 * h + 2) := by
  obtain ⟨w, hw, hn, hd, hv, hr⟩ := weight_word (k - 2) h (by omega)
  have e := fib_mono le
  have a : fib (2 * h + 3) = fib (2 * h + 1) + fib (2 * h + 2) := fib_add_two
  have b := fib_pos.mpr (show 0 < 2 * h + 2 by omega)
  have c : fib (k + 2) = fib k + fib (k + 1) := fib_add_two
  dsimp only
  refine ⟨mem_Ico.mpr (by omega), by omega, w, hw, hn, hd, by omega, ?_⟩
  have m := digit_mass w
  rw [hn, hd] at m
  rw [m, hr]

end FibShift.Distribution
