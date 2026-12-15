/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import Mathlib.Data.Nat.BinaryRec
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.ByContra

/-!
# The Thue–Morse sequence and overlap avoidance

The sequence is constructed forward by binary recursion. Its even/odd
recurrences yield halving of even periods and impossibility of odd periods;
strong induction then proves the explicit index-separation property.
-/

@[expose] public section

namespace ART

/-- Parity of the binary digit sum, computed by XOR along the binary digits. -/
def ThueMorseSeq : Nat → Bool :=
  Nat.binaryRec (motive := fun _ => Bool) false (fun b _ previous => b ^^ previous)

namespace ThueMorseSeq

/-- Appending a zero binary digit leaves the sequence value unchanged. -/
@[simp] theorem even (n : Nat) : ThueMorseSeq (2 * n) = ThueMorseSeq n := by
  change Nat.binaryRec (motive := fun _ => Bool) false
    (fun b _ previous => b ^^ previous) (Nat.bit false n) = _
  rw [Nat.binaryRec_eq false n (Or.inl rfl)]
  exact Bool.false_xor _

/-- Appending a one binary digit complements the sequence value. -/
@[simp] theorem odd (n : Nat) : ThueMorseSeq (2 * n + 1) = !ThueMorseSeq n := by
  change Nat.binaryRec (motive := fun _ => Bool) false
    (fun b _ previous => b ^^ previous) (Nat.bit true n) = _
  rw [Nat.binaryRec_eq true n (Or.inl rfl)]
  exact Bool.true_xor _

/-- Each adjacent pair starting at an even index has distinct bits. -/
theorem even_ne_succ (n : Nat) :
    ThueMorseSeq (2 * n) ≠ ThueMorseSeq (2 * n + 1) := by
  rw [even, odd]
  simp

/-- Equal values separated by an even shift remain equal after halving the indices. -/
theorem eq_of_even_shift {a q j : Nat}
    (h : ThueMorseSeq (a + 2 * j) = ThueMorseSeq (a + 2 * q + 2 * j)) :
    ThueMorseSeq (a / 2 + j) = ThueMorseSeq (a / 2 + q + j) := by
  by_cases ha : a % 2 = 0
  · have ha' : a = 2 * (a / 2) := by omega
    rw [ha', show 2 * (a / 2) + 2 * j = 2 * (a / 2 + j) by omega,
      show 2 * (a / 2) + 2 * q + 2 * j = 2 * (a / 2 + q + j) by omega,
      even, even] at h
    exact h
  · have ha' : a = 2 * (a / 2) + 1 := by omega
    rw [ha', show 2 * (a / 2) + 1 + 2 * j = 2 * (a / 2 + j) + 1 by omega,
      show 2 * (a / 2) + 1 + 2 * q + 2 * j = 2 * (a / 2 + q + j) + 1 by omega,
      odd, odd] at h
    exact Bool.not_inj h

/-- An overlap of odd period forces every adjacent pair in its first period to differ. -/
theorem adjacent_ne_of_odd_period {a p : Nat} (hp : p % 2 = 1)
    (h : ∀ j, j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j))
    {j : Nat} (hj : j < p) :
    ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + j + 1) := by
  by_cases ha : (a + j) % 2 = 0
  · have heven : a + j = 2 * ((a + j) / 2) := by omega
    rw [heven]
    exact even_ne_succ _
  · have heven : a + p + j = 2 * ((a + p + j) / 2) := by omega
    have hfirst := h j (by omega)
    have hnext := h (j + 1) (by omega)
    simp only [← Nat.add_assoc] at hnext
    rw [hfirst, hnext, heven]
    exact even_ne_succ _

/-- Along an alternating binary block, an odd number of steps complements the first bit. -/
theorem eq_not_of_alternating (f : Nat → Bool) (q : Nat)
    (h : ∀ j, j < 2 * q + 1 → f j ≠ f (j + 1)) :
    f (2 * q + 1) = !f 0 := by
  induction q with
  | zero =>
      exact Bool.eq_not.mpr (h 0 (by omega)).symm
  | succ q ih =>
      have hprev := ih (fun j hj => h j (by omega))
      have hnext : f (2 * q + 2) = !f (2 * q + 1) :=
        Bool.eq_not.mpr (h (2 * q + 1) (by omega)).symm
      have hlast : f (2 * q + 3) = !f (2 * q + 2) :=
        Bool.eq_not.mpr (h (2 * q + 2) (by omega)).symm
      rw [show 2 * (q + 1) + 1 = 2 * q + 3 by omega, hlast, hnext, Bool.not_not]
      exact hprev

/-- No block of length `2 * p + 1` can have odd period `p`. -/
theorem not_odd_period {a p : Nat} (hp : p % 2 = 1)
    (h : ∀ j, j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j)) :
    False := by
  have hp' : p = 2 * (p / 2) + 1 := by omega
  have hlast := eq_not_of_alternating (fun j => ThueMorseSeq (a + j)) (p / 2)
    (fun j hj => adjacent_ne_of_odd_period hp h (by omega : j < p))
  rw [← hp', Nat.add_zero] at hlast
  have hsame : ThueMorseSeq (a + p) = ThueMorseSeq a := by
    simpa only [Nat.add_zero] using (h 0 (by omega)).symm
  have hne : ThueMorseSeq (a + p) ≠ ThueMorseSeq a := Bool.eq_not.mp hlast
  contradiction

/-- The explicit index-separation property of the Thue–Morse sequence. -/
theorem overlapFree (a p : Nat) (hp : 0 < p) :
    ∃ j, j ≤ p ∧ ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + p + j) := by
  induction p using Nat.strong_induction_on generalizing a with
  | ind p ih =>
      by_contra hbad
      have h : ∀ j, j ≤ p → ThueMorseSeq (a + j) = ThueMorseSeq (a + p + j) := by
        intro j hj
        by_contra hne
        have hex : ∃ j, j ≤ p ∧ ThueMorseSeq (a + j) ≠ ThueMorseSeq (a + p + j) :=
          ⟨j, hj, hne⟩
        contradiction
      by_cases heven : p % 2 = 0
      · have hp' : p = 2 * (p / 2) := by omega
        obtain ⟨j, hj, hne⟩ := ih (p / 2) (by omega) (a / 2) (by omega)
        have hsame := h (2 * j) (by omega)
        rw [hp'] at hsame
        have heq := eq_of_even_shift hsame
        contradiction
      · exact not_odd_period (by omega) h

end ThueMorseSeq
end ART
