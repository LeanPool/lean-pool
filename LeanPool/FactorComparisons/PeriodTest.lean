/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# Least period of simultaneous divisibility

The test accepts when all periods divide the input or none do. The nonconstant family
hypothesis is essential to recover the least common multiple.
-/

@[expose] public section

namespace FactorBound.Unanimity

variable {t : ℕ} (p : Fin t → ℕ)

/-- Divisibility by any one period implies divisibility by all. -/
def agree (x : ℕ) : Prop := ∀ i j, p i ∣ x → p j ∣ x

lemma multiple (d : ℕ) (all : ∀ i, p i ∣ d) (r : ℕ) : agree p (d + r) ↔ agree p r := by
  have add (i) := Nat.dvd_add_iff_right (n := r) (all i)
  simp only [agree, ← add]

/-- The unanimous test has fundamental period lcm even when the periods share factors.
The constant family must be excluded, as the test then accepts everything. -/
theorem agree_period (varied : ∃ i j, p i ≠ p j) (d : ℕ) :
    (∀ r, agree p (r + d) ↔ agree p r) ↔ Finset.univ.lcm p ∣ d := by
  constructor
  · intro stable
    have all (n : ℕ) : agree p (n * d) := by
      induction n with
      | zero => simp [agree]
      | succ n ih => rw [Nat.succ_mul, stable]; exact ih
    apply Finset.lcm_dvd
    intro a _
    by_contra bad
    have none (j) : ¬ p j ∣ d := by
      intro e
      exact bad (by simpa using all 1 j a (by simpa using e))
    have off (i j) : ¬ p j ∣ p i + d := by
      intro e
      let g := Nat.gcd (p i) d
      let u := p i / g
      have ug : u * g = p i := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have ii : p i ∣ u * d := by
        conv_lhs => rw [← ug]
        exact Nat.mul_dvd_mul_left u (Nat.gcd_dvd_right _ _)
      have jj := all u i j ii
      have ji := (Nat.dvd_add_iff_left jj).mpr (by
        rw [← Nat.left_distrib]
        exact dvd_mul_of_dvd_right e u : p j ∣ u * p i + u * d)
      have f := Nat.dvd_gcd ji jj
      rw [Nat.gcd_mul_left, ug] at f
      exact none j ((Nat.dvd_add_iff_right f).mpr e)
    have each (i j) : p j ∣ p i :=
      (stable (p i)).mp (fun l _ h => False.elim (off i l h)) i j dvd_rfl
    obtain ⟨i, j, e⟩ := varied
    exact e (Nat.dvd_antisymm (each j i) (each i j))
  · intro h r
    rw [Nat.add_comm]
    exact multiple p _ (fun i => Finset.lcm_dvd_iff.mp h i (Finset.mem_univ i)) r

end FactorBound.Unanimity
