/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetWitness
public import LeanPool.PuncturedSimplex.SimplexCosetCanonical

/-! The three distinct values exhaust the spectrum and are all attained. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {T : Finset V} {r : ℕ}

theorem values_strict (hr : 15 ≤ r) :
    1 < 1 + 5 * (2 ^ r / 4) ∧ 1 + 5 * (2 ^ r / 4) < 1 + 3 * (2 ^ r / 4) ^ 2 := by
  have growth : r < 2 ^ r := Nat.lt_two_pow_self
  have two : 2 ≤ 2 ^ r / 4 := by omega
  have e := Nat.mul_le_mul_right (2 ^ r / 4) two
  rw [pow_two]
  omega

open Classical in
/-- The number of distinct farthest cosets as a function of the punctures. -/
theorem count_by_rank (rank : Module.finrank (ZMod 2) V = r)
    (hr : 15 ≤ r) (valid : 0 ∉ T) (omitted : T.card = r - 1) :
    (farCosets (code (puncture T)) (2 ^ r / 2 - r)).card =
      if Module.finrank (ZMod 2) (flipHull T) = r - 1 then 1 + 5 * (2 ^ r / 4)
      else if Module.finrank (ZMod 2) (flipHull T) = r - 2 ∧ (∑ v ∈ T, v) = 0 then
        1 + 3 * (2 ^ r / 4) ^ 2
      else 1 := by
  have e := (punctured_counts rank hr valid omitted).2.2.2.1
  simpa only [formula, independent_iff omitted] using e

/-- Sharp universal bounds. The maximum occurs exactly at codimension two
with zero sum. The intermediate value occurs exactly for independent T. -/
theorem extremal_iff (rank : Module.finrank (ZMod 2) V = r)
    (hr : 15 ≤ r) (valid : 0 ∉ T) (omitted : T.card = r - 1) :
    let m := (farCosets (code (puncture T)) (2 ^ r / 2 - r)).card
    1 ≤ m ∧ m ≤ 1 + 3 * (2 ^ r / 4) ^ 2 ∧
    (m = 1 + 3 * (2 ^ r / 4) ^ 2 ↔
      Module.finrank (ZMod 2) (flipHull T) = r - 2 ∧ (∑ v ∈ T, v) = 0) ∧
    (m = 1 + 5 * (2 ^ r / 4) ↔ LinearIndependent (ZMod 2) (fun x : T => x.val)) := by
  dsimp only
  rw [count_by_rank rank hr valid omitted, independent_iff omitted]
  obtain ⟨lo, hi⟩ := values_strict hr
  split
  next h =>
    have ne : Module.finrank (ZMod 2) (flipHull T) ≠ r - 2 := by omega
    exact ⟨lo.le, hi.le, iff_of_false hi.ne (fun p => ne p.1), iff_of_true rfl h⟩
  next no =>
    split
    next h =>
      exact ⟨(lo.trans hi).le, le_rfl, iff_of_true rfl h, iff_of_false hi.ne' no⟩
    next h =>
      exact ⟨le_rfl, (lo.trans hi).le, iff_of_false (lo.trans hi).ne h, iff_of_false lo.ne no⟩

/-- The values really occur for each dimension, in any given ambient
binary space. No existence assumption on a puncture configuration is needed. -/
theorem spectrum_iff (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r) (m : ℕ) :
    (∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      (farCosets (code (puncture T)) (2 ^ r / 2 - r)).card = m) ↔
    m = 1 ∨ m = 1 + 5 * (2 ^ r / 4) ∨ m = 1 + 3 * (2 ^ r / 4) ^ 2 := by
  constructor
  · rintro ⟨T, nz, size, rfl⟩
    rw [count_by_rank rank hr nz size]
    split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · obtain ⟨zero, nonzero⟩ := exists_two_kinds rank (by omega)
    rintro (rfl | rfl | rfl)
    · obtain ⟨T, nz, size, d, ne⟩ := nonzero
      refine ⟨T, nz, size, ?_⟩
      rw [count_by_rank rank hr nz size, ite_eq_right (by omega), ite_eq_right (fun p => ne p.2)]
    · obtain ⟨T, nz, size, d⟩ := exists_independent rank
      exact ⟨T, nz, size, (count_by_rank rank hr nz size).trans (ite_eq_left d)⟩
    · obtain ⟨T, nz, size, d, z⟩ := zero
      refine ⟨T, nz, size, ?_⟩
      rw [count_by_rank rank hr nz size, ite_eq_right (by omega), ite_eq_left (And.intro d z)]

end
end ThreeWeight.General.IntegralWalsh.Farthest
