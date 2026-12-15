/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143LiteralNumberSectors

/-! The actual accepted Hamiltonian has no entries between different exact
particle-number sectors, at every cutoff. This is proved from the actual
annihilation entries and their conjugate-transpose creation matrices. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate Matrix
namespace AbPhLean.C143LiteralNumberSectors
open C143UncappedLadderCore C143ActualFiniteFock
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- A checked integer degree shift for a concrete cutoff matrix. -/
def MatrixShift {Q : ℕ} (A : Mat V Q) (d : ℤ) : Prop :=
  ∀ n k, (total (occ n) : ℤ) ≠ (total (occ k) : ℤ) + d → A n k = 0

lemma matrixShift_zero (Q : ℕ) (d : ℤ) : MatrixShift (0 : Mat V Q) d := by
  intro n k h
  rfl

lemma matrixShift_add {Q : ℕ} {A B : Mat V Q} {d : ℤ}
    (hA : MatrixShift A d) (hB : MatrixShift B d) : MatrixShift (A+B) d := by
  intro n k h
  simp only [Matrix.add_apply, hA n k h, hB n k h, add_zero]

lemma matrixShift_smul {Q : ℕ} {A : Mat V Q} {d : ℤ}
    (z : ℂ) (hA : MatrixShift A d) : MatrixShift (z • A) d := by
  intro n k h
  simp only [Matrix.smul_apply, hA n k h, smul_zero]

lemma matrixShift_sum {Q : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Mat V Q) (d : ℤ)
    (hA : ∀ i ∈ s, MatrixShift (A i) d) : MatrixShift (∑ i ∈ s, A i) d := by
  intro n k h
  simp only [Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  exact hA i hi n k h

lemma matrixShift_mul {Q : ℕ} {A B : Mat V Q} {a b : ℤ}
    (hA : MatrixShift A a) (hB : MatrixShift B b) : MatrixShift (A*B) (a+b) := by
  intro n k h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l hl
  by_cases hnl : (total (occ n) : ℤ) = (total (occ l) : ℤ) + a
  · rw [hB l k (by intro hlk; apply h; omega), mul_zero]
  · rw [hA n l hnl, zero_mul]

theorem annMatrix_shift (Q : ℕ) (i : Option V) :
    MatrixShift (annMatrix Q i) (-1) := by
  intro n k h
  unfold annMatrix
  split_ifs with hk
  · exfalso
    apply h
    have ht := congrArg total hk
    rw [total_raise] at ht
    have ht' : (total (occ k) : ℤ) = (total (occ n) : ℤ) + 1 := by exact_mod_cast ht
    omega
  · rfl

theorem creMatrix_shift (Q : ℕ) (i : Option V) :
    MatrixShift (creMatrix Q i) 1 := by
  intro n k h
  change star (annMatrix Q i k n) = 0
  rw [annMatrix_shift Q i k n (by intro hkn; apply h; omega), star_zero]

/-- Actual hopping and onsite Kerr preserve total particle number, including
at the boundary of every accepted finite cutoff. -/
theorem hMatrix_shift (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    MatrixShift (hMatrix Q G J U) 0 := by
  unfold hMatrix
  apply matrixShift_add
  · apply matrixShift_smul
    apply matrixShift_sum
    intro i hi
    apply matrixShift_sum
    intro j hj
    split_ifs
    · simpa using matrixShift_mul (creMatrix_shift Q i) (annMatrix_shift Q j)
    · exact matrixShift_zero Q 0
  · apply matrixShift_smul
    apply matrixShift_sum
    intro i hi
    rw [pow_two, pow_two]
    simpa using matrixShift_mul
      (matrixShift_mul (creMatrix_shift Q i) (creMatrix_shift Q i))
      (matrixShift_mul (annMatrix_shift Q i) (annMatrix_shift Q i))

theorem hMatrix_between_distinct_numbers (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (n k : Occ V Q) (hnk : total (occ n) ≠ total (occ k)) :
    hMatrix Q G J U n k = 0 := by
  apply hMatrix_shift Q G J U n k
  intro h
  apply hnk
  exact_mod_cast (by simpa only [add_zero] using h :
    (total (occ n) : ℤ) = (total (occ k) : ℤ))

end AbPhLean.C143LiteralNumberSectors
