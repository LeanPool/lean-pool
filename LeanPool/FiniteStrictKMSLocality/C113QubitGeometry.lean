/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113QubitTarget

/-! C113 Qubit Geometry for the selected C113 scope. -/

@[expose] public section


open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical

/-- Four independent computational-basis assignments on one actual adjacent bond. -/
def bondConfig {N : ℕ} (i : Fin (N - 1)) (a b : Bool) : Basis N :=
  fun k => if k = leftSite i then a else if k = rightSite i then b else false

lemma bondConfig_left {N : ℕ} (i : Fin (N - 1)) (a b : Bool) :
    bondConfig i a b (leftSite i) = a := by simp [bondConfig]
lemma bondConfig_right {N : ℕ} (i : Fin (N - 1)) (a b : Bool) :
    bondConfig i a b (rightSite i) = b := by
  simp [bondConfig, Ne.symm (adjacent_distinct i)]

lemma bondConfig_entry {N : ℕ} (i : Fin (N - 1)) (a b : Bool) :
    bond i (bondConfig i a b) (bondConfig i a b) = if a && b then 1 else 0 := by
  simp only [bond, occupation, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    bondConfig_left, bondConfig_right]
  cases a <;> cases b <;> norm_num

/-- A nonzero mixed two-site difference proves a genuine interaction on every edge.
Any constant plus a function of the left bit plus a function of the right bit
has zero mixed difference; this value is exactly the ZZ coefficient times four. -/
theorem bond_genuine_interaction {N : ℕ} (i : Fin (N - 1)) :
    bond i (bondConfig i true true) (bondConfig i true true) -
      bond i (bondConfig i true false) (bondConfig i true false) -
      bond i (bondConfig i false true) (bondConfig i false true) +
      bond i (bondConfig i false false) (bondConfig i false false) = 1 := by
  rw [bondConfig_entry, bondConfig_entry, bondConfig_entry, bondConfig_entry]
  norm_num

lemma occupation_norm_eq_one {N : ℕ} (i : Fin N) : ‖occupation i‖ = 1 := by
  apply le_antisymm (occupation_norm_le i)
  have h := C113.entry_norm_le_operator (occupation i) (fun _ => true) (fun _ => true)
  simpa [occupation] using h

lemma bond_norm_eq_one {N : ℕ} (i : Fin (N - 1)) : ‖bond i‖ = 1 := by
  apply le_antisymm (bond_norm_le i)
  have h := C113.entry_norm_le_operator (bond i) (bondConfig i true true) (bondConfig i true true)
  rw [bondConfig_entry] at h
  simpa using h

lemma occupationCount_le {N : ℕ} (x : Basis N) : occupationCount x ≤ N := by
  calc
    _ ≤ ∑ _i : Fin N, (1 : ℕ) := Finset.sum_le_sum fun i _ => by cases x i <;> simp
    _ = N := by simp
lemma bondCount_le {N : ℕ} (x : Basis N) : bondCount x ≤ N - 1 := by
  calc
    _ ≤ ∑ _i : Fin (N - 1), (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      cases x (leftSite i) <;> cases x (rightSite i) <;> simp
    _ = N - 1 := by simp

lemma energy_range {N : ℕ} (x : Basis N) :
    0 ≤ energy x ∧ energy x ≤ (N : ℝ) + (N - 1 : ℕ) := by
  constructor
  · dsimp [energy]; positivity
  · dsimp only [energy]
    have ho : (occupationCount x : ℝ) ≤ N := by exact_mod_cast occupationCount_le x
    have hb : (bondCount x : ℝ) ≤ (N - 1 : ℕ) := by exact_mod_cast bondCount_le x
    linarith

lemma energy_all_zero (N : ℕ) : energy (fun _ : Fin N => false) = 0 := by
  simp [energy, occupationCount, bondCount]
lemma energy_all_one (N : ℕ) :
    energy (fun _ : Fin N => true) = (N : ℝ) + (N - 1 : ℕ) := by
  simp [energy, occupationCount, bondCount]

/-- Actual energy endpoints, hence source spectral width 2N−1 when N≥1. -/
theorem actual_energy_extrema {N : ℕ} (hN : 1 ≤ N) :
    energy (fun _ : Fin N => false) = 0 ∧
      energy (fun _ : Fin N => true) = 2 * (N : ℝ) - 1 ∧
      ∀ x : Basis N, 0 ≤ energy x ∧ energy x ≤ 2 * (N : ℝ) - 1 := by
  have hh : (N : ℝ) + (N - 1 : ℕ) = 2 * (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN]
    push_cast
    ring
  refine ⟨energy_all_zero N, ?_, ?_⟩
  · rw [energy_all_one, hh]
  · intro x
    simpa only [hh] using energy_range x

end C113Physical
