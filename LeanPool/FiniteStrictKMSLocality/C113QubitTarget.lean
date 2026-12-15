/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DiagonalGibbs
public import LeanPool.FiniteStrictKMSLocality.HilbertFourier

/-! Actual 2^N computational basis and source DRE13 (27). -/

@[expose] public section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
namespace C113Physical
/-- A spin basis configuration gives one Boolean occupation per site. -/
abbrev Basis (N : ℕ) := Fin N → Bool
/-- Complex matrices on the spin basis configurations of the chain. -/
abbrev Op (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

/-- The diagonal projector onto occupation of the given site. -/
def occupation {N : ℕ} (i : Fin N) : Op N :=
  diagonal (fun x => if x i then 1 else 0)
/-- The Pauli Z operator on the given site. -/
def pauliZ {N : ℕ} (i : Fin N) : Op N :=
  diagonal (fun x => if x i then -1 else 1)
/-- The left endpoint of a nearest-neighbor bond. -/
def leftSite {N : ℕ} (i : Fin (N - 1)) : Fin N := ⟨i.val, by omega⟩
/-- The right endpoint of a nearest-neighbor bond. -/
def rightSite {N : ℕ} (i : Fin (N - 1)) : Fin N := ⟨i.val + 1, by omega⟩
/-- The diagonal projector onto joint occupation of both sites of the bond. -/
def bond {N : ℕ} (i : Fin (N - 1)) : Op N :=
  occupation (leftSite i) * occupation (rightSite i)
/-- The diagonal spin-chain Hamiltonian with occupation and bond terms. -/
def hamiltonian (N : ℕ) : Op N :=
  (∑ i : Fin N, occupation i) + ∑ i : Fin (N - 1), bond i

/-- The number of occupied sites in the given basis configuration. -/
def occupationCount {N : ℕ} (x : Basis N) : ℕ :=
  ∑ i : Fin N, if x i then 1 else 0
/-- The number of bonds with both sites occupied in the given configuration. -/
def bondCount {N : ℕ} (x : Basis N) : ℕ :=
  ∑ i : Fin (N - 1), if x (leftSite i) && x (rightSite i) then 1 else 0
/-- The sum of the occupied site and occupied bond counts. -/
def energy {N : ℕ} (x : Basis N) : ℝ := occupationCount x + bondCount x

/-- The configuration occupied exactly at the sites before position `p`. -/
def wall (N : ℕ) (p : Fin (N + 1)) : Basis N := fun i => decide (i.val < p.val)

lemma wall_injective (N : ℕ) : Function.Injective (wall N) := by
  intro p q h
  apply Fin.ext
  by_contra hpq
  have hw : ∀ i : Fin N, (i.val < p.val) ↔ i.val < q.val := by
    intro i
    have hi := congrFun h i
    simpa [wall] using hi
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hpn : p.val < N := by omega
    have hh : p.val < p.val := (hw ⟨p.val, hpn⟩).2 (by simpa only using hlt)
    omega
  · have hqn : q.val < N := by omega
    have hh : q.val < q.val := (hw ⟨q.val, hqn⟩).1 (by simpa only using hgt)
    omega

lemma occupation_eq_Z {N : ℕ} (i : Fin N) :
    occupation i = (1 / 2 : ℂ) • (1 - pauliZ i) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [occupation, pauliZ, diagonal_apply_eq, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul]
    cases x i <;> norm_num
  · simp [occupation, pauliZ, h]

lemma bond_eq_ZZ {N : ℕ} (i : Fin (N - 1)) :
    bond i = (1 / 4 : ℂ) •
      (1 - pauliZ (leftSite i) - pauliZ (rightSite i) +
        pauliZ (leftSite i) * pauliZ (rightSite i)) := by
  rw [bond, occupation_eq_Z, occupation_eq_Z, smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  module

lemma adjacent_distinct {N : ℕ} (i : Fin (N - 1)) : leftSite i ≠ rightSite i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [leftSite, rightSite] at hv
  omega

lemma occupation_norm_le {N : ℕ} (i : Fin N) : ‖occupation i‖ ≤ 1 := by
  rw [occupation, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
  intro x
  cases x i <;> norm_num

lemma bond_norm_le {N : ℕ} (i : Fin (N - 1)) : ‖bond i‖ ≤ 1 := by
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    have hl := occupation_norm_le (leftSite i)
    have hr := occupation_norm_le (rightSite i)
    nlinarith [norm_nonneg (occupation (leftSite i)), norm_nonneg (occupation (rightSite i))])

lemma hamiltonian_eq_diagonal (N : ℕ) :
    hamiltonian N = C113.diagonalHamiltonian (energy (N := N)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [hamiltonian, Matrix.add_apply, Matrix.sum_apply, bond, occupation,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, C113.diagonalHamiltonian]
    simp only [energy, occupationCount, bondCount, Nat.cast_sum]
    push_cast
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      cases x i <;> simp
    · apply Finset.sum_congr rfl
      intro i hi
      cases x (leftSite i) <;> cases x (rightSite i) <;> simp
  · simp [hamiltonian, bond, occupation, Matrix.diagonal_mul_diagonal,
      C113.diagonalHamiltonian, Matrix.sum_apply, h]

lemma occupationCount_wall (N : ℕ) (p : Fin (N + 1)) :
    occupationCount (wall N p) = p.val := by
  simp only [occupationCount, wall, decide_eq_true_eq]
  rw [← Finset.card_filter]
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]

lemma bondCount_wall (N : ℕ) (p : Fin (N + 1)) :
    bondCount (wall N p) = p.val - 1 := by
  have hi (i : Fin (N - 1)) :
      (if wall N p (leftSite i) && wall N p (rightSite i) then 1 else 0 : ℕ) =
        if i.val < p.val - 1 then 1 else 0 := by
    change (if decide (i.val < p.val) && decide (i.val + 1 < p.val) then 1 else 0 : ℕ) = _
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    split_ifs <;> omega
  simp_rw [bondCount, hi]
  rw [← Finset.card_filter]
  change Finset.card (Finset.univ.filter (fun i : Fin (N - 1) => i.val < p.val - 1)) = p.val - 1
  rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]

lemma energy_wall (N : ℕ) (p : Fin (N + 1)) :
    energy (wall N p) = if p.val = 0 then 0 else 2 * (p.val : ℝ) - 1 := by
  rw [energy, occupationCount_wall, bondCount_wall]
  by_cases h : p.val = 0
  · simp [h]
  · rw [ite_eq_right h, Nat.cast_sub (by omega : 1 ≤ p.val)]
    push_cast
    ring

lemma energy_wall_gap {N : ℕ} (p q : Fin (N + 1)) (h : q.val < p.val) :
    (p.val : ℝ) - q.val ≤ energy (wall N p) - energy (wall N q) := by
  rw [energy_wall, energy_wall]
  have hp : p.val ≠ 0 := by omega
  rw [ite_eq_right hp]
  by_cases hq : q.val = 0
  · rw [ite_eq_left hq, hq, Nat.cast_zero]
    have hh : (1 : ℝ) ≤ p.val := by exact_mod_cast (show 1 ≤ p.val by omega)
    linarith
  · rw [ite_eq_right hq]
    have hh : (q.val : ℝ) ≤ p.val := by exact_mod_cast h.le
    linarith

lemma basis_card (N : ℕ) : Fintype.card (Basis N) = 2 ^ N := by
  simp [Basis]

end C113Physical
