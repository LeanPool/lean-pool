/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143HamiltonianNumberPreservation

/-! The bounded sector block acts exactly as the accepted, uncompressed
polynomial-core Hamiltonian on the corresponding normalized finite basis. -/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate Matrix
namespace AbPhLean.C143LiteralNumberSectors
open C143UncappedLadderCore C143ActualFiniteFock C143ActualRootAlgebra
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Choose the accepted cutoff index carrying an already admissible occupation. -/
def occupationToOcc (Q : ℕ) (n : Occupation V) (hn : total n ≤ Q) : Occ V Q :=
  Classical.choose ((occ_range Q n).mpr hn)

@[simp] theorem occ_occupationToOcc (Q : ℕ) (n : Occupation V) (hn : total n ≤ Q) :
    occ (occupationToOcc Q n hn) = n :=
  Classical.choose_spec ((occ_range Q n).mpr hn)

/-- The cutoff-independent literal source entry formula. -/
theorem hMatrix_entry_occupation (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (n k : Occupation V) (hn : total n ≤ Q) (hk : total k ≤ Q) :
    hMatrix Q G J U (occupationToOcc Q n hn) (occupationToOcc Q k hk) =
      normFactor n * (hamiltonian G (J : ℂ) (U : ℂ) (ket k)).coeff n := by
  rw [← matrix_hamiltonian]
  simp only [matrixQ, encodeQ, occ_occupationToOcc]

/-- Exact-sector entries are unchanged if evaluated inside any larger cutoff. -/
theorem blockMatrix_eq_any_cutoff (m Q : ℕ) (hmQ : m ≤ Q)
    (G : SimpleGraph (Option V)) (J U : ℝ) (n k : Sector V m) :
    blockMatrix m G J U n k =
      hMatrix Q G J U
        (occupationToOcc Q n.val (n.property.le.trans hmQ))
        (occupationToOcc Q k.val (k.property.le.trans hmQ)) := by
  rw [blockMatrix_entry, hMatrix_entry_occupation]

/-- Number preservation holds for the unrestricted polynomial Hamiltonian,
not merely inside one finite compression. -/
theorem hamiltonian_ket_coeff_zero (G : SimpleGraph (Option V)) (J U : ℝ)
    (n k : Occupation V) (hnk : total n ≠ total k) :
    (hamiltonian G (J : ℂ) (U : ℂ) (ket k)).coeff n = 0 := by
  let Q := max (total n) (total k)
  have h := hMatrix_between_distinct_numbers Q G J U
    (occupationToOcc Q n (le_max_left _ _))
    (occupationToOcc Q k (le_max_right _ _)) (by simpa using hnk)
  rw [hMatrix_entry_occupation] at h
  exact (mul_eq_zero.mp h).resolve_left (normFactor_nonzero n)

/-- The normalized polynomial realization of one exact finite sector. -/
def decodeSector {m : ℕ} (x : SectorHilbert V m) : Poly V :=
  ∑ n : Sector V m, x n • ket n.val

/-- The normalized coordinates of a sector vector at its actual occupation. -/
theorem decodeSector_coeff_same {m : ℕ} (x : SectorHilbert V m) (n : Sector V m) :
    normFactor n.val * (decodeSector x).coeff n.val = x n := by
  unfold decodeSector
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single n]
  · simp only [AddMonoidAlgebra.coeff_smul_apply, ket, MvPolynomial.coeff_monomial,
      ite_true, smul_eq_mul]
    field_simp [normFactor_nonzero n.val]
  · intro k hk hkn
    have hval : n.val ≠ k.val := fun h => hkn (Subtype.ext h.symm)
    simp [ket, hval]
  · simp

theorem decodeSector_coeff_other {m : ℕ} (x : SectorHilbert V m)
    (n : Occupation V) (hn : total n ≠ m) : (decodeSector x).coeff n = 0 := by
  have hnot (k : Sector V m) : n ≠ k.val := by
    intro h
    exact hn (h.symm ▸ k.property)
  simp [decodeSector, ket, hnot]

/-- The exact sector is invariant under the actual polynomial Hamiltonian. -/
theorem hamiltonian_decodeSector_coeff_other {m : ℕ}
    (G : SimpleGraph (Option V)) (J U : ℝ) (x : SectorHilbert V m)
    (n : Occupation V) (hn : total n ≠ m) :
    (hamiltonian G (J : ℂ) (U : ℂ) (decodeSector x)).coeff n = 0 := by
  unfold decodeSector
  simp only [map_sum, map_smul, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  rw [hamiltonian_ket_coeff_zero G J U n k.val (by simpa [k.property] using hn), smul_zero]

/-- Full action fidelity: the concrete bounded matrix operator is the
restriction of the unchanged polynomial Hamiltonian to the exact sector. -/
theorem hamiltonian_decodeSector {m : ℕ} (G : SimpleGraph (Option V)) (J U : ℝ)
    (x : SectorHilbert V m) :
    hamiltonian G (J : ℂ) (U : ℂ) (decodeSector x) =
      decodeSector (blockOperator m G J U x) := by
  apply MvPolynomial.ext
  intro n
  by_cases hn : total n = m
  · let ns : Sector V m := ⟨n, hn⟩
    apply mul_left_cancel₀ (normFactor_nonzero n)
    rw [decodeSector_coeff_same (blockOperator m G J U x) ns]
    rw [blockOperator_apply]
    unfold decodeSector
    simp only [map_sum, map_smul, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul_apply,
      Finset.mul_sum, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [blockMatrix_entry]
    change normFactor n * (x k * _) = (normFactor n * _) * x k
    ring
  · rw [hamiltonian_decodeSector_coeff_other G J U x n hn,
      decodeSector_coeff_other _ n hn]

end AbPhLean.C143LiteralNumberSectors
