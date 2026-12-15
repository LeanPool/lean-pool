/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143UncappedLadderCore
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Literal exact-total-number sectors of the accepted finite-site occupation basis.
The Hamiltonian matrices are restrictions of the accepted `hMatrix`, and all
matrix entries retain their polynomial-core interpretation through `matrix_hamiltonian`.
-/

@[expose] public section

noncomputable section
open scoped BigOperators ComplexConjugate Matrix
namespace AbPhLean.C143LiteralNumberSectors
open C143UncappedLadderCore
open C143ActualFiniteFock
open C143ActualRootAlgebra
open C143ActualFactorialMetricReversal
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Exact particle-number sector, with the original uncapped occupation labels. -/
def Sector (V : Type u) [Fintype V] (m : ℕ) :=
  {n : Occupation V // total n = m}

instance occFintype (Q : ℕ) : Fintype (Occ V Q) := by
  classical
  unfold Occ
  infer_instance

/-- The canonical inclusion of an exact sector into the accepted cutoff `m`. -/
def sectorToOcc {m : ℕ} (n : Sector V m) : Occ V m :=
  ⟨fun i => ⟨n.val i, by have h := coord_le_total i n.val; rw [n.property] at h; omega⟩,
    by simpa only [total] using n.property.le⟩

@[simp] theorem occ_sectorToOcc {m : ℕ} (n : Sector V m) :
    occ (sectorToOcc n) = n.val := by
  ext i
  rfl

theorem sectorToOcc_injective (m : ℕ) : Function.Injective (sectorToOcc (V := V) (m := m)) := by
  intro n k h
  apply Subtype.ext
  simpa using congrArg occ h

instance sectorFintype (m : ℕ) : Fintype (Sector V m) :=
  Fintype.ofInjective sectorToOcc (sectorToOcc_injective m)

/-- The exact finite total-number block of the literal accepted Hamiltonian. -/
def blockMatrix (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    Matrix (Sector V m) (Sector V m) ℂ :=
  (hMatrix m G J U).submatrix sectorToOcc sectorToOcc

/-- Entrywise fidelity: no Hamiltonian is supplied as a premise or changed. -/
theorem blockMatrix_entry (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (n k : Sector V m) :
    blockMatrix m G J U n k =
      normFactor n.val * (hamiltonian G (J : ℂ) (U : ℂ) (ket k.val)).coeff n.val := by
  unfold blockMatrix
  rw [← matrix_hamiltonian]
  simp only [Matrix.submatrix_apply, matrixQ, encodeQ, occ_sectorToOcc]

theorem hMatrix_hermitian (Q : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    (hMatrix Q G J U).IsHermitian := by
  rw [← matrix_hamiltonian]
  exact matrix_pair Q _ _ (pair_hamiltonian_real G J U)

theorem blockMatrix_hermitian (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    (blockMatrix m G J U).IsHermitian :=
  (hMatrix_hermitian m G J U).submatrix sectorToOcc

/-- Finite Hilbert sector with the normalized occupation basis. -/
abbrev SectorHilbert (V : Type u) [Fintype V] (m : ℕ) := EuclideanSpace ℂ (Sector V m)

/-- Bounded block operator, ready for a Hilbert direct sum over `m`. -/
def blockOperator (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    SectorHilbert V m →L[ℂ] SectorHilbert V m :=
  (blockMatrix m G J U).toEuclideanLin.toContinuousLinearMap

/-- Literal matrix multiplication in the unchanged occupation coordinates. -/
theorem blockOperator_apply (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ)
    (x : SectorHilbert V m) (n : Sector V m) :
    blockOperator m G J U x n = ∑ k : Sector V m, blockMatrix m G J U n k * x k := by
  change ((blockMatrix m G J U).toEuclideanLin x) n = _
  rw [Matrix.toLpLin_apply]
  rfl

theorem blockOperator_selfAdjoint (m : ℕ) (G : SimpleGraph (Option V)) (J U : ℝ) :
    IsSelfAdjoint (blockOperator m G J U) := by
  apply (LinearMap.isSelfAdjoint_toContinuousLinearMap_iff _).mpr
  rw [LinearMap.isSelfAdjoint_iff', ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact congrArg Matrix.toEuclideanLin (blockMatrix_hermitian m G J U)

end AbPhLean.C143LiteralNumberSectors
