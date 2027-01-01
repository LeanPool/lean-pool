/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanPauliDerivation at exact revision
4588550ae923ba279131a14f1f2a127bb6ab2d4e.
Preserve the upstream MIT repository license notice.
-/
module

public import LeanPool.C19Pauli.TauCetiComparison
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Recover the independent finite Hilbert-space operator, rather than
only its matrix entries. The previously derived TauCeti matrix equality
and Mathlib's canonical Euclidean linear-map/adjoint constructions fix
both native spin blocks and the original norm-squared weights. -/

@[expose] public section

noncomputable section
namespace C19Pauli.MathlibHilbertComparison
open LeanDirac C19Pauli.TauCetiComparison Matrix Complex

/-- The complex two-dimensional Hilbert readout space for a native spin block. -/
abbrev Carrier := EuclideanSpace ℂ (Fin 2)

/-- Identify the native two-component readout with its Hilbert-space vector. -/
def readInput (v : UniformCell2) : Carrier := WithLp.toLp 2 v

theorem read_add (v w : UniformCell2) :
    readInput (fun j => v j + w j) = readInput v + readInput w := rfl

theorem read_sub (v w : UniformCell2) :
    readInput (fun j => v j - w j) = readInput v - readInput w := rfl

theorem read_smul (a : ℂ) (v : UniformCell2) :
    readInput (fun j => a * v j) = a • readInput v := rfl

theorem read_injective : Function.Injective readInput :=
  WithLp.toLp_injective 2

theorem read_norm_sq (v : UniformCell2) :
    ‖readInput v‖ ^ 2 = uniformCell2Density v := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin 2, ‖v j‖ ^ 2 = _
  simp only [Complex.sq_norm, uniformCell2Density]

/-- Mathlib's canonical finite-dimensional matrix-to-Hilbert operator. -/
def matrixOperator (A : Matrix (Fin 2) (Fin 2) ℂ) : Carrier →L[ℂ] Carrier :=
  A.toEuclideanLin.toContinuousLinearMap

theorem matrix_operator_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (v : UniformCell2) :
    matrixOperator A (readInput v) = readInput (A.mulVec v) := rfl

/-- The independently defined Pauli map yields a Hermitian Hilbert
operator under Mathlib's actual adjoint construction. -/
theorem independent_pauli_adjoint (u : Direction) :
    (TauCeti.pauli (coordinates u)).toEuclideanLin.adjoint =
      (TauCeti.pauli (coordinates u)).toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have h := TauCeti.isHermitian_pauli (coordinates u)
  exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A.toEuclideanLin) h

/-- The imported Pauli generator as an operator on the readout Hilbert space. -/
def spinOperator (u : Direction) : Carrier →L[ℂ] Carrier :=
  (1 / 2 : ℂ) • matrixOperator (TauCeti.pauli (coordinates u))

theorem operator_readout (u : Direction) (v : UniformCell2) :
    spinOperator u (readInput v) = readInput (block u v) := by
  change (1 / 2 : ℂ) • matrixOperator (TauCeti.pauli (coordinates u)) (readInput v) = _
  rw [matrix_operator_apply, ← read_smul, C19Pauli.TauCetiComparison.spin_readout]

theorem both_hilbert_blocks (u : Direction) (v : CubicalCell4) :
    spinOperator u (readInput (top v)) = readInput (top (along u v)) ∧
    spinOperator u (readInput (bot v)) = readInput (bot (along u v)) := by
  obtain ⟨ht, hb⟩ := along_blocks u v
  rw [ht, hb, operator_readout, operator_readout]
  exact ⟨rfl, rfl⟩

/-- The common spin filter matrix as a Hilbert-space operator. It is an
orthogonal projection under the unit-direction and sign hypotheses proved on
the corresponding matrix in `TauCetiComparison`. -/
def projectionOperator (u : Direction) (r : ℝ) : Carrier →L[ℂ] Carrier :=
  matrixOperator (projectionMatrix u r)

theorem projection_operator_readout (u : Direction) (r : ℝ) (v : UniformCell2) :
    projectionOperator u r (readInput v) = readInput (filter2 u r v) := by
  rw [projectionOperator, matrix_operator_apply]
  change readInput (importedProjection u r v) = _
  rw [projection_readout]

/-- Both native spinor blocks match the independent Hilbert-space filter. -/
theorem both_hilbert_projections (u : Direction) (r : ℝ) (v : CubicalCell4) :
    projectionOperator u r (readInput (top v)) = readInput (top (projectSpin u r v)) ∧
    projectionOperator u r (readInput (bot v)) = readInput (bot (projectSpin u r v)) := by
  obtain ⟨ht, hb⟩ := projected_blocks u r v
  rw [ht, hb, projection_operator_readout, projection_operator_readout]
  exact ⟨rfl, rfl⟩

theorem hilbert_projection_norm (u : Direction) (r : ℝ) (v : UniformCell2) :
    ‖projectionOperator u r (readInput v)‖ ^ 2 = uniformCell2Density (filter2 u r v) := by
  rw [projection_operator_readout, read_norm_sq]

/-- The original native positive-frequency weights use the exact squared
norms of the independent finite-dimensional Hilbert filter operators. -/
theorem hilbert_operator_weights (u : Direction) (r m E x y z : ℝ) (v : UniformCell2) :
    nativeWeight u r m E x y z v =
      positiveFrequencyScale m E ^ 2 * ‖projectionOperator u r (readInput v)‖ ^ 2 +
      positiveFrequencyRatio m E ^ 2 *
        ‖projectionOperator u r (readInput (positivePauliSpatial x y z v))‖ ^ 2 := by
  simp only [hilbert_projection_norm, nativeWeight]

theorem hilbert_complementary_pair (u : Direction) (v : UniformCell2) :
    projectionOperator u 1 (readInput v) + projectionOperator u (-1) (readInput v) =
      readInput v := by
  rw [projection_operator_readout, projection_operator_readout, ← read_add]
  congr 1
  funext j
  simp [filter2]
  ring

theorem hilbert_nonzero_projection_witness :
    ‖projectionOperator (axisDir 2) 1 (readInput (basis 0))‖ ^ 2 = 1 / 2 ∧
    ‖projectionOperator (axisDir 2) (-1) (readInput (basis 0))‖ ^ 2 = 1 / 2 := by
  simpa only [hilbert_projection_norm, projection_readout] using crossed_axis_witness

end C19Pauli.MathlibHilbertComparison
