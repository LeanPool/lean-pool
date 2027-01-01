/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanPauliDerivation at exact revision
4588550ae923ba279131a14f1f2a127bb6ab2d4e.
The upstream repository is MIT-licensed; preserve its existing notice.
-/
module

public import LeanPool.C19Pauli.Native
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-! The native cubical spin direction is expressed in the independent Pauli
matrix coordinates by an orientation-preserving rotation. The matrix below
is read from the native block on its basis inputs, not postulated as a Pauli
matrix. Both spinor blocks and their filter-operator densities are compared. -/

@[expose] public section

noncomputable section
namespace C19Pauli.TauCetiComparison
open LeanDirac Complex Matrix

/-- Coordinates of the cube's actual generator convention. -/
def coordinates (u : Direction) : Fin 3 → ℝ := ![u.z, u.y, -u.x]

/-- The native two-component spin generator along the selected direction. -/
def nativeGenerator (u : Direction) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => 2 * block u (basis j) i

theorem generator_eq (u : Direction) :
    nativeGenerator u = TauCeti.pauli (coordinates u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [nativeGenerator, basis, block, TauCeti.pauli_apply, coordinates] <;> ring

theorem coordinates_dot (u v : Direction) :
    coordinates u ⬝ᵥ coordinates v = u.dot v := by
  simp [coordinates, Direction.dot, dotProduct, Fin.sum_univ_three]
  ring

theorem coordinates_cross (u v : Direction) :
    coordinates u ⨯₃ coordinates v = coordinates (u.cross v) := by
  funext i
  fin_cases i <;> simp [coordinates, Direction.cross, cross_apply] <;> ring

/-- The actual input-to-output spin readout, including the half-spin scale. -/
theorem spin_readout (u : Direction) (v : UniformCell2) :
    (fun j => (1 / 2 : ℂ) * (TauCeti.pauli (coordinates u)).mulVec v j) =
      block u v := by
  funext i
  fin_cases i <;>
    simp [TauCeti.pauli_apply, coordinates, block, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem both_native_blocks (u : Direction) (z : CubicalCell4) :
    top (along u z) = (fun j => (1 / 2 : ℂ) *
      (TauCeti.pauli (coordinates u)).mulVec (top z) j) ∧
    bot (along u z) = (fun j => (1 / 2 : ℂ) *
      (TauCeti.pauli (coordinates u)).mulVec (bot z) j) := by
  obtain ⟨ht, hb⟩ := along_blocks u z
  rw [spin_readout, spin_readout]
  exact ⟨ht, hb⟩

/-- The native generator's multiplication is the imported algebra in the
actual cubical coordinates, not just a matrix with the same eigenvalues. -/
theorem native_product (u v : Direction) :
    nativeGenerator u * nativeGenerator v =
      (u.dot v : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + I • nativeGenerator (u.cross v) := by
  rw [generator_eq u, generator_eq v, generator_eq (u.cross v),
    TauCeti.pauli_mul_pauli, coordinates_dot, coordinates_cross]

theorem native_commutator (u v : Direction) :
    nativeGenerator u * nativeGenerator v - nativeGenerator v * nativeGenerator u =
      (2 * I) • nativeGenerator (u.cross v) := by
  rw [generator_eq u, generator_eq v, generator_eq (u.cross v),
    TauCeti.pauli_mul_sub_mul_pauli, coordinates_cross]

theorem native_determinant (u : Direction) :
    (nativeGenerator u).det = -((u.dot u : ℝ) : ℂ) := by
  rw [generator_eq, TauCeti.det_pauli, coordinates_dot]

/-- The native basis spans precisely the independent traceless Hermitian
matrix space. This follows from the imported Pauli range theorem and the
explicit inverse of the native rotation. -/
theorem native_range (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ u : Direction, nativeGenerator u = A) ↔ A.IsHermitian ∧ A.trace = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [generator_eq]
    exact ⟨TauCeti.isHermitian_pauli _, TauCeti.trace_pauli _⟩
  · intro h
    obtain ⟨x, hx⟩ := TauCeti.exists_pauli_eq_iff.mpr h
    let u : Direction := ⟨-x 2, x 1, x 0⟩
    have hu : coordinates u = x := by
      funext i
      fin_cases i <;> simp [coordinates, u]
    exact ⟨u, by rw [generator_eq, hu, hx]⟩

/-- The shared independent matrix filter. It is an orthogonal projection only
under the unit-direction and sign hypotheses proved below. -/
def projectionMatrix (u : Direction) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1 + (r : ℂ) • ((1 / 2 : ℂ) • TauCeti.pauli (coordinates u))

/-- The independent filter matrix is Hermitian for every real direction parameter. -/
theorem projection_matrix_is_hermitian (u : Direction) (r : ℝ) :
    (projectionMatrix u r).IsHermitian := by
  rw [projectionMatrix]
  apply IsHermitian.add
  · apply IsHermitian.smul (isHermitian_one)
    simp
  · simpa [smul_smul] using
      (TauCeti.isHermitian_pauli (coordinates u)).smul
        (show IsSelfAdjoint ((r : ℂ) * (1 / 2 : ℂ)) by
          simp [IsSelfAdjoint])

/-- A unit direction with sign parameter `1` or `-1` makes the filter matrix idempotent. -/
theorem projection_matrix_mul_self (u : Direction) (r : ℝ)
    (hu : u.dot u = 1) (hr : r = 1 ∨ r = -1) :
    projectionMatrix u r * projectionMatrix u r = projectionMatrix u r := by
  have hdot : coordinates u ⬝ᵥ coordinates u = 1 := by
    rw [coordinates_dot]
    exact hu
  have hp := TauCeti.pauli_mul_self (coordinates u)
  rw [projectionMatrix]
  rcases hr with rfl | rfl
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, one_mul, mul_one, hp, hdot, Complex.ofReal_one, one_smul]
    module
  · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, one_mul, mul_one, hp, hdot, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul]
    module

/-- Independent spectral filter applied to the full native input. -/
def importedProjection (u : Direction) (r : ℝ) (v : UniformCell2) : UniformCell2 :=
  (projectionMatrix u r).mulVec v

theorem projection_readout (u : Direction) (r : ℝ) (v : UniformCell2) :
    importedProjection u r v = filter2 u r v := by
  rw [importedProjection, projectionMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  change (1 / 2 : ℂ) • v + (r : ℂ) • (fun j => (1 / 2 : ℂ) *
    (TauCeti.pauli (coordinates u)).mulVec v j) = filter2 u r v
  rw [spin_readout]
  rfl

/-- Both native spinor blocks match the independent filter operator. -/
theorem both_native_projections (u : Direction) (r : ℝ) (z : CubicalCell4) :
    top (projectSpin u r z) = importedProjection u r (top z) ∧
    bot (projectSpin u r z) = importedProjection u r (bot z) := by
  rw [projection_readout, projection_readout]
  exact projected_blocks u r z

theorem projected_weight (u : Direction) (r m E x y z : ℝ) (v : UniformCell2) :
    nativeWeight u r m E x y z v =
      positiveFrequencyScale m E ^ 2 * uniformCell2Density (importedProjection u r v) +
      positiveFrequencyRatio m E ^ 2 *
        uniformCell2Density (importedProjection u r (positivePauliSpatial x y z v)) := by
  rw [projection_readout, projection_readout]
  rfl

/-- Both weights genuinely occur on a crossed-axis basis input. -/
theorem crossed_axis_witness :
    uniformCell2Density (importedProjection (axisDir 2) 1 (basis 0)) = 1 / 2 ∧
    uniformCell2Density (importedProjection (axisDir 2) (-1) (basis 0)) = 1 / 2 := by
  rw [projection_readout, projection_readout]
  constructor <;>
    norm_num [uniformCell2Density, Fin.sum_univ_two, filter2, axisDir, block,
      basis, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]

end C19Pauli.TauCetiComparison
