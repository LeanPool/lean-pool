/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed upstream repository gpartin/LeanBellDerivation
at exact revision cda90ecc65f838b56667e79fb7efd92488f786a7.
Preserve the upstream copyright and MIT permission notice.
-/
module

public import LeanPool.C19Bell.Table
public import Mathlib.Algebra.Star.CHSH
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-! # Independent noncommutative target for the native joint record

This construction uses the existing normalized native one-word coefficients,
not an assumed singlet input. The native analyzer axes determine the two Pauli
matrices. Their tensor lifts are an actual Mathlib CHSH tuple, and their
matrix expectation is proved equal to the existing four-channel native
contrast. This supplies the independent operator interpretation of the
prepared joint readout, not a loophole-free physical Bell experiment.
-/

@[expose] public noncomputable section
namespace C19Bell.FixedPair
open LeanDirac (UniformCell2 CubicalCell8)
open C19Born.Angles C19Pauli
open OneWord (unit Coeff)
open scoped ComplexConjugate Matrix MatrixOrder ComplexOrder Kronecker

/-- The pair of two-component spin indices of the actual joint readout. -/
abbrev JointIndex := Fin 2 × Fin 2
/-- The complex matrix algebra acting on the paired native spin readout. -/
abbrev JointMatrix := Matrix JointIndex JointIndex ℂ

/-- Analyzer matrix determined by the native Bloch-axis readout. -/
def analyzerMatrix (a : Direction) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![a.x, a.y, a.z]

/-- Lift the native analyzer to either tensor index, fixing the other. -/
def leftMatrix (a : Direction) : JointMatrix :=
  analyzerMatrix a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

/-- Lift the native analyzer to the right tensor index. -/
def rightMatrix (a : Direction) : JointMatrix :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ analyzerMatrix a

/-- The tensor product of the two native analyzer matrices. -/
def tensorMatrix (a b : Direction) : JointMatrix :=
  analyzerMatrix a ⊗ₖ analyzerMatrix b

private theorem analyzerMatrix_star (a : Direction) :
    star (analyzerMatrix a) = analyzerMatrix a :=
  TauCeti.isHermitian_pauli _

private theorem analyzerMatrix_sq (a : Direction) (ha : a.dot a = 1) :
    analyzerMatrix a ^ 2 = 1 := by
  have hd : ![a.x, a.y, a.z] ⬝ᵥ ![a.x, a.y, a.z] = 1 := by
    simpa [Direction.dot, dotProduct, Fin.sum_univ_three] using ha
  rw [pow_two, analyzerMatrix, TauCeti.pauli_mul_self, hd]
  simp

/-- Both locally lifted observables are self-adjoint. -/
theorem leftMatrix_star (a : Direction) : star (leftMatrix a) = leftMatrix a := by
  change (analyzerMatrix a ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact congrArg (fun X => X ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) (analyzerMatrix_star a)

theorem rightMatrix_star (a : Direction) : star (rightMatrix a) = rightMatrix a := by
  change ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ analyzerMatrix a)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  exact congrArg (fun X => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ X) (analyzerMatrix_star a)

/-- Unit native Bloch axes give involutions required by the CHSH tuple. -/
theorem leftMatrix_sq (a : Direction) (ha : a.dot a = 1) : leftMatrix a ^ 2 = 1 := by
  rw [pow_two, leftMatrix, ← Matrix.mul_kronecker_mul, mul_one, ← pow_two,
    analyzerMatrix_sq a ha, Matrix.one_kronecker_one]

theorem rightMatrix_sq (a : Direction) (ha : a.dot a = 1) : rightMatrix a ^ 2 = 1 := by
  rw [pow_two, rightMatrix, ← Matrix.mul_kronecker_mul, one_mul, ← pow_two,
    analyzerMatrix_sq a ha, Matrix.one_kronecker_one]

/-- The two local actions commute by the imported tensor multiplication rule. -/
theorem left_rightMatrix_mul (a b : Direction) :
    leftMatrix a * rightMatrix b = tensorMatrix a b := by
  rw [leftMatrix, rightMatrix, ← Matrix.mul_kronecker_mul, mul_one, one_mul, tensorMatrix]

theorem right_leftMatrix_mul (a b : Direction) :
    rightMatrix b * leftMatrix a = tensorMatrix a b := by
  rw [leftMatrix, rightMatrix, ← Matrix.mul_kronecker_mul, one_mul, mul_one, tensorMatrix]

theorem localMatrices_commute (a b : Direction) :
    leftMatrix a * rightMatrix b = rightMatrix b * leftMatrix a :=
  (left_rightMatrix_mul a b).trans (right_leftMatrix_mul a b).symm

/-- The actual four native spinor directions now instantiate Mathlib's
noncommutative CHSH tuple over the ordered star ring of complex matrices. -/
theorem native_joint_CHSHTuple (u v : Bool → UniformCell2)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    IsCHSHTuple (leftMatrix (axis (u false))) (leftMatrix (axis (u true)))
      (rightMatrix (axis (v false))) (rightMatrix (axis (v true))) where
  A₀_inv := leftMatrix_sq _ (axis_unit_of_input (hu false))
  A₁_inv := leftMatrix_sq _ (axis_unit_of_input (hu true))
  B₀_inv := rightMatrix_sq _ (axis_unit_of_input (hv false))
  B₁_inv := rightMatrix_sq _ (axis_unit_of_input (hv true))
  A₀_sa := leftMatrix_star _
  A₁_sa := leftMatrix_star _
  B₀_sa := rightMatrix_star _
  B₁_sa := rightMatrix_star _
  A₀B₀_commutes := localMatrices_commute _ _
  A₀B₁_commutes := localMatrices_commute _ _
  A₁B₀_commutes := localMatrices_commute _ _
  A₁B₁_commutes := localMatrices_commute _ _

/-- Coefficients of the actual normalized native two-index record. -/
def nativeVector (W : CubicalCell8) : JointIndex → ℂ :=
  fun i => unit W i.1 i.2

/-- The real matrix expectation in the actual native joint-readout coefficients. -/
def expectation (W : CubicalCell8) (M : JointMatrix) : ℝ :=
  (star (nativeVector W) ⬝ᵥ (M *ᵥ nativeVector W)).re

/-- The native normalization and antisymmetric entries give unit norm
without adding any measurement postulate. -/
theorem nativeVector_norm (W : CubicalCell8) (nz : W 6 ≠ 0) :
    ∑ i, Complex.normSq (nativeVector W i) = 1 := by
  obtain ⟨s,p⟩ := normalized nz
  obtain ⟨h00,h11,_,h10⟩ := s
  norm_num [nativeVector, Fintype.sum_prod_type, Fin.sum_univ_two, h00, h11, h10, p]

/-- The actual matrix expectation of the native record equals the previously
derived signed Bloch-dot correlation. This is the key transport identity,
not a postulated identification of two tables. -/
theorem native_expectation_tensor (W : CubicalCell8) (nz : W 6 ≠ 0)
    (a b : Direction) :
    expectation W (tensorMatrix a b) = -(a.dot b) := by
  obtain ⟨s,p⟩ := normalized nz
  obtain ⟨h00,h11,_,h10⟩ := s
  have hp : (unit W 0 1).re * (unit W 0 1).re +
      (unit W 0 1).im * (unit W 0 1).im = 1/2 := by
    simpa only [Complex.normSq_apply] using p
  unfold expectation nativeVector tensorMatrix
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    analyzerMatrix, TauCeti.pauli_apply, h00,h11,h10, Direction.dot, Complex.mul_re, Complex.mul_im]
  linear_combination (-2*(a.x*b.x+a.y*b.y+a.z*b.z))*hp

/-- Both sides of the equality use native readouts: axes from nonzero
native inputs, amplitudes from the existing normalized one-word record. -/
theorem native_expectation_corr (W : CubicalCell8) (nz : W 6 ≠ 0)
    {u v : UniformCell2} (hu : u ≠ 0) (hv : v ≠ 0) :
    expectation W (leftMatrix (axis u) * rightMatrix (axis v)) =
      corr (unit W) u v := by
  rw [left_rightMatrix_mul, native_expectation_tensor W nz,
    correlation nz hu hv]

/-- The independent matrix inequality applies to the exact tuple determined
by the native axes; the result is an operator-order bound, strictly stronger
than merely matching the four displayed scalar values. -/
theorem native_joint_mathlib_operator_bound (u v : Bool → UniformCell2)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    leftMatrix (axis (u false)) * rightMatrix (axis (v false)) +
      leftMatrix (axis (u false)) * rightMatrix (axis (v true)) +
      leftMatrix (axis (u true)) * rightMatrix (axis (v false)) -
      leftMatrix (axis (u true)) * rightMatrix (axis (v true)) ≤
      Real.sqrt 2 ^ 3 • (1 : JointMatrix) :=
  tsirelson_inequality _ _ _ _ (native_joint_CHSHTuple u v hu hv)

/-- Matrix expectations preserve sums and differences with the same native
word held fixed. -/
theorem expectation_add (W : CubicalCell8) (M N : JointMatrix) :
    expectation W (M+N) = expectation W M + expectation W N := by
  simp [expectation, Matrix.add_mulVec, dotProduct_add]

theorem expectation_sub (W : CubicalCell8) (M N : JointMatrix) :
    expectation W (M-N) = expectation W M - expectation W N := by
  simp [expectation, Matrix.sub_mulVec, dotProduct_sub]

/-- Positive semidefinite order is the independently defined matrix order,
and the normalized native vector defines a positive expectation on it. -/
theorem expectation_mono (W : CubicalCell8) {M N : JointMatrix} (h : M ≤ N) :
    expectation W M ≤ expectation W N := by
  have hps : (N-M).PosSemidef := h
  have hp := Matrix.PosSemidef.re_dotProduct_nonneg hps (nativeVector W)
  change 0 ≤ expectation W (N-M) at hp
  rw [expectation_sub] at hp
  linarith

theorem expectation_one (W : CubicalCell8) (nz : W 6 ≠ 0) :
    expectation W 1 = 1 := by
  unfold expectation
  rw [Matrix.one_mulVec]
  have hs := nativeVector_norm W nz
  change Complex.reCLM (∑ i, star (nativeVector W i) * nativeVector W i) = 1
  rw [← hs, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re, Complex.normSq_apply]

theorem expectation_smul (W : CubicalCell8) (r : ℝ) (M : JointMatrix) :
    expectation W (r • M) = r * expectation W M := by
  unfold expectation
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp [Complex.real_smul, Complex.mul_re]

/-- Transport the externally checked Tsirelson operator inequality through
the native expectation, which has already been identified with each native
four-channel correlation. This is the upper bound for the actual same-word
table, complementary to the native absolute-value and optimality proof. -/
theorem native_joint_mathlib_score_bound {W : CubicalCell8} (nz : W 6 ≠ 0)
    (u v : Bool → UniformCell2) (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    score (table (unit W) u v) ≤ 2 * Real.sqrt 2 := by
  have h := expectation_mono W (native_joint_mathlib_operator_bound u v hu hv)
  rw [expectation_sub, expectation_add, expectation_add, expectation_smul,
    expectation_one W nz, mul_one] at h
  rw [native_expectation_corr W nz (hu false) (hv false),
    native_expectation_corr W nz (hu false) (hv true),
    native_expectation_corr W nz (hu true) (hv false),
    native_expectation_corr W nz (hu true) (hv true)] at h
  unfold table score
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith only [h, Real.sqrt_nonneg 2, congrArg (fun x : ℝ => x * Real.sqrt 2) hs]

end C19Bell.FixedPair
