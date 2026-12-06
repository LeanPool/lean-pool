/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113DirichletKernel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-! DRE20 BR12 §5: actual strict-KMS symmetry and a generic finite-dimensional
spectral route from a second faithful dissipativity metric. No positivity of
the physical KMS Dirichlet matrix is assumed or claimed by the first theorem. -/

@[expose] public section

open Matrix WithLp Unitary
open scoped MatrixOrder ComplexOrder
namespace C113

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The KMS sesquilinear pairing in the source's M=sqrt(ρ) convention. -/
noncomputable def kmsPairing (M X Y : Matrix n n ℂ) : ℂ :=
  Matrix.trace (Xᴴ * gamma M Y)

omit [DecidableEq n] in
/-- Actual generator KMS symmetry, derived from its verified modular
intertwining and trace-Hilbert-Schmidt adjoint rather than postulated. -/
theorem generatorAdjoint_kms_symmetric {M B : Matrix n n ℂ}
    (hM : M.IsHermitian) (hB : B.IsHermitian) (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L))
    (X Y : Matrix n n ℂ) :
    kmsPairing M Y (generatorAdjoint B L X) =
      kmsPairing M (generatorAdjoint B L Y) X := by
  unfold kmsPairing
  have h := generator_hilbertSchmidt hB L (gamma M X) Y
  rw [generator_kms hM hB L hL hSyl X] at h
  exact h

omit [DecidableEq n] in
/-- Actual strict-stationary GKSL dissipativity in the faithful GNS
metric. Combined with KMS symmetry, this supplies the second metric in the
spectral-transfer theorem, without assuming KMS Dirichlet positivity. -/
theorem generatorAdjoint_gns_dissipative {B ρ : Matrix n n ℂ}
    (hB : B.IsHermitian) (hρ : ρ.PosDef) (L : k → Matrix n n ℂ)
    (hstat : generator B L ρ = 0) (X : Matrix n n ℂ) :
    (Matrix.trace (ρ * (Xᴴ * generatorAdjoint B L X))).re ≤ 0 := by
  let G := generatorAdjoint B L X
  let z := Matrix.trace (ρ * (Xᴴ * G))
  have hstar : star z = Matrix.trace (ρ * (Gᴴ * X)) := by
    dsimp [z]
    change star (Matrix.trace (ρ * (Xᴴ * G))) = _
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.isHermitian.eq]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle Gᴴ X ρ
  have hc := stationary_gns_carre hB L hstat X
  change Matrix.trace (ρ * (Gᴴ * X)) + z =
    -(∑ a, Matrix.trace (ρ *
      ((L a * X - X * L a)ᴴ * (L a * X - X * L a)))) at hc
  rw [← hstar] at hc
  have hnon : 0 ≤ ∑ a, Matrix.trace (ρ *
      ((L a * X - X * L a)ᴴ * (L a * X - X * L a))) := by
    apply Finset.sum_nonneg
    intro a _
    exact faithful_trace_gram_nonneg hρ _
  have hnonre := (Complex.nonneg_iff.mp hnon).1
  have hre := congrArg Complex.re hc
  simp only [Complex.add_re, Complex.neg_re] at hre
  dsimp [z] at hre ⊢
  linarith

/-- Spectral transfer: a Hermitian operator dissipative in any faithful
positive metric cannot have a positive eigenvalue. This is the generic
finite-dimensional step needed to turn actual GNS dissipativity into KMS
Dirichlet positivity once the KMS coordinate matrix is bound. -/
theorem hermitian_eigenvalues_nonpos_of_weighted_dissipative
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℂ} (hH : H.IsHermitian) (hP : P.PosDef)
    (hdiss : ∀ v : ι → ℂ,
      (star v ⬝ᵥ (P *ᵥ (H *ᵥ v))).re ≤ 0) (i : ι) :
    hH.eigenvalues i ≤ 0 := by
  let v : ι → ℂ := ⇑(hH.eigenvectorBasis i)
  have hv : v ≠ 0 := (ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
  have hq := hP.dotProduct_mulVec_pos hv
  have hqre : 0 < (star v ⬝ᵥ (P *ᵥ v)).re := (Complex.pos_iff.mp hq).1
  have hqim : (star v ⬝ᵥ (P *ᵥ v)).im = 0 := (Complex.pos_iff.mp hq).2.symm
  have heig : H *ᵥ v = (hH.eigenvalues i) • v := hH.mulVec_eigenvectorBasis i
  have heq : (star v ⬝ᵥ (P *ᵥ (H *ᵥ v))).re =
      hH.eigenvalues i * (star v ⬝ᵥ (P *ᵥ v)).re := by
    rw [heig]
    simp [Matrix.mulVec_smul, dotProduct_smul, Complex.mul_re, hqim]
  have hd := hdiss v
  rw [heq] at hd
  by_contra hn
  have hpos : 0 < hH.eigenvalues i := lt_of_not_ge hn
  have hprod := mul_pos hpos hqre
  linarith

/-- The KMS-coordinate Dirichlet matrix is positive semidefinite once its
Hermitian symmetry and faithful weighted dissipativity are established. -/
theorem neg_posSemidef_of_hermitian_weighted_dissipative
    {ι : Type*} [Fintype ι]
    {H P : Matrix ι ι ℂ} (hH : H.IsHermitian) (hP : P.PosDef)
    (hdiss : ∀ v : ι → ℂ,
      (star v ⬝ᵥ (P *ᵥ (H *ᵥ v))).re ≤ 0) : (-H).PosSemidef := by
  classical
  have hvals : ∀ i, hH.eigenvalues i ≤ 0 :=
    hermitian_eigenvalues_nonpos_of_weighted_dissipative hH hP hdiss
  have hdiag : (diagonal (-(Complex.ofReal ∘ hH.eigenvalues))).PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    simpa using (Complex.zero_le_real.mpr (neg_nonneg.mpr (hvals i)))
  rw [hH.spectral_theorem, conjStarAlgAut_apply]
  have hconj : ((hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (-(Complex.ofReal ∘ hH.eigenvalues)) *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ)).PosSemidef :=
    isUnit_coe.posSemidef_star_right_conjugate_iff.mpr hdiag
  have hnegdiag : diagonal (-(Complex.ofReal ∘ hH.eigenvalues)) =
      -(diagonal (Complex.ofReal ∘ hH.eigenvalues)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hnegdiag] at hconj
  have hcast : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ) =
      (Complex.ofReal ∘ hH.eigenvalues) := by
    funext i
    rfl
  rw [hcast]
  simpa only [mul_neg, neg_mul, mul_assoc] using hconj


end C113
