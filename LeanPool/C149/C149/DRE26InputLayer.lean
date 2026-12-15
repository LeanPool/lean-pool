/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26PhysicalCoordinates

/-! Source DRE26 equation (10), using x = log(M / epsilon).
The integrand is the actual inclusive input spectral-cutoff mass. The reference
is faithful, the comparison may be singular, and the helper ceiling need not
be attained. This does not assert the output layer or source equation (12). -/

@[expose] public section



noncomputable section
open Matrix Unitary MeasureTheory Set C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26InputLayer
open C003B.PositiveTrace C149.ProfileIntegral C149.InverseDualLayer

variable {a b : Type*} [Fintype a] [Fintype b]
  [DecidableEq a] [DecidableEq b]

/-- The actual inclusive low-spectral mass, with no chosen eigenbasis in its
public definition. -/
def inputCutoffMass {S : Matrix a a ℂ} (hS : S.IsHermitian)
    (C : Matrix a a ℂ) (eps : ℝ) : ℝ :=
  rTr (C * C149.SpectralGap.lowSpectralProjection hS eps)

/-- The inclusive input cutoff mass at the logarithmic threshold `M * exp (-x)`. -/
def inputLayer {S : Matrix a a ℂ} (hS : S.IsHermitian)
    (C : Matrix a a ℂ) (M x : ℝ) : ℝ :=
  inputCutoffMass hS C (M * Real.exp (-x))

lemma crossEntropy_reindex (e : a ≃ b)
    {S : Matrix a a ℂ} (hS : S.IsHermitian) (C : Matrix a a ℂ) :
    matrixCrossEntropy (Matrix.reindex e e S) (Matrix.reindex e e C) =
      matrixCrossEntropy S C := by
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  unfold matrixCrossEntropy
  rw [C149.DRE26SpectralTransport.cfc_reindex e Real.log hS]
  change -rTr (ψ C * ψ (cfc Real.log S)) = _
  rw [← map_mul]
  change -rTr (Matrix.reindex e e (C * cfc Real.log S)) = _
  rw [C149.DRE26SpectralTransport.rTr_reindex]

lemma inputCutoffMass_reindex (e : a ≃ b)
    {S : Matrix a a ℂ} (hS : S.IsHermitian)
    (hSf : (Matrix.reindex e e S).IsHermitian) (C : Matrix a a ℂ) (eps : ℝ) :
    inputCutoffMass hSf (Matrix.reindex e e C) eps =
      inputCutoffMass hS C eps := by
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  unfold inputCutoffMass
  rw [C149.DRE26SpectralTransport.lowProjection_reindex e hS eps]
  change rTr (ψ C * ψ (C149.SpectralGap.lowSpectralProjection hS eps)) = _
  rw [← map_mul]
  exact C149.DRE26SpectralTransport.rTr_reindex e _

variable {n : ℕ}

/-- Any paired diagonalization turns the actual CFC logarithm into that same
paired spectral logarithm. In particular, eigenvalues are never sorted apart
from the eigenvector columns. -/
lemma log_eq_paired
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ) :
    cfc Real.log S = (E : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => (Real.log (lam i) : ℂ)) * (E : Matrix _ _ ℂ)ᴴ := by
  rw [hdiag]
  change cfc Real.log (conjStarAlgAut ℂ _ E (realDiagonal lam)) = _
  rw [cfc_unitary_conjugate Real.log E (realDiagonal_isHermitian lam),
    cfc_realDiagonal, conjStarAlgAut_apply]
  rfl

/-- A matrix ceiling bounds every diagonal value in its paired spectral
coordinates. This needs neither a comparison-state floor nor simple spectrum. -/
lemma paired_ceiling
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (lam : Fin (n + 1) → ℝ)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ)
    (M : ℝ) (hceil : S ≤ M • (1 : Matrix _ _ ℂ)) :
    ∀ i, lam i ≤ M := by
  have hp := (Matrix.le_iff.mp hceil).conjTranspose_mul_mul_same
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  have hE : (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ᴴ *
      (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
    simpa only [star_eq_conjTranspose] using (Unitary.coe_star_mul_self E)
  have heq : (E : Matrix _ _ ℂ)ᴴ * (M • (1 : Matrix _ _ ℂ) - S) *
      (E : Matrix _ _ ℂ) = M • (1 : Matrix _ _ ℂ) - realDiagonal lam := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, hE]
    rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
  rw [heq] at hp
  intro i
  have hi := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := i))).1
  simpa [realDiagonal, Complex.real_smul] using hi

/-- Exact faithful input layer in one supplied paired spectral coordinate.
The comparison is allowed to be singular. The spectral ceiling may exceed the
largest reference eigenvalue, as in source equation (10). -/
theorem paired_input_layer
    (S C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hS : S.IsHermitian)
    (hC : C.PosSemidef) (hCTr : rTr C = 1)
    (lam : Fin (n + 1) → ℝ) (hlam : ∀ i, 0 < lam i)
    (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ)
    (M : ℝ) (hM : 0 < M) (hceil : ∀ i, lam i ≤ M) :
    (∀ eps : ℝ, inputCutoffMass hS C eps = unitaryCutoffMass lam E C eps) ∧
    IntegrableOn (inputLayer hS C M) (Ici (0 : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ inputLayer hS C M x ∧ inputLayer hS C M x ≤ 1) ∧
    matrixCrossEntropy S C = -Real.log M +
      (∫ x in Ici (0 : ℝ), inputLayer hS C M x) := by
  have hcut (eps : ℝ) : inputCutoffMass hS C eps =
      unitaryCutoffMass lam E C eps := by
    unfold inputCutoffMass unitaryCutoffMass
    rw [C149.DRE26SpectralTransport.lowProjection_eq_orderedCutoff S hS lam E hdiag eps]
  have hweighted : inputLayer hS C M =
      weightedLowProfile (fun i => lam i / M) (unitaryWeights E C) := by
    funext x
    exact (hcut (M * Real.exp (-x))).trans
      (unitaryCutoffMass_eq_weighted lam E C M hM x)
  have hp : ∀ i, 0 < lam i / M := fun i => div_pos (hlam i) hM
  have hp1 : ∀ i, lam i / M ≤ 1 := fun i => (div_le_one hM).mpr (hceil i)
  refine ⟨hcut, ?_, ?_, ?_⟩
  · rw [hweighted]
    exact weightedLowProfile_integrableOn _ _ hp hp1
  · intro x
    rw [hweighted]
    exact weightedLowProfile_zero_one _ _ (unitaryWeights_nonneg E C hC)
      (unitaryWeights_sum E C hCTr) x
  · have hl := unitary_layer_identity lam hlam E C hCTr M hM hceil
    have hfun : (fun x => unitaryCutoffMass lam E C (M * Real.exp (-x))) =
        inputLayer hS C M := by
      funext x
      exact (hcut (M * Real.exp (-x))).symm
    rw [hfun] at hl
    rw [matrixCrossEntropy, log_eq_paired S lam E hdiag]
    exact hl.symm

variable {k : Type*} [Fintype k] [DecidableEq k]

omit [Fintype k] in
/-- Positivity of the second helper block and the actual helper ceiling imply
the full two-block reference ceiling. -/
lemma physical_reference_ceiling [Finite k]
    (A B τ : Matrix k k ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = τ) (M : ℝ) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    C149.PhysicalHS.reference A B ≤
      M • (1 : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ) := by
  have hAt : A ≤ τ := by rw [← hsum]; exact le_add_of_nonneg_right hB.nonneg
  have hBt : B ≤ τ := by rw [← hsum]; exact le_add_of_nonneg_left hA.nonneg
  have hr := C149.PhysicalHS.reference_order (hAt.trans hhi) (hBt.trans hhi)
  have heq : C149.PhysicalHS.reference (M • (1 : Matrix k k ℂ)) (M • 1) =
      M • (1 : Matrix (C149.PhysicalHS.Q k) (C149.PhysicalHS.Q k) ℂ) := by
    ext i j
    cases i <;> cases j <;> simp [C149.PhysicalHS.reference, Matrix.one_apply]
  exact heq ▸ hr

/-- Physical DRE26 input layer (10) for a faithful reference and arbitrary PSD
comparison blocks sharing one trace-one helper. The supplied finite reindex is
only a coordinate choice. One positive ascending paired coordinate is constructed
and used for all thresholds. No reference spectral floor or comparison faithfulness
is an extra premise. The integral uses x=log(M/epsilon). -/
theorem physical_input_layer_in_coordinates
    (A B C₀ C₁ τ : Matrix k k ℂ)
    (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hsumS : A + B = τ) (hsumC : C₀ + C₁ = τ)
    (hτTr : rTr τ = 1)
    (M : ℝ) (hM : 0 < M) (hhi : τ ≤ M • (1 : Matrix k k ℂ))
    (e : C149.PhysicalHS.Q k ≃ Fin (n + 1)) :
    let S := C149.PhysicalHS.reference A B
    let C := C149.PhysicalHS.reference C₀ C₁
    let hS := (C149.PhysicalHS.reference_posDef hA hB).isHermitian
    ∃ lam : Fin (n + 1) → ℝ,
      ∃ E : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
        (∀ i, 0 < lam i) ∧ Monotone lam ∧ (∀ i, lam i ≤ M) ∧
        Matrix.reindex e e S =
          (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ ∧
        (∀ eps : ℝ, inputCutoffMass hS C eps =
          unitaryCutoffMass lam E (Matrix.reindex e e C) eps) ∧
        IntegrableOn (inputLayer hS C M) (Ici (0 : ℝ)) ∧
        (∀ x : ℝ, 0 ≤ inputLayer hS C M x ∧ inputLayer hS C M x ≤ 1) ∧
        matrixCrossEntropy S C = -Real.log M +
          (∫ x in Ici (0 : ℝ), inputLayer hS C M x) := by
  intro S C hS
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hSf : (Matrix.reindex e e S).PosDef :=
    (C149.PhysicalHS.reference_posDef hA hB).submatrix e.symm.injective
  have hCf : (Matrix.reindex e e C).PosSemidef :=
    (C149.PhysicalHS.reference_posSemidef hC₀ hC₁).submatrix e.symm
  have hCTr : rTr C = 1 := by
    change (Matrix.trace (C149.PhysicalHS.reference C₀ C₁)).re = 1
    rw [C149.PhysicalHS.reference, C149.PhysicalHS.trace_fromBlocks, ← Matrix.trace_add, hsumC]
    exact hτTr
  have hCfTr : rTr (Matrix.reindex e e C) = 1 := by
    rw [C149.DRE26SpectralTransport.rTr_reindex e C]
    exact hCTr
  obtain ⟨lam, E, hlam, hmono, hdiag⟩ :=
    C149.DRE26PhysicalCoordinates.exists_positive_ascending_diagonalization
      (Matrix.reindex e e S) hSf
  have hSceil : S ≤ M • (1 : Matrix _ _ ℂ) :=
    physical_reference_ceiling A B τ hA.posSemidef hB.posSemidef hsumS M hhi
  have hSfceil : Matrix.reindex e e S ≤ M • (1 : Matrix _ _ ℂ) := by
    apply Matrix.le_iff.mpr
    have hp := (Matrix.le_iff.mp hSceil).submatrix e.symm
    convert hp using 1
    ext i j
    simp [Matrix.reindex_apply, Matrix.one_apply, Matrix.submatrix_apply]
  have hceil := paired_ceiling (Matrix.reindex e e S) lam E hdiag M hSfceil
  obtain ⟨hcut, hInt, hRange, hLayer⟩ := paired_input_layer
    (Matrix.reindex e e S) (Matrix.reindex e e C) hSf.isHermitian hCf hCfTr
    lam hlam E hdiag M hM hceil
  have hpoint (eps : ℝ) : inputCutoffMass hS C eps =
      inputCutoffMass hSf.isHermitian (Matrix.reindex e e C) eps :=
    (inputCutoffMass_reindex e hS hSf.isHermitian C eps).symm
  have hfun : inputLayer hS C M =
      inputLayer hSf.isHermitian (Matrix.reindex e e C) M := by
    funext x
    exact hpoint (M * Real.exp (-x))
  refine ⟨lam, E, hlam, hmono, hceil, hdiag, ?_, ?_, ?_, ?_⟩
  · intro eps
    exact (hpoint eps).trans (hcut eps)
  · rw [hfun]; exact hInt
  · rw [hfun]; exact hRange
  · rw [← crossEntropy_reindex e hS C, hfun]
    exact hLayer

/-- Source equation (10) on every finite nonempty helper index. No coordinate
choice is a public premise, and the integrand remains the actual physical
cutoff f_epsilon = Tr(C P_epsilon). The reference has no added uniform floor;
its stated faithfulness supplies only its own finite positive spectrum. -/
theorem physical_input_layer [Nonempty k]
    (A B C₀ C₁ τ : Matrix k k ℂ)
    (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hsumS : A + B = τ) (hsumC : C₀ + C₁ = τ)
    (hτTr : rTr τ = 1)
    (M : ℝ) (hM : 0 < M) (hhi : τ ≤ M • (1 : Matrix k k ℂ)) :
    let S := C149.PhysicalHS.reference A B
    let C := C149.PhysicalHS.reference C₀ C₁
    let hS := (C149.PhysicalHS.reference_posDef hA hB).isHermitian
    IntegrableOn (inputLayer hS C M) (Ici (0 : ℝ)) ∧
    (∀ x : ℝ, 0 ≤ inputLayer hS C M x ∧ inputLayer hS C M x ≤ 1) ∧
    matrixCrossEntropy S C = -Real.log M +
      (∫ x in Ici (0 : ℝ), inputLayer hS C M x) := by
  have hcard : 0 < Fintype.card (C149.PhysicalHS.Q k) := Fintype.card_pos_iff.mpr inferInstance
  have heq : Fintype.card (C149.PhysicalHS.Q k) =
      Fintype.card (C149.PhysicalHS.Q k) - 1 + 1 := (Nat.sub_add_cancel hcard).symm
  let e : C149.PhysicalHS.Q k ≃ Fin (Fintype.card (C149.PhysicalHS.Q k) - 1 + 1) :=
    (Fintype.equivFin _).trans (finCongr heq)
  obtain ⟨lam, E, hlam, hmono, hceil, hdiag, hcut, hInt, hRange, hLayer⟩ :=
    physical_input_layer_in_coordinates A B C₀ C₁ τ hA hB hC₀ hC₁
      hsumS hsumC hτTr M hM hhi e
  exact ⟨hInt, hRange, hLayer⟩


end C149.DRE26InputLayer
