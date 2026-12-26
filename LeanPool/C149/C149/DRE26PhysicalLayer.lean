/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.DRE26PhysicalCoordinates
public import LeanPool.C149.C149.CQUmegakiLoss
public import LeanPool.C149.C149.SpectralGapCQ

/-! Physical specialization of DRE26 equation (7), in the equivalent variable
x = log(M/epsilon). This proves the literal output cross-entropy layer bound
for faithful label-diagonal references and PSD trace-one comparison states.
It does not assert the low/high integral subtraction in source (12), the
entropy cancellation, the singular-reference limit, or the affine converse. -/

@[expose] public section



noncomputable section
open Matrix Unitary MeasureTheory Set C003B.QuantumEntropy
open scoped MatrixOrder ComplexOrder

namespace C149.DRE26PhysicalLayer
open C149.PhysicalHS C149.ProfileIntegral C149.InverseDualLayer
open C003B.PositiveTrace
variable {k : Type*} [Fintype k] [DecidableEq k] {n : ℕ}

/-- The actual physical inverse-dual cutoff mass, in un-reindexed physical
label/helper coordinates. The low spectral projection includes full ties. -/
def physicalDualMass (A B C₀ C₁ : Matrix k k ℂ)
    (hA : A.PosDef) (hB : B.PosDef) (c eps : ℝ) : ℝ :=
  let Z := cqVectors (k := k) c
  rTr ((Z * reference C₀ C₁ * Zᴴ) *
    C149.SpectralGapConcrete.gramSupportProjection
      ((Zᴴ)⁻¹ * C149.SpectralGap.lowSpectralProjection
        (reference_posDef hA hB).isHermitian eps))

private theorem reindex_le {a b : Type*} (e : a ≃ b)
    {A B : Matrix a a ℂ} (h : A ≤ B) :
    Matrix.reindex e e A ≤ Matrix.reindex e e B := by
  exact Matrix.le_iff.mpr ((Matrix.le_iff.mp h).submatrix e.symm)

private theorem reindex_real_smul_one {a b : Type*}
    [DecidableEq a] [DecidableEq b] (e : a ≃ b) (t : ℝ) :
    Matrix.reindex e e (t • (1 : Matrix a a ℂ)) = t • (1 : Matrix b b ℂ) := by
  ext i j
  simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.injective.eq_iff]

/-- Trace normalization of both literal pinched states and physical channel
outputs follows from the prescribed trace-one helper. The comparison state
may have zero eigenvalues. -/
theorem physical_state_trace_one (C₀ C₁ τ : Matrix k k ℂ)
    (hsum : C₀ + C₁ = τ) (hTr : rTr τ = 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1) :
    rTr (reference C₀ C₁) = 1 ∧
      rTr (cqVectors c * reference C₀ C₁ * (cqVectors c)ᴴ) = 1 := by
  have ht : rTr (reference C₀ C₁) = 1 := by
    simpa only [rTr, reference, PhysicalHS.trace_fromBlocks, ← Matrix.trace_add, hsum] using hTr
  refine ⟨ht, ?_⟩
  unfold rTr
  rw [cq_pinched_trace C₀ C₁ hc.le hc1]
  exact ht

omit [Fintype k] in
private theorem physical_gram_upper [Finite k] (c : ℝ) (hc : 0 ≤ c) :
    cqGram (k := k) c ≤ (1+c) • (1 : Matrix (Q k) (Q k) ℂ) := by
  have hp := (one_sub_flip_posSemidef (k := k)).smul hc
  apply Matrix.le_iff.mpr
  convert hp using 1
  simp only [cqGram, smul_sub, add_smul, one_smul]
  module_nf

omit [Fintype k] in
private theorem reference_ceiling [Finite k] (A B τ : Matrix k k ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsum : A + B = τ) (M : ℝ) (hM : τ ≤ M • (1 : Matrix k k ℂ)) :
    reference A B ≤ M • (1 : Matrix (Q k) (Q k) ℂ) := by
  have hAτ : A ≤ τ := by rw [← hsum]; exact le_add_of_nonneg_right hB.nonneg
  have hBτ : B ≤ τ := by rw [← hsum]; exact le_add_of_nonneg_left hA.nonneg
  have hh := reference_order (hAτ.trans hM) (hBτ.trans hM)
  convert hh using 1
  ext i j
  cases i <;> cases j <;> simp [reference, Matrix.one_apply]

private theorem paired_values_le_ceiling
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (lam : Fin (n + 1) → ℝ) (E : Matrix.unitaryGroup (Fin (n + 1)) ℂ)
    (hdiag : S = (E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ)
    (M : ℝ) (hS : S ≤ M • (1 : Matrix _ _ ℂ)) : ∀ i, lam i ≤ M := by
  have hh := C149.OrderedTriangular.congruence_mono hS (E : Matrix _ _ ℂ)ᴴ
  rw [hdiag] at hh
  have hu : (E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)ᴴ * E = 1 :=
    Unitary.coe_star_mul_self E
  have hsimp : (E : Matrix _ _ ℂ)ᴴ *
      ((E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ) *
      ((E : Matrix _ _ ℂ)ᴴ)ᴴ = realDiagonal lam := by
    simp only [Matrix.conjTranspose_conjTranspose]
    calc
      _ = ((E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)ᴴ * (E : Matrix _ _ ℂ)) * realDiagonal lam *
          ((E : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)ᴴ * (E : Matrix _ _ ℂ)) := by
        simp only [Matrix.mul_assoc]
      _ = realDiagonal lam := by rw [hu]; simp
  rw [hsimp] at hh
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, hu] at hh
  intro i
  have hi := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hh).diag_nonneg (i := i))).1
  simpa [Matrix.sub_apply, realDiagonal, Matrix.smul_apply, Matrix.one_apply] using hi

private theorem crossEntropy_reindex {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (e : a ≃ b)
    (S R : Matrix a a ℂ) (hS : S.IsHermitian) :
    matrixCrossEntropy (Matrix.reindex e e S) (Matrix.reindex e e R) =
      matrixCrossEntropy S R := by
  unfold matrixCrossEntropy
  rw [C149.DRE26SpectralTransport.cfc_reindex e Real.log hS]
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  change -rTr (ψ R * ψ (cfc Real.log S)) = _
  rw [← map_mul]
  rw [C149.FiniteIndexTransport.reindexStarAlgEquiv_apply,
    C149.DRE26SpectralTransport.rTr_reindex]

/-- Literal physical DRE26 output layer inequality (7), with arbitrary helper
spectral ceiling M (hence in particular its maximal eigenvalue), on 0<c<1.
A,B are faithful blocks on the finite positive helper support; C₀,C₁ may be
singular. No paired diagonalization, trace normalization of the output, Gram
bound, support projection identity, or integrability is assumed. -/
theorem physical_output_layer_bound
    (A B C₀ C₁ τ : Matrix k k ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (hC₀ : C₀.PosSemidef) (hC₁ : C₁.PosSemidef)
    (hAB : A + B = τ) (hC : C₀ + C₁ = τ) (hτTr : rTr τ = 1)
    (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (e : Q k ≃ Fin (n + 1)) (M : ℝ) (hM : 0 < M)
    (hτM : τ ≤ M • (1 : Matrix k k ℂ)) :
    let Z := cqVectors (k := k) c
    let R := Z * reference C₀ C₁ * Zᴴ
    let T := Z * reference A B * Zᴴ
    let g := fun x : ℝ => physicalDualMass A B C₀ C₁ hA hB c (M * Real.exp (-x))
    R.PosSemidef ∧ rTr R=1 ∧
      IntegrableOn g (Ici (0 : ℝ)) ∧
      (∀ x : ℝ, 0 ≤ g x ∧ g x ≤ 1) ∧
      matrixCrossEntropy T R ≤ -Real.log M + (∫ x in Ici (0 : ℝ), g x) +
        Real.log (1/(1-c)) := by
  dsimp only
  let Z := cqVectors (k := k) c
  let S := reference A B
  let R := Z * reference C₀ C₁ * Zᴴ
  let T := Z * S * Zᴴ
  let ψ := C149.FiniteIndexTransport.reindexStarAlgEquiv e
  have hRp : R.PosSemidef := (reference_posSemidef hC₀ hC₁).mul_mul_conjTranspose_same Z
  have hRt : rTr R=1 := (physical_state_trace_one C₀ C₁ τ hC hτTr c hc hc1).2
  have hRf : (ψ R).PosSemidef := hRp.submatrix e.symm
  have hRft : rTr (ψ R)=1 := (C149.DRE26SpectralTransport.rTr_reindex e R).trans hRt
  obtain ⟨lam,E,U₀,hlam,hmono,hdiag,_,hmass⟩ :=
    C149.DRE26PhysicalCoordinates.exists_physical_inverseDual_coordinates A B hA hB c hc hc1 e
  have hSf : ψ S ≤ M • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
    have hh := reindex_le e (reference_ceiling A B τ hA.posSemidef hB.posSemidef hAB M hτM)
    change Matrix.reindex e e (reference A B) ≤ M • (1 : Matrix _ _ ℂ)
    simpa only [reindex_real_smul_one] using hh
  have hceil := paired_values_le_ceiling (ψ S) lam E hdiag M hSf
  have hZ : IsUnit (ψ Z) := IsUnit.map ψ (cqVectors_isUnit hc.le hc1)
  have hgram : (ψ Z)ᴴ * ψ Z = ψ (cqGram c) := by
    change star (ψ Z) * ψ Z = ψ (cqGram c)
    rw [← map_star, ← map_mul]
    exact congrArg ψ (cqVectors_gram hc.le hc1)
  have hlo : (1-c) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) ≤ (ψ Z)ᴴ * ψ Z := by
    rw [hgram]
    have hh := reindex_le e (C149.SpectralGapCQ.cqGram_lower (k := k) hc.le)
    change (1-c) • (1 : Matrix _ _ ℂ) ≤ Matrix.reindex e e (cqGram c)
    simpa only [reindex_real_smul_one] using hh
  have hhi : (ψ Z)ᴴ * ψ Z ≤ (1+c) • (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) := by
    rw [hgram]
    have hh := reindex_le e (physical_gram_upper (k := k) c hc.le)
    change Matrix.reindex e e (cqGram c) ≤ (1+c) • (1 : Matrix _ _ ℂ)
    simpa only [reindex_real_smul_one] using hh
  obtain ⟨U,_,hInt,hRange,hbound⟩ := inverse_dual_crossEntropy_bound
    lam hlam hmono E (ψ Z) (ψ R) hZ hRf hRft (1-c) (1+c)
      (by linarith) (by linarith) hlo hhi M hM hceil
  have hpoint (x : ℝ) : inverseDualLayer lam E (ψ Z) (ψ R) M x =
      physicalDualMass A B C₀ C₁ hA hB c (M * Real.exp (-x)) := by
    exact (hmass C₀ C₁ (M * Real.exp (-x))).1
  have hfun := funext hpoint
  rw [hfun] at hInt hRange hbound
  have hTdiag : ψ Z * (E : Matrix _ _ ℂ) *
      Matrix.diagonal (fun i => (lam i : ℂ)) * (E : Matrix _ _ ℂ)ᴴ * (ψ Z)ᴴ = ψ T := by
    rw [show (ψ Z)ᴴ=ψ Zᴴ from (map_star ψ Z).symm]
    change ψ Z * (E : Matrix _ _ ℂ) * realDiagonal lam *
      (E : Matrix _ _ ℂ)ᴴ * ψ Zᴴ = ψ T
    calc
      _ = ψ Z * ((E : Matrix _ _ ℂ) * realDiagonal lam * (E : Matrix _ _ ℂ)ᴴ) * ψ Zᴴ := by
        simp only [Matrix.mul_assoc]
      _ = ψ Z * ψ S * ψ Zᴴ := by rw [← hdiag]; rfl
      _ = ψ T := by simp only [T, map_mul]
  have hCE : matrixCrossEntropy (ψ T) (ψ R) = matrixCrossEntropy T R :=
    crossEntropy_reindex e T R
      ((reference_posDef hA hB).posSemidef.mul_mul_conjTranspose_same Z).isHermitian
  rw [hTdiag,hCE] at hbound
  exact ⟨hRp,hRt,hInt,hRange,hbound⟩

end C149.DRE26PhysicalLayer
