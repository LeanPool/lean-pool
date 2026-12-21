/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.Ladder
public import LeanPool.OQP34.Extraction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# From a finite-dimensional γ-triple to a correlation in `C_q`

* `OQP34.FinFamilyExists.mem_gammaSet_cq`: a γ-triple on a nonzero finite-dimensional space
  gives `γ ∈ Γ(C_q)` (Lemma 7 of the written proof).
* `OQP34.ladder_mem_gammaSet_cq`: `3 - 1/m ∈ Γ(C_q)` for every `m ≥ 1`.

The space is first moved to `ℂⁿ` by an orthonormal basis. Alice measures the family `E`; Bob
measures the entrywise complex conjugates `Ē`, which are again projection-valued measures; the
state is the maximally entangled vector `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`. For self-adjoint `P`,
`(1 ⊗ conj P) Φ = (P ⊗ 1) Φ`, so Alice's and Bob's weighted operators agree on `Φ`, and the witness
is `‖(Σ_x A_x - γ) Φ‖² = 0`.
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

/-! ### Moving a family along a star-algebra isomorphism -/

section Transport

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']

theorem isStarProjection_map (φ : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K' →L[ℂ] K')) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : IsStarProjection (φ P) :=
  ⟨by change φ P * φ P = φ P; rw [← map_mul, hP.isIdempotentElem.eq],
   by change star (φ P) = φ P; rw [← map_star, hP.isSelfAdjoint.star_eq]⟩

theorem IsFamily.map (φ : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K' →L[ℂ] K'))
    {E : Setting → Outcome → K →L[ℂ] K} {a b : Setting → ℝ} {γ : ℝ} (h : IsFamily E a b γ) :
    IsFamily (fun x i => φ (E x i)) a b γ := by
  refine ⟨⟨fun x i => isStarProjection_map φ (h.pvm.1 x i), fun x i j hij => ?_, fun x => ?_⟩,
    h.pos, h.lt, ?_⟩
  · rw [← map_mul, h.pvm.2.1 x i j hij, map_zero]
  · rw [← map_sum, h.pvm.2.2 x, map_one]
  · have hx : ∀ x, famOp (fun x i => φ (E x i)) a b x = φ (famOp E a b x) := fun x => by
      simp only [famOp, map_add, map_smul]
    simp only [hx, ← map_sum, h.sum, map_smul, map_one]

end Transport

/-- A γ-family on a nonzero finite-dimensional space can be moved to `ℂⁿ`, `n ≥ 1`. -/
theorem FinFamilyExists.euclidean {a b : Setting → ℝ} {γ : ℝ} (h : FinFamilyExists a b γ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ E : Setting → Outcome →
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n), IsFamily E a b γ := by
  obtain ⟨K, _, _, _, _, _, E, hE⟩ := h
  exact ⟨Module.finrank ℂ K, Module.finrank_pos, _,
    hE.map (stdOrthonormalBasis ℂ K).repr.conjStarAlgEquiv⟩

/-! ### Entrywise complex conjugation -/

section Conj

variable {n : ℕ}

/-- The operator whose matrix is the entrywise conjugate of the matrix of `P`. -/
def conjHom : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →+*
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toRingEquiv.toRingHom.comp
    ((starRingEnd ℂ).mapMatrix.comp
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm.toRingEquiv.toRingHom)

theorem conjHom_apply (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    conjHom P = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm P).map (starRingEnd ℂ)) := rfl

theorem conjHom_star (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    conjHom (star P) = star (conjHom P) := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (star M).map (starRingEnd ℂ) = star (M.map (starRingEnd ℂ)) := fun M => by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_map]
    intro z; rfl
  rw [conjHom_apply, conjHom_apply, map_star, key, map_star]

theorem isStarProjection_conjHom {P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hP : IsStarProjection P) : IsStarProjection (conjHom P) :=
  ⟨by change conjHom P * conjHom P = conjHom P; rw [← map_mul, hP.isIdempotentElem.eq],
   by change star (conjHom P) = conjHom P; rw [← conjHom_star, hP.isSelfAdjoint.star_eq]⟩

theorem isCompletePVMSystem_conjHom
    {E : Setting → Outcome → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin n)) E) :
    IsCompletePVMSystem (EuclideanSpace ℂ (Fin n)) (fun x a => conjHom (E x a)) :=
  ⟨fun x a => isStarProjection_conjHom (hE.1 x a),
   fun x a b h => by rw [← map_mul, hE.2.1 x a b h, map_zero],
   fun x => by
     have hsum := map_sum (conjHom (n := n)).toAddMonoidHom (E x) Finset.univ
     change (∑ a, (conjHom (n := n)).toAddMonoidHom (E x a)) = 1
     rw [← hsum, hE.2.2 x]
     exact map_one (conjHom (n := n))⟩

end Conj

/-! ### The maximally entangled state -/

section MaxEnt

variable {n : ℕ}

/-- `Φ = n^{-1/2} Σ_i e_i ⊗ e_i`. -/
def maxEnt (n : ℕ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  WithLp.toLp 2 fun p => if p.1 = p.2 then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0

theorem maxEnt_apply (p : Fin n × Fin n) :
    maxEnt n p = if p.1 = p.2 then (((Real.sqrt n)⁻¹ : ℝ) : ℂ) else 0 := rfl

theorem norm_maxEnt (hn : 1 ≤ n) : ‖maxEnt n‖ = 1 := by
  have hc : ‖(((Real.sqrt n)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (n : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn' : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fintype.sum_prod_type]
  simp only [maxEnt_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero, hc]
  simp [Finset.sum_ite_eq, hn']

/-- `(1 ⊗ conj P) Φ = (P ⊗ 1) Φ` for self-adjoint `P`. -/
theorem tensorRight_conjHom_maxEnt
    {P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} (hP : IsSelfAdjoint P) :
    tensorRightCLM (dA := n) (conjHom P) (maxEnt n) = tensorLeftCLM (dB := n) P (maxEnt n) := by
  obtain ⟨M, rfl⟩ : ∃ M, P = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M :=
    ⟨_, (StarAlgEquiv.apply_symm_apply _ P).symm⟩
  have hM : star M = M :=
    EquivLike.injective (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      (by rw [map_star]; exact hP.star_eq)
  have hMe : ∀ i k, star (M k i) = M i k := fun i k => by
    rw [← Matrix.conjTranspose_apply, ← Matrix.star_eq_conjTranspose, hM]
  rw [conjHom_apply, StarAlgEquiv.symm_apply_apply]
  ext p
  obtain ⟨i, k⟩ := p
  rw [tensorRightCLM_apply, tensorLeftCLM_apply, Matrix.toEuclideanCLM_toLp,
    Matrix.toEuclideanCLM_toLp]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, maxEnt_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hMe i k]
  rfl

end MaxEnt

/-! ### Lemma 7 -/

/-- A γ-triple on `ℂⁿ`, `n ≥ 1`, gives `γ ∈ Γ(C_q)`. -/
theorem mem_gammaSet_cq_of_isFamily {n : ℕ} (hn : 1 ≤ n)
    {E : Setting → Outcome → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} {γ : ℝ}
    (h : IsFamily E (fun _ => 1) (fun _ => 2) γ) :
    γ ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) := by
  have hEA := isCompletePVMSystem_tensorLeftCLM (dB := n) h.pvm
  have hFB := isCompletePVMSystem_tensorRightCLM (dA := n) (isCompletePVMSystem_conjHom h.pvm)
  have hkey : ∀ y b, tensorRightCLM (dA := n) (conjHom (E y b)) (maxEnt n) =
      tensorLeftCLM (dB := n) (E y b) (maxEnt n) :=
    fun y b => tensorRight_conjHom_maxEnt (h.pvm.1 y b).isSelfAdjoint
  refine ⟨pvmCorrelationTable (fun x a => tensorLeftCLM (dB := n) (E x a))
    (fun y b => tensorRightCLM (dA := n) (conjHom (E y b))) (maxEnt n),
    ⟨n, n, hn, hn, E, fun y b => conjHom (E y b), maxEnt n, h.pvm,
      isCompletePVMSystem_conjHom h.pvm, norm_maxEnt hn, rfl⟩, ?_, ?_⟩
  · intro x a b hab
    rw [pvmCorrelationTable_apply, mul_apply_eq_comp, hkey, ← mul_apply_eq_comp,
      ← tensorLeftCLM_mul, h.pvm.2.1 x a b hab, tensorLeftCLM_zero, zero_apply, inner_zero_right,
      Complex.zero_re]
  · have hAB : ∀ x, weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) x (maxEnt n) =
        weightedOp (fun y b => tensorRightCLM (dA := n) (conjHom (E y b))) x (maxEnt n) := by
      intro x
      simp only [weightedOp, sum_apply, smul_apply, hkey]
    rw [← norm_sq_eq_witnessF hEA hFB (norm_maxEnt hn) hAB γ]
    have hw : ∀ x, weightedOp (fun x a => tensorLeftCLM (dB := n) (E x a)) x =
        tensorLeftCLM (famOp E (fun _ => 1) (fun _ => 2) x) := by
      intro x
      simp only [weightedOp, famOp, Fin.sum_univ_three, tensorLeftCLM_add, tensorLeftCLM_smul,
        wt]
      simp
    rw [Finset.sum_congr rfl fun x _ => hw x, ← tensorLeftCLM_sum, h.sum, tensorLeftCLM_smul,
      tensorLeftCLM_one, sub_self, zero_apply, norm_zero]
    norm_num

/-- Lemma 7: a γ-triple on a nonzero finite-dimensional space gives `γ ∈ Γ(C_q)`. -/
theorem FinFamilyExists.mem_gammaSet_cq {γ : ℝ}
    (h : FinFamilyExists (fun _ => 1) (fun _ => 2) γ) :
    γ ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) := by
  obtain ⟨n, hn, E, hE⟩ := h.euclidean
  exact mem_gammaSet_cq_of_isFamily hn hE

/-- `3 - 1/m ∈ Γ(C_q)` for every `m ≥ 1`. -/
theorem ladder_mem_gammaSet_cq (m : ℕ) (hm : 1 ≤ m) :
    3 - 1 / (m : ℝ) ∈ gammaSet (FiniteTensorCorrelations Setting Setting Outcome Outcome) :=
  (finFamilyExists_ladder m hm).mem_gammaSet_cq

end OQP34
