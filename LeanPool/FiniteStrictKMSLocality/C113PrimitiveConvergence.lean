/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PrimitiveBinding
public import LeanPool.FiniteStrictKMSLocality.C113SpectralDecay
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Convergence to the faithful Gibbs state from a scalar fixed algebra. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped Topology Matrix MatrixOrder ComplexOrder Matrix.Norms.Elementwise

namespace C113

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k]

/-- The exact transformation from hermitized KMS coordinates to the physical
Schrödinger state matrix. -/
noncomputable def stateDirichletDecode (M : Matrix ι ι ℂ) :
    ((ι × ι) → ℂ) →ₗ[ℂ] Matrix ι ι ℂ where
  toFun u := gamma M ((matrixVecBasis (n := ι)).equivFun.symm
    ((CFC.sqrt (kmsCoordinateMetric M))⁻¹ *ᵥ u))
  map_add' u v := by
    rw [Matrix.mulVec_add, map_add]
    simp only [gamma, Matrix.mul_add, Matrix.add_mul]
  map_smul' z u := by
    rw [Matrix.mulVec_smul, map_smul]
    simp only [gamma, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- The inverse of the coordinate transformation for a positive modular matrix. -/
noncomputable def stateDirichletEncode (M Y : Matrix ι ι ℂ) : (ι × ι) → ℂ :=
  CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec (gamma M⁻¹ Y)

private theorem kmsRoot_isUnit {M : Matrix ι ι ℂ} (hM : M.PosDef) :
    IsUnit (CFC.sqrt (kmsCoordinateMetric M)) := by
  have hp := kmsCoordinateMetric_posDef hM
  exact (CFC.isUnit_sqrt_iff _ hp.posSemidef.nonneg).mpr hp.isUnit

omit [DecidableEq ι] in
private theorem vec_basis_symm (X : Matrix ι ι ℂ) :
    (matrixVecBasis (n := ι)).equivFun.symm (Matrix.vec X) = X := by
  rw [← matrixVecBasis_repr_eq_vec, ← Module.Basis.equivFun_apply]
  exact LinearEquiv.symm_apply_apply _ _

omit [DecidableEq ι] in
private theorem basis_symm_vec (u : (ι × ι) → ℂ) :
    Matrix.vec ((matrixVecBasis (n := ι)).equivFun.symm u) = u := by
  rw [← matrixVecBasis_repr_eq_vec, ← Module.Basis.equivFun_apply]
  exact LinearEquiv.apply_symm_apply _ _

theorem stateDirichlet_decode_encode {M : Matrix ι ι ℂ} (hM : M.PosDef)
    (Y : Matrix ι ι ℂ) :
    stateDirichletDecode M (stateDirichletEncode M Y) = Y := by
  let _ := hM.isUnit.invertible
  let _ := (kmsRoot_isUnit hM).invertible
  change gamma M ((matrixVecBasis (n := ι)).equivFun.symm
    ((CFC.sqrt (kmsCoordinateMetric M))⁻¹ *ᵥ
      ((CFC.sqrt (kmsCoordinateMetric M)) *ᵥ Matrix.vec (gamma M⁻¹ Y)))) = Y
  rw [Matrix.mulVec_mulVec]
  simp only [Matrix.inv_mul_of_invertible, Matrix.one_mulVec, vec_basis_symm, gamma]
  simp only [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, one_mul]
  rw [Matrix.mul_assoc Y M⁻¹ M, Matrix.inv_mul_of_invertible, mul_one]

/-- The positive Dirichlet matrix acts as the negative Schrödinger generator
after decoding, as a consequence of exact KMS intertwining. -/
theorem stateDirichlet_decode_generator {M B : Matrix ι ι ℂ} (hM : M.PosDef)
    (J : k → Matrix ι ι ℂ)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X))
    (u : (ι × ι) → ℂ) :
    stateDirichletDecode M (kmsDirichletCoordinate M B J *ᵥ u) =
      -generator B J (stateDirichletDecode M u) := by
  let S := CFC.sqrt (kmsCoordinateMetric M)
  let e := (matrixVecBasis (n := ι)).equivFun
  let X := e.symm (S⁻¹ *ᵥ u)
  let _ := (kmsRoot_isUnit hM).invertible
  have hS : S⁻¹ * S = 1 := by simp [S]
  have hvec : Matrix.vec X = S⁻¹ *ᵥ u := basis_symm_vec _
  have hcalc :
      S⁻¹ *ᵥ (kmsDirichletCoordinate M B J *ᵥ u) =
        - Matrix.vec (generatorAdjoint B J X) := by
    rw [kmsDirichletCoordinate]
    change S⁻¹ *ᵥ (-(S * generatorVecCoordinate B J * S⁻¹) *ᵥ u) = _
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc S (generatorVecCoordinate B J) S⁻¹,
      ← Matrix.mul_assoc S⁻¹ S (generatorVecCoordinate B J * S⁻¹), hS, one_mul]
    rw [← Matrix.mulVec_mulVec, ← hvec, generatorVecCoordinate_mulVec]
  change gamma M (e.symm (S⁻¹ *ᵥ (kmsDirichletCoordinate M B J *ᵥ u))) =
    -generator B J (gamma M X)
  rw [hcalc, map_neg, hK]
  change gamma M (-((matrixVecBasis (n := ι)).equivFun.symm
    (Matrix.vec (generatorAdjoint B J X)))) = _
  rw [vec_basis_symm]
  simp only [gamma, Matrix.mul_neg, Matrix.neg_mul]

/-- The actual Schrödinger exponential in faithful Dirichlet coordinates. -/
noncomputable def stateDirichletFlow (M B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) (t : ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  stateDirichletDecode M
    (exp (-(t : ℂ) • kmsDirichletCoordinate M B J) *ᵥ stateDirichletEncode M Y)

/-- A canonical KMS completion with a scalar Heisenberg fixed algebra relaxes
from any trace-one matrix to the normalized faithful Gibbs state. -/
theorem stateDirichletFlow_tendsto [Nonempty ι] {M B : Matrix ι ι ℂ}
    (hM : M.PosDef) (hB : B.IsHermitian) (J : k → Matrix ι ι ℂ)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X))
    (hD : (kmsDirichletCoordinate M B J).PosSemidef)
    (hfixed : ∀ X, generatorAdjoint B J X = 0 → X ∈ Set.range (Matrix.scalar ι))
    (Y : Matrix ι ι ℂ) (hY : Y.trace = 1) :
    Tendsto (fun t : ℝ => stateDirichletFlow M B J t Y) atTop
      (𝓝 ((M * M).trace⁻¹ • (M * M))) := by
  let S := CFC.sqrt (kmsCoordinateMetric M)
  let D := kmsDirichletCoordinate M B J
  let x := stateDirichletEncode M Y
  let decode := stateDirichletDecode M
  obtain ⟨z, w, hz, hw, hflow⟩ := psd_exponential_limit hD x
  have hS' : S * S⁻¹ = 1 := by
    let _ := (kmsRoot_isUnit hM).invertible
    simp [S]
  let X := (matrixVecBasis (n := ι)).equivFun.symm (S⁻¹ *ᵥ z)
  have hX : S *ᵥ Matrix.vec X = z := by
    rw [show Matrix.vec X = S⁻¹ *ᵥ z from basis_symm_vec _,
      Matrix.mulVec_mulVec, hS', Matrix.one_mulVec]
  have hfX : generatorAdjoint B J X = 0 := by
    apply (kmsDirichletCoordinate_kernel_iff hM B J X).mp
    change D *ᵥ (S *ᵥ Matrix.vec X) = 0
    rwa [hX]
  obtain ⟨c, hc⟩ := hfixed X hfX
  have hscalar : decode z = c • (M * M) := by
    change gamma M X = _
    rw [← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    simp [gamma]
  have hzero : (decode (D *ᵥ w)).trace = 0 := by
    rw [stateDirichlet_decode_generator hM J hK w, Matrix.trace_neg,
      generator_trace_preserving hB, neg_zero]
  have htrace : (decode z).trace = 1 := by
    have he : decode x = Y := stateDirichlet_decode_encode hM Y
    rw [hw, map_sub, Matrix.trace_sub, he, hY, sub_eq_zero] at hzero
    exact hzero.symm
  rw [hscalar, Matrix.trace_smul, smul_eq_mul] at htrace
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  have htr : (M * M).trace ≠ 0 := ne_of_gt hρ.trace_pos
  have hcval : c = (M * M).trace⁻¹ := by
    apply (mul_right_cancel₀ htr)
    rw [htrace, inv_mul_cancel₀ htr]
  have hlim : decode z = (M * M).trace⁻¹ • (M * M) := by rwa [hcval] at hscalar
  rw [← hlim]
  exact (decode.continuous_of_finiteDimensional.tendsto z).comp hflow

/-- Canonical single-jump attainment on the full state space, given the
nonzero distinct generating Gibbs modes. -/
theorem canonical_oneJump_primitive_of_all_modes [Nonempty ι] {d : ℕ}
    {M : Matrix ι ι ℂ} (hM : M.PosDef) (J : Matrix ι ι ℂ)
    (hJrev : M * Jᴴ = J * M)
    (freq a : Fin d → ℂ) (v : Fin d → Matrix ι ι ℂ)
    (hf : Function.Injective freq) (ha : ∀ j, a j ≠ 0)
    (hv : ∀ j, M * v j * M⁻¹ = freq j • v j) (hJ : J = ∑ j, a j • v j)
    (hgen : Algebra.adjoin ℂ (Set.range v) = ⊤) :
    let jumps : PUnit → Matrix ι ι ℂ := fun _ => J
    ∃ B : Matrix ι ι ℂ, B.IsHermitian ∧
      B * M + M * B =
        (Complex.I / 2) • (jumpIntensity jumps * M - M * jumpIntensity jumps) ∧
      (∀ X, generator B jumps (gamma M X) = gamma M (generatorAdjoint B jumps X)) ∧
      generator B jumps (M * M) = 0 ∧
      (∀ Y : Matrix ι ι ℂ, Y.trace = 1 →
        Tendsto (fun t : ℝ => stateDirichletFlow M B jumps t Y) atTop
          (𝓝 ((M * M).trace⁻¹ • (M * M)))) := by
  let jumps : PUnit → Matrix ι ι ℂ := fun _ => J
  change ∃ B : Matrix ι ι ℂ, _
  obtain ⟨B, hB, hSyl, hK, hstat, hD, hfixed⟩ :=
    canonical_oneJump_fixed_scalar_of_all_modes hM J hJrev freq a v hf ha hv hJ hgen
  exact ⟨B, hB, hSyl, hK, hstat, stateDirichletFlow_tendsto hM hB jumps hK hD
    (fun X => (hfixed X).mp)⟩

end C113

end
