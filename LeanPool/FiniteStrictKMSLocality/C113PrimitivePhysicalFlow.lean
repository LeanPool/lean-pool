/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PrimitiveConvergence
import Mathlib.Tactic.Module

/-! The full physical matrix flow of the canonical one-jump generator. -/

@[expose] public section

open Filter Matrix NormedSpace
open scoped Topology Matrix MatrixOrder ComplexOrder

namespace C113

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Fintype k]

/-- The source Schrödinger GKSL expression as a linear endomorphism. -/
noncomputable def stateGeneratorLinear (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := generator B J
  map_add' X Y := by
    simp only [generator, noiseMap, Matrix.mul_add, Matrix.add_mul,
      Finset.sum_add_distrib, smul_add]
    module
  map_smul' a X := by
    change generator B J (a • X) = a • generator B J X
    simp only [generator, noiseMap, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_add, smul_sub]
    module

/-- Physical Schrödinger generator in column-major matrix coordinates. -/
noncomputable def stateGeneratorVecCoordinate (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  LinearMap.toMatrix (matrixVecBasis (n := ι)) (matrixVecBasis (n := ι))
    (stateGeneratorLinear B J)

theorem stateGeneratorVecCoordinate_mulVec (B : Matrix ι ι ℂ)
    (J : k → Matrix ι ι ℂ) (X : Matrix ι ι ℂ) :
    stateGeneratorVecCoordinate B J *ᵥ Matrix.vec X = Matrix.vec (generator B J X) := by
  change stateGeneratorVecCoordinate B J *ᵥ (matrixVecBasis (n := ι)).repr X =
    (matrixVecBasis (n := ι)).repr (generator B J X)
  exact (stateGeneratorLinear B J).toMatrix_mulVec_repr
    (matrixVecBasis (n := ι)) (matrixVecBasis (n := ι)) X

/-- The faithful-coordinate exponential is literally the exponential of the
physical Schrödinger generator, in the same column-major coordinates. -/
theorem stateDirichletFlow_eq_physical_exponential {M B : Matrix ι ι ℂ} (hM : M.PosDef)
    (J : k → Matrix ι ι ℂ)
    (hK : ∀ X, generator B J (gamma M X) = gamma M (generatorAdjoint B J X))
    (t : ℝ) (Y : Matrix ι ι ℂ) :
    Matrix.vec (stateDirichletFlow M B J t Y) =
      exp ((t : ℂ) • stateGeneratorVecCoordinate B J) *ᵥ Matrix.vec Y := by
  let D := kmsDirichletCoordinate M B J
  let G := stateGeneratorVecCoordinate B J
  let e := (matrixVecBasis (n := ι)).equivFun
  let F := e.toLinearMap.comp (stateDirichletDecode M)
  let A := LinearMap.toMatrix' F
  have hA (u : (ι × ι) → ℂ) : A *ᵥ u = Matrix.vec (stateDirichletDecode M u) := by
    rw [LinearMap.toMatrix'_mulVec]
    change e (stateDirichletDecode M u) = _
    rw [Module.Basis.equivFun_apply, matrixVecBasis_repr_eq_vec]
  have hunit : IsUnit A := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro u
    let Z := e.symm u
    refine ⟨stateDirichletEncode M Z, ?_⟩
    rw [hA, stateDirichlet_decode_encode hM, ← matrixVecBasis_repr_eq_vec,
      ← Module.Basis.equivFun_apply]
    exact e.apply_symm_apply u
  let _ := hunit.invertible
  have hAG : A * (-D) = G * A := by
    have hp (u : (ι × ι) → ℂ) : (A * (-D)) *ᵥ u = (G * A) *ᵥ u := by
      rw [← Matrix.mulVec_mulVec, Matrix.neg_mulVec, hA, map_neg,
        stateDirichlet_decode_generator hM J hK, neg_neg,
        ← Matrix.mulVec_mulVec, hA, stateGeneratorVecCoordinate_mulVec]
    ext i j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (hp (Pi.single j 1)) i
  have hG : G = A * (-D) * A⁻¹ := by
    rw [hAG, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, mul_one]
  have hsimilar : exp ((t : ℂ) • G) = A * exp (-(t : ℂ) • D) * A⁻¹ := by
    rw [hG, ← Matrix.smul_mul, ← Matrix.mul_smul, smul_neg, ← neg_smul,
      Matrix.exp_conj A _ hunit]
  let y := stateDirichletEncode M Y
  have hy : A⁻¹ *ᵥ Matrix.vec Y = y := by
    have hh : A *ᵥ y = Matrix.vec Y := by
      rw [hA, stateDirichlet_decode_encode hM]
    rw [← hh, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  change Matrix.vec (stateDirichletDecode M (exp (-(t : ℂ) • D) *ᵥ y)) =
    exp ((t : ℂ) • G) *ᵥ Matrix.vec Y
  rw [hsimilar, ← Matrix.mulVec_mulVec, hy, ← Matrix.mulVec_mulVec, hA]

/-- Canonical one-jump primitivity as convergence of the physical
Schrödinger generator exponential, on the full matrix state space. -/
theorem canonical_oneJump_physical_primitive_of_all_modes [Nonempty ι] {d : ℕ}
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
        Tendsto (fun t : ℝ => exp ((t : ℂ) • stateGeneratorVecCoordinate B jumps) *ᵥ Matrix.vec Y)
          atTop (𝓝 (Matrix.vec ((M * M).trace⁻¹ • (M * M))))) := by
  let jumps : PUnit → Matrix ι ι ℂ := fun _ => J
  change ∃ B : Matrix ι ι ℂ, _
  obtain ⟨B, hB, hSyl, hK, hstat, hlimit⟩ :=
    canonical_oneJump_primitive_of_all_modes hM J hJrev freq a v hf ha hv hJ hgen
  refine ⟨B, hB, hSyl, hK, hstat, fun Y hY => ?_⟩
  have hvec : Continuous (Matrix.vec : Matrix ι ι ℂ → (ι × ι) → ℂ) := by
    unfold Matrix.vec
    fun_prop
  exact ((hvec.tendsto _).comp (hlimit Y hY)).congr
    (fun t => stateDirichletFlow_eq_physical_exponential hM jumps hK t Y)

end C113

end
