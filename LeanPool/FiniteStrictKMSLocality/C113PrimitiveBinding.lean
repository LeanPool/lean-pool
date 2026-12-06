/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113Primitive
public import LeanPool.FiniteStrictKMSLocality.C113GeneralSylvester
public import LeanPool.FiniteStrictKMSLocality.C113ActualKMSBinding

/-! The one-jump primitive generator and its canonical KMS correction. -/

@[expose] public section

open Matrix Function
open scoped Matrix MatrixOrder ComplexOrder

namespace C113

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem oneJump_bind_drift (B J : Matrix ι ι ℂ) (hB : B.IsHermitian) :
    let jumps : PUnit → Matrix ι ι ℂ := fun _ => J
    let C := (drift B (jumpIntensity jumps))ᴴ
    (∀ X, oneJumpHeisenberg C J X = generatorAdjoint B jumps X) ∧
    (∀ X, oneJumpSchrodinger C J X = generator B jumps X) := by
  dsimp only
  constructor <;> intro X
  · rw [generatorAdjoint_drift hB]
    simp [oneJumpHeisenberg, noiseAdjoint]
  · rw [generator_drift hB]
    simp [oneJumpSchrodinger, noiseMap]

/-- Fixed-observable scalarity for the actual one-jump canonical finite GKSL
generator, with faithful stationarity and strict KMS symmetry supplied by the
accepted positive-definite Sylvester completion. -/
theorem canonical_oneJump_fixed_scalar_of_all_modes {d : ℕ}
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
      (kmsDirichletCoordinate M B jumps).PosSemidef ∧
      (∀ X, generatorAdjoint B jumps X = 0 ↔ X ∈ Set.range (Matrix.scalar ι)) := by
  let jumps : PUnit → Matrix ι ι ℂ := fun _ => J
  change ∃ B : Matrix ι ι ℂ, _
  obtain ⟨B, hB, hSyl⟩ := exists_hermitian_sylvester_of_posDef hM
    (jumpIntensity jumps) (jumpIntensity_hermitian jumps)
  have hK := generator_kms hM.isHermitian hB jumps (fun _ => hJrev) hSyl
  have hstat := generator_stationary hM.isHermitian hB jumps (fun _ => hJrev) hSyl
  have hD := kmsDirichletCoordinate_posSemidef_of_modular_completion hM hB jumps
    (fun _ => hJrev) hSyl
  obtain ⟨hHeis, hSchr⟩ := oneJump_bind_drift B J hB
  let C := (drift B (jumpIntensity jumps))ᴴ
  change (∀ X, oneJumpHeisenberg C J X = generatorAdjoint B jumps X) at hHeis
  change (∀ X, oneJumpSchrodinger C J X = generator B jumps X) at hSchr
  have hu : C + Cᴴ + Jᴴ * J = 0 := by
    simpa [oneJumpHeisenberg, generatorAdjoint_one] using hHeis (1 : Matrix ι ι ℂ)
  have hKM (X : Matrix ι ι ℂ) :
      oneJumpSchrodinger C J (M * X * M) = M * oneJumpHeisenberg C J X * M := by
    rw [hHeis, hSchr]
    exact hK X
  let _ := hM.isUnit.invertible
  have hMN : M * M⁻¹ = 1 := by simp
  have hNM : M⁻¹ * M = 1 := by simp
  refine ⟨B, hB, hSyl, hK, hstat, hD, fun X => ⟨?_, ?_⟩⟩
  · intro hX
    exact oneJump_fixed_scalar_of_all_modes C J M M⁻¹ hM.isHermitian.eq hMN hNM
      hu hKM freq a v hf ha hv hJ hgen ((hHeis X).trans hX)
  · rintro ⟨z, rfl⟩
    have h := (generatorAdjointLinear B jumps).map_smul z (1 : Matrix ι ι ℂ)
    change generatorAdjoint B jumps (z • (1 : Matrix ι ι ℂ)) =
      z • generatorAdjoint B jumps 1 at h
    rw [generatorAdjoint_one, smul_zero] at h
    simpa only [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using h

end C113

end
