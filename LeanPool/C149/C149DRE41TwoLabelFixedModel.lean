/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.FixedModelSpectral

/-! C149/C003-B DRE41: literal two-label crossed-capped model in one fixed
full spectral frame. This proves no output limit or native Y identification. -/

@[expose] public section

noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

namespace C149.DRE41.TwoLabelFixedModel
open C149.DRE41.InputLog C149.DRE41.NoisyOutputOrder
open C149.DRE41.PhysicalWitness C149.DRE41.ModelYJoin
open C003B.QuantumEntropy

variable {H J₀ J₁ : Type*}
variable [Fintype H] [DecidableEq H]
variable [Fintype J₀] [DecidableEq J₀]
variable [Fintype J₁] [DecidableEq J₁]

/-- Combine two fixed ordinary spectral frames, with no active-rank condition. -/
def blockUnitary (U V : unitary (Matrix H H ℂ)) :
    unitary (Matrix (H ⊕ H) (H ⊕ H) ℂ) :=
  ⟨fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ), by
    rw [Unitary.mem_iff]
    constructor
    · change (fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ))ᴴ *
        fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ) = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix H H ℂ)ᴴ * U = 1 := coe_star_mul_self U
      have hV : (V : Matrix H H ℂ)ᴴ * V = 1 := coe_star_mul_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := H) (m := H) (α := ℂ))
    · change fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ) *
        (fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ))ᴴ = 1
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      have hU : (U : Matrix H H ℂ) * Uᴴ = 1 := coe_mul_star_self U
      have hV : (V : Matrix H H ℂ) * Vᴴ = 1 := coe_mul_star_self V
      simpa only [conjTranspose_zero, mul_zero, zero_mul, add_zero, zero_add,
        hU, hV] using (fromBlocks_one (l := H) (m := H) (α := ℂ))⟩

/-- The two ordinary spectral models are the single full block spectrum. -/
theorem block_spectral (U V : unitary (Matrix H H ℂ))
    (f g : H → ℝ) :
    blockState (spectralState U f) (spectralState V g) =
      spectralState (blockUnitary U V) (Sum.elim f g) := by
  unfold blockState spectralState
  rw [conjStarAlgAut_apply, conjStarAlgAut_apply, conjStarAlgAut_apply]
  change fromBlocks ((U : Matrix H H ℂ) * realDiagonal f * Uᴴ) 0 0
      ((V : Matrix H H ℂ) * realDiagonal g * Vᴴ) =
    fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ) *
      realDiagonal (Sum.elim f g) *
      (fromBlocks (U : Matrix H H ℂ) 0 0 (V : Matrix H H ℂ))ᴴ
  rw [show realDiagonal (Sum.elim f g) =
      fromBlocks (realDiagonal f) 0 0 (realDiagonal g) by
        ext i j
        cases i <;> cases j <;>
          simp [realDiagonal, Matrix.fromBlocks, Matrix.diagonal]]
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    mul_zero, zero_mul, add_zero, zero_add]

/-- The exact crossed-capped output model has a time-independent full spectral
basis. Both ordinary complements, ties, zero capped rates, and empty active
frames are included. -/
theorem cappedOutputModel_fixed_spectral
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ) (α β T : ℝ) :
    let G₀ := rawExponent U₀ (fun j => min (γ₀ j) β)
    let G₁ := rawExponent U₁ (fun j => min (γ₁ j) α)
    let hG₀ : G₀.IsHermitian :=
      isHermitian_mul_mul_conjTranspose U₀
        (realDiagonal_isHermitian (fun j => min (γ₀ j) β))
    let hG₁ : G₁.IsHermitian :=
      isHermitian_mul_mul_conjTranspose U₁
        (realDiagonal_isHermitian (fun j => min (γ₁ j) α))
    cappedOutputModel V U₀ U₁ γ₀ γ₁ α β T =
      frame V * spectralState
        (blockUnitary hG₀.eigenvectorUnitary hG₁.eigenvectorUnitary)
        (fun i => Real.exp (-T * (Sum.elim hG₀.eigenvalues hG₁.eigenvalues i))) *
        (frame V)ᴴ := by
  dsimp only
  let G₀ := rawExponent U₀ (fun j => min (γ₀ j) β)
  let G₁ := rawExponent U₁ (fun j => min (γ₁ j) α)
  have hG₀ : G₀.IsHermitian :=
    isHermitian_mul_mul_conjTranspose U₀
      (realDiagonal_isHermitian (fun j => min (γ₀ j) β))
  have hG₁ : G₁.IsHermitian :=
    isHermitian_mul_mul_conjTranspose U₁
      (realDiagonal_isHermitian (fun j => min (γ₁ j) α))
  have h₀ := diagonalModel_fixed_spectral U₀ hU₀
    (fun j => min (γ₀ j) β) T
  have h₁ := diagonalModel_fixed_spectral U₁ hU₁
    (fun j => min (γ₁ j) α) T
  dsimp only at h₀ h₁
  unfold cappedOutputModel
  rw [h₀, h₁]
  rw [block_spectral]
  have hrate :
      Sum.elim (fun i : H => Real.exp (-T * hG₀.eigenvalues i))
        (fun i : H => Real.exp (-T * hG₁.eigenvalues i)) =
      (fun i : H ⊕ H => Real.exp (-T *
        Sum.elim hG₀.eigenvalues hG₁.eigenvalues i)) := by
    funext i
    cases i <;> rfl
  rw [hrate]


end C149.DRE41.TwoLabelFixedModel
