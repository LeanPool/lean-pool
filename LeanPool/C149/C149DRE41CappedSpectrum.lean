/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41SortedOutputLog
public import LeanPool.C149.C149.TwoEigenvalueBonus

/-! C149/C003-B DRE41: ordinary full-spectrum bounds for the literal capped
physical generator. Complementary zero modes, tied/zero rates and empty active
frames are retained; neither matrix-order bound is a premise. -/

@[expose] public section


noncomputable section
open Matrix Unitary
open scoped ComplexOrder MatrixOrder

namespace C149.DRE41.CappedSpectrum
open C149.DRE41.InputLog C149.DRE41.SortedOutputLog
open C003B.QuantumEntropy

variable {H J : Type*} [Fintype H] [DecidableEq H]
  [Fintype J] [DecidableEq J]

omit [Fintype H] [DecidableEq H] in
/-- The capped generator is PSD, including the ordinary complementary zeros. -/
theorem capped_generator_posSemidef (U : Matrix H J ℂ)
    (γ : J → ℝ) (hγ : ∀ j, 0 ≤ γ j) (b : ℝ) (hb : 0 ≤ b) :
    (rawExponent U (fun j => min (γ j) b)).PosSemidef := by
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same (B := U)
  apply Matrix.PosSemidef.diagonal
  intro j
  exact Complex.nonneg_iff.mpr ⟨le_min (hγ j) hb, by simp⟩

/-- The upper cap is a proved positive residual, using frame isometry. -/
theorem capped_generator_upper_residual (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    (b • (1 : Matrix H H ℂ) - rawExponent U (fun j => min (γ j) b)).PosSemidef := by
  have hd : realDiagonal (fun j => b - min (γ j) b) =
      b • (1 : Matrix J J ℂ) - realDiagonal (fun j => min (γ j) b) := by
    ext i j
    by_cases hij : i=j <;>
      simp [realDiagonal, hij]
  have hp := (C149.TwoEigenvalueBonus.frame_complement_posSemidef U hU).smul hb
  have hq : (realDiagonal (fun j => b - min (γ j) b)).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (min_le_right _ _), by simp⟩
  have hsum := hp.add (hq.mul_mul_conjTranspose_same U)
  have heq : b • (1 : Matrix H H ℂ) - rawExponent U (fun j => min (γ j) b) =
      b • (1 - U * Uᴴ) + U * realDiagonal (fun j => b - min (γ j) b) * Uᴴ := by
    rw [hd]
    unfold rawExponent realDiagonal
    simp only [smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    module
  rw [heq]
  exact hsum

/-- Every ordinary eigenvalue of U diag(min gamma cap) U* lies in [0,cap].
No active-rank, nonempty-type, real-frame or separated-rate premise is used. -/
theorem capped_generator_spectral_bounds
    (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (hγ : ∀ j, 0 ≤ γ j) (b : ℝ) (hb : 0 ≤ b) :
    let hG := cappedGeneratorHermitian U γ b
    (∀ i, 0 ≤ hG.eigenvalues i) ∧ (∀ i, hG.eigenvalues i ≤ b) := by
  dsimp only
  let G := rawExponent U (fun j => min (γ j) b)
  let hG : G.IsHermitian := cappedGeneratorHermitian U γ b
  have hpos : G.PosSemidef := capped_generator_posSemidef U γ hγ b hb
  have hres : (b • (1 : Matrix H H ℂ) - G).PosSemidef :=
    capped_generator_upper_residual U hU γ b hb
  constructor
  · exact hpos.eigenvalues_nonneg
  · intro i
    let E := hG.eigenvectorUnitary
    have hdiag : (E : Matrix H H ℂ)ᴴ * G * E = realDiagonal hG.eigenvalues := by
      simpa only [conjStarAlgAut_star_apply, realDiagonal, Function.comp_def,
        star_eq_conjTranspose, E, RCLike.ofReal_eq_complex_ofReal] using
        hG.conjStarAlgAut_star_eigenvectorUnitary
    have hp := hres.conjTranspose_mul_mul_same (E : Matrix H H ℂ)
    have heq : (E : Matrix H H ℂ)ᴴ * (b • (1 : Matrix H H ℂ) - G) * E =
        b • (1 : Matrix H H ℂ) - realDiagonal hG.eigenvalues := by
      rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        show (E : Matrix H H ℂ)ᴴ * E = 1 from coe_star_mul_self E, hdiag]
    rw [heq] at hp
    have hi := hp.diag_nonneg (i := i)
    simpa [realDiagonal] using hi

/-- The complete two-label physical rate list is bounded by the larger cap.
The closed alpha=beta endpoint, zero caps and empty active frames are included. -/
theorem capped_full_rates_bounds
    {J₀ J₁ : Type*} [Fintype J₀] [DecidableEq J₀]
    [Fintype J₁] [DecidableEq J₁]
    (U₀ : Matrix H J₀ ℂ) (U₁ : Matrix H J₁ ℂ)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (γ₀ : J₀ → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 ≤ γ₀ j) (hγ₁ : ∀ j, 0 ≤ γ₁ j)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    (∀ i, 0 ≤ cappedFullRates U₀ U₁ γ₀ γ₁ α β i) ∧
      (∀ i, cappedFullRates U₀ U₁ γ₀ γ₁ α β i ≤ β) := by
  obtain ⟨h₀lo,h₀hi⟩ := capped_generator_spectral_bounds U₀ hU₀ γ₀ hγ₀ β
    (hα.trans hαβ)
  obtain ⟨h₁lo,h₁hi⟩ := capped_generator_spectral_bounds U₁ hU₁ γ₁ hγ₁ α hα
  constructor
  · intro i
    cases i with
    | inl i => exact h₀lo i
    | inr i => exact h₁lo i
  · intro i
    cases i with
    | inl i => exact h₀hi i
    | inr i => exact (h₁hi i).trans hαβ

end C149.DRE41.CappedSpectrum
