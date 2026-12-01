/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149DRE41TwoLabelFixedModel
public import LeanPool.C149.C149ClippedInputCost
public import LeanPool.C149.C149DRE41SortedOutputLog

/-! C149 DRE41–44: exact per-time full spectral representation of the
arbitrary crossed-floor physical output model. The finite-time reference
blocks may be singular and the eigenframes may vary arbitrarily with time.
This does not claim a convergent frame, threshold projection, Y_G(C), or
physical output profile. -/

@[expose] public section


noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder

namespace C149.DRE44.MovingCrossedSpectrum
open C149.DRE41.TwoLabelFixedModel C149.DRE41.NoisyOutputOrder
open C149.DRE41.InputLog C149.DRE41.PhysicalWitness
open C149.ClippedInputCost C003B.QuantumEntropy C149.DRE41.OutputLog

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Every positive block is exactly its full spectral exponential model,
with rates derived from its own strictly positive eigenvalues. -/
theorem positive_block_exponential_spectral {B : Matrix H H ℂ}
    (hB : B.PosDef) {T : ℝ} (hT : 0 < T) :
    B = spectralState hB.isHermitian.eigenvectorUnitary
      (fun i => Real.exp (-T * (-Real.log (hB.isHermitian.eigenvalues i) / T))) := by
  have hrate (i : H) :
      Real.exp (-T * (-Real.log (hB.isHermitian.eigenvalues i) / T)) =
        hB.isHermitian.eigenvalues i := by
    have hp := hB.eigenvalues_pos i
    have hs : -T * (-Real.log (hB.isHermitian.eigenvalues i) / T) =
        Real.log (hB.isHermitian.eigenvalues i) := by
      field_simp [hT.ne']
    rw [hs, Real.exp_log hp]
  have hspec : B = (hB.isHermitian.eigenvectorUnitary : Matrix H H ℂ) *
      realDiagonal hB.isHermitian.eigenvalues *
      (hB.isHermitian.eigenvectorUnitary : Matrix H H ℂ)ᴴ := by
    simpa [realDiagonal, Function.comp_def, star_eq_conjTranspose,
      Unitary.conjStarAlgAut_apply] using hB.isHermitian.spectral_theorem
  calc
    B = spectralState hB.isHermitian.eigenvectorUnitary
          hB.isHermitian.eigenvalues := by
          simpa only [spectralState, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
            using hspec
    _ = spectralState hB.isHermitian.eigenvectorUnitary
          (fun i => Real.exp (-T * (-Real.log (hB.isHermitian.eigenvalues i) / T))) := by
          congr 1
          funext i
          exact (hrate i).symm

/-- The actual crossed additive floors are exactly one two-label full
spectral model at every positive T. The frame is allowed to change with T;
no nonzero-gap or generic-spectrum premise is needed. -/
theorem crossed_floor_exact_spectral
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (A₀ A₁ : Matrix H H ℂ) (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) (hT : 0 < T) :
    let B₀ := additiveFloor A₀ β T
    let B₁ := additiveFloor A₁ α T
    let hB₀ := additive_floor_posDef hA₀ β T
    let hB₁ := additive_floor_posDef hA₁ α T
    frame V * blockState B₀ B₁ * (frame V)ᴴ =
      frame V * spectralState
        (blockUnitary hB₀.isHermitian.eigenvectorUnitary
          hB₁.isHermitian.eigenvectorUnitary)
        (fun i => Real.exp (-T * Sum.elim
          (fun j => -Real.log (hB₀.isHermitian.eigenvalues j) / T)
          (fun j => -Real.log (hB₁.isHermitian.eigenvalues j) / T) i)) *
        (frame V)ᴴ := by
  dsimp only
  let B₀ := additiveFloor A₀ β T
  let B₁ := additiveFloor A₁ α T
  let hB₀ : B₀.PosDef := additive_floor_posDef hA₀ β T
  let hB₁ : B₁.PosDef := additive_floor_posDef hA₁ α T
  have h₀ := positive_block_exponential_spectral hB₀ hT
  have h₁ := positive_block_exponential_spectral hB₁ hT
  change frame V * blockState B₀ B₁ * (frame V)ᴴ = _
  calc
    frame V * blockState B₀ B₁ * (frame V)ᴴ =
        frame V * blockState
          (spectralState hB₀.isHermitian.eigenvectorUnitary
            (fun i => Real.exp (-T * (-Real.log (hB₀.isHermitian.eigenvalues i) / T))))
          (spectralState hB₁.isHermitian.eigenvectorUnitary
            (fun i => Real.exp (-T * (-Real.log (hB₁.isHermitian.eigenvalues i) / T)))) *
          (frame V)ᴴ := by rw [← h₀, ← h₁]
    _ = _ := by
      rw [block_spectral]
      have hf : Sum.elim
          (fun i => Real.exp (-T * (-Real.log (hB₀.isHermitian.eigenvalues i) / T)))
          (fun i => Real.exp (-T * (-Real.log (hB₁.isHermitian.eigenvalues i) / T))) =
          (fun i => Real.exp (-T * Sum.elim
            (fun j => -Real.log (hB₀.isHermitian.eigenvalues j) / T)
            (fun j => -Real.log (hB₁.isHermitian.eigenvalues j) / T) i)) := by
        funext i
        cases i <;> rfl
      rw [hf]

/-- A time-dependent sorting of all physical crossed-floor eigenvalues gives
an exact sorted exponential model at each time. This theorem does not claim
that the sorting permutation or eigenframe converges across times. -/
theorem crossed_floor_sorted_model [Nonempty H]
    (V : Matrix (Fin 2) (Fin 2) ℂ)
    (A₀ A₁ : Matrix H H ℂ) (hA₀ : A₀.PosSemidef) (hA₁ : A₁.PosSemidef)
    (α β T : ℝ) (hT : 0 < T) :
    let B₀ := additiveFloor A₀ β T
    let B₁ := additiveFloor A₁ α T
    let hB₀ := additive_floor_posDef hA₀ β T
    let hB₁ := additive_floor_posDef hA₁ α T
    let ρ : H ⊕ H → ℝ := Sum.elim
      (fun j => -Real.log (hB₀.isHermitian.eigenvalues j) / T)
      (fun j => -Real.log (hB₁.isHermitian.eigenvalues j) / T)
    let E := blockUnitary hB₀.isHermitian.eigenvectorUnitary
      hB₁.isHermitian.eigenvectorUnitary
    let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H:=H)
    let e := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ ρ
    Matrix.reindex e e (frame V * blockState B₀ B₁ * (frame V)ᴴ) =
      exponentialModel (C149.DRE41.SortedOutputLog.sortedRates e₀ ρ)
        (C149.DRE41.SortedOutputLog.reindexUnitary e E)
        (Matrix.reindex e e (frame V)) T := by
  dsimp only
  let B₀ := additiveFloor A₀ β T
  let B₁ := additiveFloor A₁ α T
  let hB₀ : B₀.PosDef := additive_floor_posDef hA₀ β T
  let hB₁ : B₁.PosDef := additive_floor_posDef hA₁ α T
  let ρ : H ⊕ H → ℝ := Sum.elim
    (fun j => -Real.log (hB₀.isHermitian.eigenvalues j) / T)
    (fun j => -Real.log (hB₁.isHermitian.eigenvalues j) / T)
  let E := blockUnitary hB₀.isHermitian.eigenvectorUnitary
    hB₁.isHermitian.eigenvectorUnitary
  let e₀ := C149.DRE41.SortedOutputLog.fullCoordinateEquiv (H:=H)
  let e := C149.DRE41.SortedOutputLog.sortedIndexEquiv e₀ ρ
  have hs := crossed_floor_exact_spectral V A₀ A₁ hA₀ hA₁ α β T hT
  have hmodel : frame V * blockState B₀ B₁ * (frame V)ᴴ =
      frame V * spectralState E (fun i => Real.exp (-T * ρ i)) *
      (frame V)ᴴ := by
    simpa only [B₀, B₁, ρ, E] using hs
  have hreindex := C149.DRE41.SortedOutputLog.spectralModel_reindex
    e E (frame V) ρ T
  change Matrix.reindex e e (frame V * blockState B₀ B₁ * (frame V)ᴴ) = _
  rw [hmodel]
  simpa only [exponentialModel, C149.DRE41.SortedOutputLog.sortedRates,
    Function.comp_apply] using hreindex


end C149.DRE44.MovingCrossedSpectrum
