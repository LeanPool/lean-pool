/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Array.White.Fourier
public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Bridge.Pullback

/-!
# Translation of the half-cube white-noise series

An integer coordinate translation shifts the half-cube index by twice the
translation vector. Frequencies and real/imaginary labels are preserved.
-/

public section

open IsotropicVariance Infra.WhiteNoise Paper.Proofs.Bridge TopologicalSpace
open scoped Distributions

namespace FPPFluctuations.Array

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Translation in the chosen orthonormal coordinates. -/
noncomputable def whiteGridShift (v : Coord E → ℤ) : E ≃ᵃⁱ[ℝ] E :=
  AffineIsometryEquiv.constVAdd ℝ E (whiteGridVector v)

theorem whiteGridShift_apply (v : Coord E → ℤ) (x : E) :
    whiteGridShift v x = x + whiteGridVector v := add_comm _ _

/-- Reindex the half-cubes under an integer grid translation. -/
@[expose] def whiteIndexShift (v : Coord E → ℤ) : NoiseIndex E ≃ NoiseIndex E :=
  (Equiv.addRight (v + v)).prodCongr (Equiv.refl _)

omit [FiniteDimensional ℝ E] in
theorem whiteIndexShift_apply (v : Coord E → ℤ) (j : NoiseIndex E) :
    whiteIndexShift v j = (j.1 + (v + v), j.2) := rfl

theorem cubeBump_whiteIndexShift (v z : Coord E → ℤ) (x : E) :
    cubeBump (z + (v + v)) (whiteGridShift v x) = cubeBump z x := by
  unfold cubeBump
  refine Finset.prod_congr rfl fun i _ => congrArg sqBump ?_
  simp only [whiteGridShift_apply, coord_add_whiteGridVector, Pi.add_apply, Int.cast_add]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem noiseCoeff_whiteIndexShift (v : Coord E → ℤ) (ψ : E → ℝ) (j : NoiseIndex E) :
    noiseCoeff ψ (whiteIndexShift v j) = noiseCoeff (ψ ∘ whiteGridShift v) j := by
  have hc : localCoeff (j.1 + (v + v)) j.2.1 ψ =
      localCoeff j.1 j.2.1 (ψ ∘ whiteGridShift v) := by
    unfold localCoeff
    rw [← fourierCoeff_comp_add_whiteGridVector j.2.1 v]
    apply fourierCoeff_congr
    intro x
    rw [← whiteGridShift_apply, cubeBump_whiteIndexShift]
    rfl
  simp only [noiseCoeff, whiteIndexShift_apply, hc]

theorem noise_of_whiteIndexShift (v : Coord E → ℤ) {ω η : NoiseIndex E → ℝ}
    (hω : ω ∈ goodSet) (hη : η ∈ goodSet) (h : ∀ j, η (whiteIndexShift v j) = ω j) :
    noise η = whiteAct (whiteGridShift v) (noise ω) := by
  apply ContinuousLinearMap.ext
  intro φ
  change noiseValue η φ = noiseValue ω (pullbackCLM (whiteGridShift v) φ)
  rw [noiseValue_of_mem hη, noiseValue_of_mem hω, ← (whiteIndexShift v).tsum_eq]
  congr 1
  funext j
  rw [h, noiseCoeff_whiteIndexShift]
  rfl

end FPPFluctuations.Array
