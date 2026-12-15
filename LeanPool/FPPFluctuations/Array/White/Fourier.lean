/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.WhiteNoise.Construction
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.WhiteNoiseProps.Motion

/-!
# Integer translations of white-noise coefficients

The Fourier characters are periodic in the chosen orthonormal coordinates.
On the summability set the Gaussian series is linear in its sample.
-/

public section

open IsotropicVariance Infra.WhiteNoise MeasureTheory TopologicalSpace
open scoped Distributions

namespace FPPFluctuations.Array

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spatial vector with the specified integer orthonormal coordinates. -/
noncomputable def whiteGridVector (v : Coord E → ℤ) : E :=
  (coordBasis E).repr.symm (WithLp.toLp 2 fun i => (v i : ℝ))

theorem coord_whiteGridVector (v : Coord E → ℤ) (i : Coord E) :
    coord (whiteGridVector v) i = (v i : ℝ) := by
  simp [coord, whiteGridVector]

theorem coord_add_whiteGridVector (v : Coord E → ℤ) (x : E) (i : Coord E) :
    coord (x + whiteGridVector v) i = coord x i + (v i : ℝ) := by
  rw [← coordCLM_apply, map_add, Pi.add_apply, coordCLM_apply, coordCLM_apply,
    coord_whiteGridVector]

theorem fourierChar_add_whiteGridVector (k v : Coord E → ℤ) (x : E) :
    fourierChar k (x + whiteGridVector v) = fourierChar k x := by
  let n : ℤ := -(∑ i, k i * v i)
  have hphase : fourierPhase k (whiteGridVector v) = (n : ℝ) * (2 * Real.pi) := by
    rw [fourierPhase_apply]
    simp only [coord_whiteGridVector, n, Int.cast_neg, Int.cast_sum, Int.cast_mul]
    ring
  unfold fourierChar
  rw [map_add, Complex.ofReal_add, add_mul, Complex.exp_add, hphase]
  have h : ((↑((n : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable [MeasurableSpace E] [BorelSpace E]

theorem fourierCoeff_comp_add_whiteGridVector (k v : Coord E → ℤ) (ψ : E → ℝ) :
    Infra.WhiteNoise.fourierCoeff k (fun x => ψ (x + whiteGridVector v)) =
      Infra.WhiteNoise.fourierCoeff k ψ := by
  unfold Infra.WhiteNoise.fourierCoeff
  simpa only [fourierChar_add_whiteGridVector] using
    (integral_add_right_eq_self (fun x => ψ x • fourierChar k x) (whiteGridVector v))

theorem noise_add_of_mem_goodSet {ω η : NoiseIndex E → ℝ} (hω : ω ∈ goodSet)
    (hη : η ∈ goodSet) : noise (ω + η) = noise ω + noise η := by
  have hsum : ω + η ∈ goodSet := fun z =>
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (abs_nonneg _) (cubeWeight_nonneg z j))
      (fun j => by
        change |ω j + η j| * cubeWeight z j ≤ _
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (abs_add_le ..) (cubeWeight_nonneg z j))
      ((hω z).add (hη z))
  apply ContinuousLinearMap.ext
  intro φ
  change noiseValue (ω + η) φ = noiseValue ω φ + noiseValue η φ
  rw [noiseValue_of_mem hsum, noiseValue_of_mem hω, noiseValue_of_mem hη]
  simpa only [Pi.add_apply, mul_add] using
    (summable_noiseCoeff_mul_of_contDiff φ.contDiff φ.hasCompactSupport hω).tsum_add
      (summable_noiseCoeff_mul_of_contDiff φ.contDiff φ.hasCompactSupport hη)

theorem noise_smul_of_mem_goodSet (c : ℝ) {ω : NoiseIndex E → ℝ} (hω : ω ∈ goodSet) :
    noise (c • ω) = c • noise ω := by
  have hc : c • ω ∈ goodSet := fun z =>
    ((hω z).mul_left |c|).congr fun j => by
      change _ = |c * ω j| * cubeWeight z j
      rw [abs_mul, mul_assoc]
  apply ContinuousLinearMap.ext
  intro φ
  change noiseValue (c • ω) φ = c * noiseValue ω φ
  rw [noiseValue_of_mem hc, noiseValue_of_mem hω, ← tsum_mul_left]
  congr 1
  funext j
  change _ * (c * _) = _
  ring

end FPPFluctuations.Array
