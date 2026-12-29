/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19Wigner.LongWave

/-! # The free Wigner streaming multiplier and its centered-time correction -/

@[expose] public section

open LeanDirac Complex ComplexConjugate Filter Set C19SpeedLimit
open scoped Topology

namespace C19Wigner

noncomputable section

/-- The coefficient of squared momentum at fixed native timestep. -/
def kineticCoefficient (h : ℝ) : ℝ := 12 * restSlope h

/-- Euclidean inner product in the momentum chart. -/
def momentumDot (k q : LatticeMomentum) : ℝ := ∑ i, k i * q i

theorem kineticCoefficient_eq {h : ℝ} (hs : StableBand h) :
    kineticCoefficient h = 6 / (19 * Real.sqrt (1 - 361 * h ^ 2 / 4)) := by
  have hx : h ^ 2 * 361 < 4 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425) (sq_nonneg h)).trans_lt hs.2
  have hy : 0 < 1 - 361 * h ^ 2 / 4 := by linarith [mul_comm (361 : ℝ) (h ^ 2)]
  have hid : 1 - (1 - h ^ 2 * 361 / 2) ^ 2 =
      (19 * h)^2 * (1 - 361 * h ^ 2 / 4) := by ring
  have hh : 0 ≤ 19 * h := mul_nonneg (by norm_num) hs.1.le
  unfold kineticCoefficient restSlope
  rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hh]
  field_simp [hs.1.ne', (Real.sqrt_pos.2 hy).ne']
  norm_num

/-- As the native time step is refined, the Wigner streaming coefficient
recovers the independently derived free Schrödinger coefficient 6/19. -/
theorem kineticCoefficient_small_step :
    Tendsto kineticCoefficient (𝓝[>] (0 : ℝ)) (𝓝 (6 / 19)) := by
  have hc : ContinuousAt (fun h : ℝ => 6 / (19 * Real.sqrt (1 - 361 * h ^ 2 / 4))) 0 := by
    apply ContinuousAt.div continuousAt_const
    · fun_prop
    · norm_num
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < 1 / 25 := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (by norm_num)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  apply (show Tendsto (fun h : ℝ => 6 / (19 * Real.sqrt (1 - 361 * h ^ 2 / 4)))
    (𝓝[>] (0 : ℝ)) (𝓝 (6 / 19)) by simpa using hlim).congr'
  filter_upwards [hsmall, hpos] with h hh hp
  apply (kineticCoefficient_eq (h := h) ⟨hp, ?_⟩).symm
  have hsq : h ^ 2 < (1 / 25 : ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.2 hh) (show 0 < h + 1/25 by positivity)]
  nlinarith

/-- The beat of the two momentum endpoints has the free streaming symbol
at long wavelength. The full spatial wave number of the beat is twice q. -/
theorem centered_beat_long_wave {h : ℝ} (hs : StableBand h) (k q : LatticeMomentum) :
    Tendsto (fun ε : ℝ => (frequency h (nativeRate (fun i => ε * (k i + q i))) -
      frequency h (nativeRate (fun i => ε * (k i - q i)))) / ε ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (4 * kineticCoefficient h * momentumDot k q)) := by
  have hplus := native_frequency_long_wave hs (fun i => k i + q i)
  have hminus := native_frequency_long_wave hs (fun i => k i - q i)
  have he : (12 * restSlope h) * momentumSq (fun i => k i + q i) -
      (12 * restSlope h) * momentumSq (fun i => k i - q i) =
      4 * kineticCoefficient h * momentumDot k q := by
    unfold kineticCoefficient momentumSq momentumDot
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [show ∀ i : Fin 3, (k i + q i)^2 - (k i - q i)^2 = 4 * (k i * q i) by
      intro i; ring, ← Finset.mul_sum]
    ring
  rw [← he]
  apply (hplus.sub hminus).congr'
  exact Eventually.of_forall fun ε => by
    dsimp only
    rw [← sub_div]
    congr 1
    ring

/-- In the conventional e^(−iωt) time-phase convention, the
limiting Wigner beat translates at velocity twice the kinetic coefficient
times the mean momentum. This theorem is a symbol limit, uniform neither
over arbitrary packets nor over unbounded slow times. -/
theorem wigner_streaming_multiplier {h : ℝ} (hs : StableBand h) (k q : LatticeMomentum)
    (time : ℝ → ℝ) {τ : ℝ} (htime : Tendsto time (𝓝[≠] (0 : ℝ)) (𝓝 τ)) :
    Tendsto (fun ε : ℝ => Complex.exp
      (-I * (time ε : ℂ) * ((((frequency h (nativeRate (fun i => ε * (k i + q i))) -
        frequency h (nativeRate (fun i => ε * (k i - q i)))) / ε ^ 2 : ℝ) : ℂ))))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (Complex.exp (-I * (τ : ℂ) *
         ((4 * kineticCoefficient h * momentumDot k q : ℝ) : ℂ)))) := by
  have hc := continuous_ofReal.continuousAt.tendsto.comp htime
  have hb := continuous_ofReal.continuousAt.tendsto.comp (centered_beat_long_wave hs k q)
  exact Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul hc).mul hb)

end
end C19Wigner
