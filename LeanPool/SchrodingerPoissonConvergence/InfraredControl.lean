/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.Spectrum

/-! # Uniform slow-time response with an integrable low-frequency pole -/

@[expose] public section

namespace C19SchrodingerPoisson

open Complex MeasureTheory Filter C19Core.CoarseGraining
open scoped Topology
noncomputable section

/-- A finite-time bound stays valid even when the two roots coincide. -/
theorem gap_free_driven_mode_bound {z w : ℂ} {u f : ℕ → ℂ} {R : ℝ}
    (roots : z * w = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (evolution : DrivenMode z w u f) (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hf : ∀ n, ‖f n‖ ≤ R) (n : ℕ) :
    ‖u n‖ ≤ (n : ℝ) * ((n : ℝ) - 1) * R / 2 := by
  have hfreq0 : frequencyDifference z u 0 = 0 := by
    simp [frequencyDifference, hu0, hu1]
  induction n with
  | zero => simp [hu0]
  | succ n ih =>
    have hfreq := frequency_difference_bound roots hw evolution hf n
    rw [hfreq0, norm_zero, zero_add] at hfreq
    have hreconstruct : u (n + 1) = z * u n + frequencyDifference z u n := by
      unfold frequencyDifference
      ring
    rw [hreconstruct]
    calc
      _ ≤ ‖z * u n‖ + ‖frequencyDifference z u n‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul, hz, one_mul, Nat.cast_add, Nat.cast_one]
        exact (add_le_add ih hfreq).trans_eq (by ring)

theorem regulator_mode_slow_time_gap_free {h eps T M K : ℝ}
    (hh : 0 < h) (he : 0 < eps) (hK : 0 ≤ K) (hCFL : h ^ 2 * K ≤ 2)
    (hM : 0 ≤ M) {u f : ℕ → ℂ}
    (evolves : ∀ j, u (j + 2) =
      (2 - ((h ^ 2 * K : ℝ) : ℂ)) * u (j + 1) - u j + f j)
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hf : ∀ j, ‖f j‖ ≤ h ^ 2 * eps ^ 6 * M)
    {n : ℕ} (hn : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖u n‖ / eps ^ 2 ≤ (T ^ 2 / 2) * M := by
  let z := harmonicPhaseStep h K
  have hst : 0 ≤ centeredPhaseRateSq h K := by
    unfold centeredPhaseRateSq
    exact mul_nonneg hK (by linarith)
  have hzsq : normSq z = 1 := (harmonicPhaseStep_laws h K hst).1
  have hz : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hzsq
    nlinarith [norm_nonneg z]
  have hroot : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, hzsq, ofReal_one]
  have ht : z + star z = 2 - ((h ^ 2 * K : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
      ring
    · simp [z, harmonicPhaseStep, pow_two, Complex.mul_re, Complex.mul_im]
  have hrec : DrivenMode z (star z) u f := by
    intro j
    rw [ht]
    exact evolves j
  have hb := gap_free_driven_mode_bound hroot hz (by simpa only [norm_star] using hz)
    hrec hu0 hu1 hf n
  have hs : ((n : ℝ) * h * eps ^ 2) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  apply (div_le_iff₀ (sq_pos_of_pos he)).2
  calc
    ‖u n‖ ≤ (n : ℝ) * ((n : ℝ) - 1) * (h ^ 2 * eps ^ 6 * M) / 2 := hb
    _ ≤ (n : ℝ) * (n : ℝ) * (h ^ 2 * eps ^ 6 * M) / 2 := by gcongr; linarith
    _ = ((n : ℝ) * h * eps ^ 2) ^ 2 * (M * eps ^ 2 / 2) := by ring
    _ ≤ T ^ 2 * (M * eps ^ 2 / 2) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

/-- Take the better of the finite-time and nonzero-frequency estimates. A
shrinking interval near zero requires no fixed spectral gap. -/
def infraredEnvelope (T eps : ℝ) (M : Momentum → ℝ) (k : Momentum) : ℝ :=
  min (T ^ 2 / 2) (2 * T * Real.pi * eps / ‖k‖) * M k

private theorem infrared_envelope_integrable {T eps : ℝ} (hT : 0 ≤ T) (he : 0 ≤ eps)
    {M : Momentum → ℝ} (hM : ∀ k, 0 ≤ M k) (hi : Integrable M) :
    Integrable (infraredEnvelope T eps M) := by
  have hmult : Measurable (fun k : Momentum =>
      min (T ^ 2 / 2) (2 * T * Real.pi * eps / ‖k‖)) := by fun_prop
  apply (hi.const_mul (T ^ 2 / 2)).mono'
    (hmult.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact Eventually.of_forall fun k => by
    change ‖infraredEnvelope T eps M k‖ ≤ _
    have hp : 0 ≤ infraredEnvelope T eps M k := by
      unfold infraredEnvelope
      exact mul_nonneg (le_min (by positivity) (by positivity)) (hM k)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hM k)

/-- An L¹ forcing envelope is enough for the full Fourier synthesis. This
also permits a local inverse-square pole in dimension three. -/
theorem regulator_synthesis_integrable_source {h eps T : ℝ}
    (hh : 0 < h) (hhmax : h ≤ 1 / 16) (he : 0 < eps) (hT : 0 ≤ T)
    (u f : Momentum → ℕ → ℂ) (M : Momentum → ℝ) (phase : Momentum → ℂ)
    (hM : ∀ k, 0 ≤ M k) (hphase : ∀ k, ‖phase k‖ = 1)
    (hint : Integrable M)
    (evolves : ∀ k ∈ frequencyCube eps, ∀ j, u k (j + 2) =
      (2 - ((h ^ 2 * regulatorSymbol (eps • k) : ℝ) : ℂ)) * u k (j + 1) - u k j + f k j)
    (hu0 : ∀ k, u k 0 = 0) (hu1 : ∀ k, u k 1 = 0)
    (hf : ∀ k ∈ frequencyCube eps, ∀ j, ‖f k j‖ ≤ h ^ 2 * eps ^ 6 * M k)
    {n : ℕ} (ht : (n : ℝ) * h * eps ^ 2 ≤ T) :
    ‖∫ k in frequencyCube eps, phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤
      ∫ k, infraredEnvelope T eps M k := by
  have hrest : volume.restrict (frequencyCube eps) ≤ volume := Measure.restrict_le_self
  have hmajor := infrared_envelope_integrable hT he.le hM hint
  have hnonneg (k : Momentum) : 0 ≤ infraredEnvelope T eps M k := by
    unfold infraredEnvelope
    exact mul_nonneg (le_min (by positivity) (by positivity)) (hM k)
  have hpoint : ∀ᵐ k ∂volume.restrict (frequencyCube eps),
      ‖phase k * (u k n / (eps : ℂ) ^ 2)‖ ≤ infraredEnvelope T eps M k := by
    have hcube : MeasurableSet (frequencyCube eps) :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    filter_upwards [ae_restrict_mem hcube,
      ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum))] with k hk hk0
    rw [norm_mul, hphase, one_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos he]
    have hK : 0 ≤ regulatorSymbol (eps • k) :=
      LeanDirac.c19_transport_symbol_nonnegative _
    have hCFL : h ^ 2 * regulatorSymbol (eps • k) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (regulator_symbol_upper (eps • k)) (sq_nonneg h)).trans
        (by linarith [pow_le_pow_left₀ hh.le hhmax 2])
    have h1 := regulator_mode_slow_time_gap_free hh he hK hCFL (hM k)
      (evolves k hk) (hu0 k) (hu1 k) (hf k hk) ht
    have h2 := regulator_mode_inverse_radius hh hhmax he hT (hM k) k hk hk0
      (evolves k hk) (hu0 k) (hu1 k) (hf k hk) ht
    have h2' : ‖u k n‖ / eps ^ 2 ≤ (2 * T * Real.pi * eps / ‖k‖) * M k := by
      convert h2 using 1
      ring
    unfold infraredEnvelope
    by_cases hs : T ^ 2 / 2 ≤ 2 * T * Real.pi * eps / ‖k‖
    · rw [min_eq_left hs]
      exact h1
    · rw [min_eq_right (le_of_not_ge hs)]
      exact h2'
  exact (norm_integral_le_of_norm_le (hmajor.mono_measure hrest) hpoint).trans
    (integral_mono_measure hrest (Eventually.of_forall hnonneg) hmajor)

/-- The same scalar bound works at every site and every time on the slow
interval. Its value tends to zero with a fixed integrable envelope. -/
theorem infrared_envelope_tends_to_zero (T : ℝ) (hT : 0 ≤ T)
    (M : Momentum → ℝ) (hM : ∀ k, 0 ≤ M k) (hi : Integrable M) :
    Tendsto (fun eps : ℝ => ∫ k, infraredEnvelope T eps M k) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  have hE : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, 0 < eps := eventually_mem_nhdsWithin
  have hB : Integrable (fun k => (T ^ 2 / 2) * M k) := hi.const_mul _
  have hm : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, AEStronglyMeasurable (infraredEnvelope T eps M) :=
    hE.mono fun _ he => (infrared_envelope_integrable hT he.le hM hi).aestronglyMeasurable
  have hb : ∀ᶠ eps : ℝ in 𝓝[Set.Ioi 0] 0, ∀ᵐ k,
      ‖infraredEnvelope T eps M k‖ ≤ (T ^ 2 / 2) * M k := hE.mono fun eps he => by
    exact Eventually.of_forall fun k => by
      have hp : 0 ≤ infraredEnvelope T eps M k := by
        unfold infraredEnvelope
        exact mul_nonneg (le_min (by positivity) (by positivity)) (hM k)
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hM k)
  have hl : ∀ᵐ k ∂volume, Tendsto (fun eps => infraredEnvelope T eps M k)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((0 : Momentum → ℝ) k)) := by
    exact Eventually.of_forall fun k => by
      have hc : Continuous (fun eps : ℝ => infraredEnvelope T eps M k) := by
        unfold infraredEnvelope
        fun_prop
      have hw : ContinuousWithinAt (fun eps : ℝ => infraredEnvelope T eps M k)
          (Set.Ioi 0) 0 := hc.continuousWithinAt
      have hv : infraredEnvelope T 0 M k = 0 := by
        simp [infraredEnvelope, min_eq_right (show 0 ≤ T ^ 2 / 2 by positivity)]
      simpa only [ContinuousWithinAt, hv, Pi.zero_apply] using hw
  simpa using tendsto_integral_filter_of_dominated_convergence _ hm hb hB hl

end
end C19SchrodingerPoisson
