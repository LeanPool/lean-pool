/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.Profile

/-! C19 superoscillation: Native estimates. -/

@[expose] public section

open Complex C19Wigner C19Talbot C19SpeedLimit Filter
open scoped Topology

namespace Superoscillation
noncomputable section

/-- Sample the identical preparation at a committed tick and a rounded detector site. -/
def observation (L N : ℕ) [NeZero L] (h : ℝ) (n : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  nativeEnvelope L h (harmonic N) (coefficient N) n j
    (Moshinsky.detectorSite L (1 / (N : ℝ)) x)

theorem detector_error (L : ℕ) [NeZero L] {N : ℕ} (hN : 0 < N) (x : ℝ) :
    |(N : ℝ) * (gridSpacing L * (Moshinsky.detectorSite L (1 / (N : ℝ)) x : ℤ)) - x| ≤
      N * gridSpacing L := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  have hdiv (a : ℝ) : a / (1 / (N : ℝ)) = N * a := by
    field_simp [hp.ne']
  simpa only [Moshinsky.physicalLocation, hdiv] using
    (Moshinsky.detectorSite_error (step := 1 / (N : ℝ)) (by positivity) L x)

/-- Tick zero agrees exactly with the analytic packet at the sampled coordinate. -/
theorem observation_zero (L : ℕ) [NeZero L] {N : ℕ} (hN : 0 < N)
    {h : ℝ} (hs : StableBand h) (j : Fin 2) (x : ℝ) :
    observation L N h 0 j x =
      profile N ((N : ℝ) * (gridSpacing L * (Moshinsky.detectorSite L (1 / (N : ℝ)) x : ℤ))) := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [observation, nativeEnvelope_sum L hs]
  unfold profile initialPacket
  rw [mul_comm (N : ℝ), mul_div_cancel_right₀ _ hp]
  simp [slowTick, unitPhase]

/-- Weighted exact frequency sensitivity of the same prepared spectrum. -/
def durationWeight (L N : ℕ) (h : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), ‖coefficient N i‖ *
    |scaledRate h (gridSpacing L) (realMode (axisMode (harmonic N i)))|

theorem durationWeight_nonneg (L N : ℕ) (h : ℝ) : 0 ≤ durationWeight L N h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)

/-- No continuum approximation is needed to bound how far the pattern has
changed between the launch and any specified integer tick. -/
theorem observation_drift (L : ℕ) [NeZero L] (N : ℕ) {h : ℝ} (hs : StableBand h)
    (n : ℕ) (j : Fin 2) (x : ℝ) :
    ‖observation L N h n j x - observation L N h 0 j x‖ ≤
      slowTick h (gridSpacing L) n * durationWeight L N h := by
  have ht : 0 ≤ slowTick h (gridSpacing L) n := by
    unfold slowTick
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hzero : slowTick h (gridSpacing L) 0 = 0 := by simp [slowTick]
  simp only [observation, nativeEnvelope_sum L hs, hzero, zero_mul]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  unfold durationWeight
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul, unitPhase_norm, mul_one]
  have hb := unitPhase_sub_le
    ((n : ℝ) * (h * gridSpacing L ^ 2) *
      scaledRate h (gridSpacing L) (realMode (axisMode (harmonic N i)))) 0
  change ‖unitPhase (slowTick h (gridSpacing L) n * _) - unitPhase 0‖ ≤
    |slowTick h (gridSpacing L) n * _ - 0| at hb
  rw [sub_zero, abs_mul, abs_of_nonneg ht] at hb
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring)

/-- Finite spatial sampling and actual elapsed ticks contribute separately
to the error. The comparison keeps one packet for the whole window. -/
theorem actual_tick_bound (L : ℕ) [NeZero L] {N : ℕ} (hN : 0 < N)
    {h X : ℝ} (hs : StableBand h) (n : ℕ) (j : Fin 2) {x : ℝ}
    (hx : |x| ≤ X) (hgrid : N * gridSpacing L ≤ 1)
    (hwindow : 2 * (X + 1) ≤ (N : ℝ)) :
    ‖observation L N h n j x - unitPhase (2*x)‖ ≤
      (6 * (X + 1)^2 / N) * Real.exp (6 * (X + 1)^2 / N) +
      2 * N * gridSpacing L + slowTick h (gridSpacing L) n * durationWeight L N h := by
  let y := (N : ℝ) * (gridSpacing L * (Moshinsky.detectorSite L (1 / (N : ℝ)) x : ℤ))
  have hy := detector_error L hN x
  change |y - x| ≤ _ at hy
  have hyX : |y| ≤ X + 1 := calc
    |y| ≤ |y - x| + |x| := by simpa [sub_add_cancel] using abs_add_le (y - x) x
    _ ≤ X + 1 := by linarith
  have ha := short_ripple_bound hN hwindow hyX
  have hb : ‖unitPhase (2*y) - unitPhase (2*x)‖ ≤ 2 * N * gridSpacing L := by
    refine (unitPhase_sub_le _ _).trans ?_
    rw [show 2*y - 2*x = 2 * (y - x) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hy]
  have hc := (norm_sub_le_norm_sub_add_norm_sub (profile N y) (unitPhase (2*y))
    (unitPhase (2*x))).trans (add_le_add ha hb)
  rw [← observation_zero L hN hs] at hc
  exact (norm_sub_le_norm_sub_add_norm_sub _ (observation L N h 0 j x) _).trans
    ((add_le_add (observation_drift L N hs n j x) hc).trans_eq (by ring))

theorem durationWeight_le (L N : ℕ) (h : ℝ) :
    durationWeight L N h ≤ envelopeError h (gridSpacing L) (harmonic N) (coefficient N) +
      clockWeight h (harmonic N) (coefficient N) := by
  unfold durationWeight envelopeError clockWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let r := scaledRate h (gridSpacing L) (realMode (axisMode (harmonic N i)))
  let k := kineticCoefficient h * (harmonic N i : ℝ)^2
  have hb := abs_add_le (r - k) k
  rw [sub_add_cancel] at hb
  exact hb

/-- For any bounded detector window, a fixed packet with twice-cutoff
ripples persists for a positive resolved slow-time interval on all
sufficiently fine periodic grids. The detector uses actual committed ticks. -/
theorem native_superoscillations {h : ℝ} (hs : StableBand h) (X : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ (N L₀ : ℕ) (T : ℝ), 0 < N ∧ 0 < T ∧ 2 * N < L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ τ ∈ Set.Icc 0 T,
        ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          ‖observation L N h (atTick h (gridSpacing L) τ) j x - unitPhase (2*x)‖ < η := by
  obtain ⟨N, hN, hwindow, hprofile⟩ := exists_short_ripple_profile (X + 1)
    (show 0 < η / 3 by positivity)
  let K := clockWeight h (harmonic N) (coefficient N)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)
  let T := (η / 3) / (1 + K)
  have hT : 0 < T := div_pos (by positivity) (by linarith)
  have hspace : Tendsto (fun L : ℕ => 2 * (N : ℝ) * gridSpacing L) atTop (𝓝 0) := by
    simpa [gridSpacing] using (tendsto_const_nhds (x := 2 * (N : ℝ))).mul
      (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi))
  have hspace' := hspace.eventually (Iio_mem_nhds (show 0 < min 1 (η/3) by positivity))
  have hclock := (envelopeError_tendsto hs (harmonic N) (coefficient N)).eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (hspace'.and (hclock.and (eventually_gt_atTop (2 * N))))
  have ha := (hL₀ L₀ le_rfl).2.2
  refine ⟨N, L₀, T, hN, hT, ha, fun L _ hL τ hτ x hx j => ?_⟩
  obtain ⟨hg, hk, _⟩ := hL₀ L hL
  have hg₁ : 2 * (N : ℝ) * gridSpacing L < 1 := hg.trans_le (min_le_left _ _)
  have hgη : 2 * (N : ℝ) * gridSpacing L < η / 3 := hg.trans_le (min_le_right _ _)
  have hw := (durationWeight_le L N h).trans
    (show envelopeError h (gridSpacing L) (harmonic N) (coefficient N) + K ≤ 1 + K by linarith)
  let n := atTick h (gridSpacing L) τ
  have ht := ((slowTick_floor_error hs.1 (gridSpacing_pos L).ne' hτ.1).1).trans hτ.2
  have ht₀ : 0 ≤ slowTick h (gridSpacing L) n := by
    unfold slowTick
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hprod : slowTick h (gridSpacing L) n * durationWeight L N h ≤ η / 3 := calc
    _ ≤ T * (1 + K) :=
      mul_le_mul ht hw (durationWeight_nonneg _ _ _) hT.le
    _ = η / 3 := div_mul_cancel₀ _ (by linarith)
  have herr := actual_tick_bound L hN hs n j hx (by linarith) hwindow
  linarith only [herr, hprod, hgη, hprofile]

end
end Superoscillation
