/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Superoscillation.GeneralCost
public import LeanPool.C19Superoscillation.Diagnostics

/-! C19 superoscillation: GeneralNative estimates. -/

@[expose] public section

open Complex C19Wigner C19Talbot C19SpeedLimit Filter
open scoped Topology

namespace Superoscillation
noncomputable section

/-- Exact native centered-tick readout of the generalized legal band,
using the same rounded physical detector as the original packet. -/
def generalObservation (a : ℝ) (L N : ℕ) [NeZero L] (h : ℝ)
    (n : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  nativeEnvelope L h (harmonic N) (generalCoefficient a N) n j
    (Moshinsky.detectorSite L (1 / (N : ℝ)) x)

/-- At launch, the generalized native readout equals the exact prepared
profile evaluated at the rounded detector site. -/
theorem general_observation_zero (a : ℝ) (L : ℕ) [NeZero L]
    {N : ℕ} (hN : 0 < N) {h : ℝ} (hs : StableBand h)
    (j : Fin 2) (x : ℝ) :
    generalObservation a L N h 0 j x =
      generalProfile a N ((N : ℝ) *
        (gridSpacing L * (Moshinsky.detectorSite L (1 / (N : ℝ)) x : ℤ))) := by
  have hp : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [generalObservation, nativeEnvelope_sum L hs]
  unfold generalProfile initialPacket
  rw [mul_comm (N : ℝ), mul_div_cancel_right₀ _ hp]
  simp [slowTick, unitPhase]

/-- Frequency sensitivity of every generalized spectral component under
the exact native centered time root. -/
def generalDurationWeight (a : ℝ) (L N : ℕ) (h : ℝ) : ℝ :=
  ∑ i : Fin (N + 1), ‖generalCoefficient a N i‖ *
    |scaledRate h (gridSpacing L) (realMode (axisMode (harmonic N i)))|

theorem generalDurationWeight_nonneg (a : ℝ) (L N : ℕ) (h : ℝ) :
    0 ≤ generalDurationWeight a L N h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)

/-- The exact generalized readout drifts at most linearly in elapsed slow
time, with no continuum frequency substituted into its finite-grid phase. -/
theorem general_observation_drift (a : ℝ) (L : ℕ) [NeZero L]
    (N : ℕ) {h : ℝ} (hs : StableBand h)
    (n : ℕ) (j : Fin 2) (x : ℝ) :
    ‖generalObservation a L N h n j x - generalObservation a L N h 0 j x‖ ≤
      slowTick h (gridSpacing L) n * generalDurationWeight a L N h := by
  have ht : 0 ≤ slowTick h (gridSpacing L) n := by
    unfold slowTick
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hzero : slowTick h (gridSpacing L) 0 = 0 := by simp [slowTick]
  simp only [generalObservation, nativeEnvelope_sum L hs, hzero, zero_mul]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans ?_
  unfold generalDurationWeight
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

/-- The generalized finite-grid error separates profile preparation,
detector rounding, and exact native time drift. All three are measured
on the same one packet, with no extra outgoing Fourier component. -/
theorem general_actual_tick_bound (a : ℝ) (L : ℕ) [NeZero L]
    {N : ℕ} (hN : 0 < N) {h X : ℝ} (hs : StableBand h)
    (n : ℕ) (j : Fin 2) {x : ℝ} (hX : 0 ≤ X)
    (hx : |x| ≤ X) (hgrid : N * gridSpacing L ≤ 1)
    (hwindow : X + 1 ≤ (N : ℝ))
    (hfrequency : |a| * (X + 1) ≤ (N : ℝ)) :
    let D := (|(1 + a) / 2| + |(1 - a) / 2| + a^2) *
      (X + 1)^2 / (N : ℝ)^2
    ‖generalObservation a L N h n j x - unitPhase (a*x)‖ ≤
      (N : ℝ) * D * Real.exp ((N : ℝ) * D) +
      |a| * N * gridSpacing L +
      slowTick h (gridSpacing L) n * generalDurationWeight a L N h := by
  let y := (N : ℝ) *
    (gridSpacing L * (Moshinsky.detectorSite L (1 / (N : ℝ)) x : ℤ))
  have hy := detector_error L hN x
  change |y - x| ≤ _ at hy
  have hyX : |y| ≤ X + 1 := calc
    |y| ≤ |y - x| + |x| := by
      simpa [sub_add_cancel] using abs_add_le (y - x) x
    _ ≤ X + 1 := by linarith
  have ha := general_short_ripple_bound a hN (by linarith : 0 ≤ X + 1)
    hwindow hfrequency hyX
  have hb : ‖unitPhase (a*y) - unitPhase (a*x)‖ ≤
      |a| * N * gridSpacing L := by
    refine (unitPhase_sub_le _ _).trans ?_
    rw [show a*y - a*x = a*(y-x) by ring, abs_mul]
    nlinarith only [hy, abs_nonneg a]
  have hc := (norm_sub_le_norm_sub_add_norm_sub
    (generalProfile a N y) (unitPhase (a*y)) (unitPhase (a*x))).trans
      (add_le_add ha hb)
  rw [← general_observation_zero a L hN hs] at hc
  exact (norm_sub_le_norm_sub_add_norm_sub _
    (generalObservation a L N h 0 j x) _).trans
      ((add_le_add (general_observation_drift a L N hs n j x) hc).trans_eq
        (by ring))

/-- The exact rate drift is bounded by the inherited continuum-rate
envelope plus its finite spectral clock weight. -/
theorem generalDurationWeight_le (a : ℝ) (L N : ℕ) (h : ℝ) :
    generalDurationWeight a L N h ≤
      envelopeError h (gridSpacing L) (harmonic N) (generalCoefficient a N) +
      clockWeight h (harmonic N) (generalCoefficient a N) := by
  unfold generalDurationWeight envelopeError clockWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  let r := scaledRate h (gridSpacing L) (realMode (axisMode (harmonic N i)))
  let k := kineticCoefficient h * (harmonic N i : ℝ)^2
  have hb := abs_add_le (r - k) k
  rw [sub_add_cancel] at hb
  exact hb

/-- A single generalized preparation produces any chosen local apparent
frequency over a positive slow-time interval on all sufficiently fine
periodic grids. The packet uses only the original native harmonic band;
the detector and the elapsed ticks are the action-derived ones. -/
theorem general_native_superoscillations {h : ℝ} (hs : StableBand h)
    (a X : ℝ) (hX : 0 ≤ X) {η : ℝ} (hη : 0 < η) :
    ∃ (N L₀ : ℕ) (T : ℝ), 0 < N ∧ 0 < T ∧ 2*N < L₀ ∧
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ τ ∈ Set.Icc 0 T,
        ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          ‖generalObservation a L N h (atTick h (gridSpacing L) τ) j x -
            unitPhase (a*x)‖ < η := by
  obtain ⟨N, hN, hwindow, hfrequency, hbudget⟩ :=
    exists_general_profile_budget a (X + 1) (by linarith : 0 ≤ X + 1)
      (show 0 < η / 3 by positivity)
  let K := clockWeight h (harmonic N) (generalCoefficient a N)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (abs_nonneg _)
  let T := (η / 3) / (1 + K)
  have hT : 0 < T := div_pos (by positivity) (by linarith)
  have hz : Tendsto gridSpacing atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hgrid : Tendsto (fun L : ℕ => (N : ℝ) * gridSpacing L)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (N : ℝ))).mul hz
  have hround : Tendsto (fun L : ℕ =>
      |a| * (N : ℝ) * gridSpacing L) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := |a| * (N : ℝ))).mul hz
  have hgrid' := hgrid.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hround' := hround.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η/3))
  have hclock := (envelopeError_tendsto hs (harmonic N)
    (generalCoefficient a N)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (hgrid'.and (hround'.and (hclock.and (eventually_gt_atTop (2*N)))))
  have halias := (hL₀ L₀ le_rfl).2.2.2
  refine ⟨N, L₀, T, hN, hT, halias,
    fun L _ hL τ hτ x hx j => ?_⟩
  obtain ⟨hg, hr, hk, _⟩ := hL₀ L hL
  have hw := (generalDurationWeight_le a L N h).trans
    (show envelopeError h (gridSpacing L) (harmonic N)
      (generalCoefficient a N) + K ≤ 1 + K by linarith)
  let n := atTick h (gridSpacing L) τ
  have ht := ((slowTick_floor_error hs.1 (gridSpacing_pos L).ne' hτ.1).1).trans hτ.2
  have ht₀ : 0 ≤ slowTick h (gridSpacing L) n := by
    unfold slowTick
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hs.1.le (sq_nonneg _))
  have hprod : slowTick h (gridSpacing L) n *
      generalDurationWeight a L N h ≤ η / 3 := calc
    _ ≤ T * (1 + K) :=
      mul_le_mul ht hw (generalDurationWeight_nonneg _ _ _ _) hT.le
    _ = η / 3 := div_mul_cancel₀ _ (by linarith)
  have herr := general_actual_tick_bound a L hN hs n j hX hx hg.le
    hwindow hfrequency
  linarith only [herr, hbudget, hprod, hr]

end
end Superoscillation
