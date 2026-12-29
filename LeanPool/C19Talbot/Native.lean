/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Quarter
public import LeanPool.C19Wigner.PacketGrid

/-! # From the first variation of the native C19 update to the revival clock -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner Complex ComplexConjugate Filter C19Core.CoarseGraining
open scoped Topology

namespace C19Talbot

noncomputable section

/-- Embed a signed Fourier label along the first cube axis. -/
def axisMode (m : ℤ) : IntegerMode := fun d => if d = 0 then m else 0

@[simp] theorem axisMode_zero : axisMode 0 = 0 := by
  funext d
  simp [axisMode]

theorem axis_momentumSq (m : ℤ) : momentumSq (realMode (axisMode m)) = (m : ℝ)^2 := by
  simp [momentumSq, realMode, axisMode]

theorem axis_grid_character (L : ℕ) [NeZero L] (m x : ℤ) :
    torusChar L (gridLabel L (axisMode m)) (gridLabel L (axisMode x)) =
      unitPhase ((m : ℝ) * (gridSpacing L * (x : ℝ))) := by
  rw [grid_character]
  congr 1
  simp [axisMode]
  ring

theorem grid_modalRate_zero (L : ℕ) : modalRate L 0 = 361 := by
  unfold modalRate
  have hm : momentum L 0 = fun _ => 0 := by funext d; simp [momentum]
  rw [hm, c19_transport_symbol_zero, add_zero]

theorem kinetic_pos {h : ℝ} (hs : StableBand h) : 0 < kineticCoefficient h := by
  have hh : h^2 * 361 < 4 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425) (sq_nonneg h)).trans_lt hs.2
  have hp : 0 < 1 - 361 * h^2 / 4 := by nlinarith
  rw [kineticCoefficient_eq hs]
  exact div_pos (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.2 hp))

/-- Full revival time in the long-wave clock at fixed native timestep. -/
def revivalTime (h : ℝ) : ℝ := 2 * Real.pi / kineticCoefficient h

theorem revivalTime_pos {h : ℝ} (hs : StableBand h) : 0 < revivalTime h :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (kinetic_pos hs)

theorem revival_angle {h : ℝ} (hs : StableBand h) (f : ℝ) :
    (f * revivalTime h) * kineticCoefficient h = f * (2 * Real.pi) := by
  unfold revivalTime
  rw [mul_assoc, div_mul_cancel₀ _ (kinetic_pos hs).ne']

variable {ι : Type*} [Fintype ι]

/-- Read the true periodic packet at an integer tick, removing the common
zero-mode carrier phase. -/
def nativeEnvelope (L : ℕ) [NeZero L] (h : ℝ) (m : ι → ℤ) (a : ι → ℂ)
    (n : ℕ) (j : Fin 2) (x : ℤ) : ℂ :=
  packet L h (gridPacket L (axisMode ∘ m) a) n j (gridLabel L (axisMode x)) *
    conj (root L h 0 ^ n)

/-- The observed packet is a first variation of the unchanged action's
actual two-field step. The spatially uniform reference phase is removed
only in the readout. -/
theorem nativeEnvelope_action_step (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → ℤ) (a : ι → ℂ) (n : ℕ) (x : ℤ) :
    let a' := gridPacket L (axisMode ∘ m) a
    let y := gridLabel L (axisMode x)
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a' n) ε))
      (stateOfLayer (packetLine (packet L h a' (n + 1)) ε))
    (∀ j : Fin 2, HasDerivAt
      (fun ε => (next ε).psi y j.succ * conj (root L h 0 ^ (n+2)))
      (nativeEnvelope L h m a (n+2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi y j) 0 0) := by
  obtain ⟨hm, hc⟩ := packet_native_step L h (gridPacket L (axisMode ∘ m) a) n
    (stable_packet_modes L hs) (gridLabel L (axisMode x))
  exact ⟨fun j => (hm j).mul_const _, hc⟩

/-- Rate-error bound for the rest-subtracted wavefunction, with its own
finite coefficient normalization. -/
def envelopeError (h ε : ℝ) (m : ι → ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i, ‖a i‖ * |scaledRate h ε (realMode (axisMode (m i))) -
    kineticCoefficient h * (m i : ℝ)^2|

/-- Weight multiplying the error from rounding to committed time. -/
def clockWeight (h : ℝ) (m : ι → ℤ) (a : ι → ℂ) : ℝ :=
  ∑ i, ‖a i‖ * |kineticCoefficient h * (m i : ℝ)^2|

/-- Exact synthesis of the carrier-removed native tick. The underlying
`packet` is the same one certified by C19's action first-variation theorem. -/
theorem nativeEnvelope_sum (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → ℤ) (a : ι → ℂ) (n : ℕ) (j : Fin 2) (x : ℤ) :
    nativeEnvelope L h m a n j x =
      ∑ i, a i * unitPhase ((m i : ℝ) * (gridSpacing L * (x : ℝ))) *
        unitPhase (slowTick h (gridSpacing L) n *
          scaledRate h (gridSpacing L) (realMode (axisMode (m i)))) := by
  unfold nativeEnvelope packet synthesis
  simp_rw [modeAt_gridPacket]
  rw [sum_insertBand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [Function.comp_apply]
  rw [axis_grid_character]
  have hp (u v b c : ℂ) : u * (v * b) * c = b * u * (v * c) := by ring
  rw [hp, native_endpoint_power L hs, grid_modalRate, grid_modalRate_zero]
  congr 2
  unfold scaledRate slowTick
  field_simp [(gridSpacing_pos L).ne']

/-- Uniform native wavefunction error on bounded slow-time intervals. The
last term is the explicit cost of observing only at committed ticks. -/
theorem nativeEnvelope_bound (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → ℤ) (a : ι → ℂ) (j : Fin 2) (x : ℤ) {τ T : ℝ} (ht : 0 ≤ τ) (hT : τ ≤ T) :
    ‖nativeEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
      quadraticPacket m a (τ * kineticCoefficient h) (gridSpacing L * (x : ℝ))‖ ≤
      T * envelopeError h (gridSpacing L) m a + (h * gridSpacing L^2) * clockWeight h m a := by
  let s := slowTick h (gridSpacing L) (atTick h (gridSpacing L) τ)
  let rate (i : ι) := scaledRate h (gridSpacing L) (realMode (axisMode (m i)))
  let limit (i : ι) := kineticCoefficient h * (m i : ℝ)^2
  obtain ⟨hle, herr⟩ := slowTick_floor_error hs.1 (gridSpacing_pos L).ne' ht
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hsT : s ≤ T := hle.trans hT
  have hd : |s - τ| ≤ h * gridSpacing L^2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact herr.le
  rw [nativeEnvelope_sum L hs]
  unfold quadraticPacket envelopeError clockWeight
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, unitPhase_norm, mul_one, mul_assoc τ]
  change ‖a i‖ * ‖unitPhase (s * rate i) - unitPhase (τ * limit i)‖ ≤ _
  have hp : |s * rate i - τ * limit i| ≤
      T * |rate i - limit i| + (h * gridSpacing L^2) * |limit i| := by
    rw [show s * rate i - τ * limit i =
      s * (rate i - limit i) + (s - τ) * limit i by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs0]
    exact add_le_add (mul_le_mul_of_nonneg_right hsT (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  calc
    _ ≤ ‖a i‖ * (T * |rate i - limit i| + (h * gridSpacing L^2) * |limit i|) :=
      mul_le_mul_of_nonneg_left ((unitPhase_sub_le ..).trans hp) (norm_nonneg _)
    _ = _ := by unfold rate limit; ring

theorem envelopeError_tendsto {h : ℝ} (hs : StableBand h) (m : ι → ℤ) (a : ι → ℂ) :
    Tendsto (fun L : ℕ => envelopeError h (gridSpacing L) m a) atTop (𝓝 0) := by
  have hz : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hp : Tendsto gridSpacing atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have : NeZero L := ⟨by omega⟩
    exact (gridSpacing_pos L).ne'
  have ha (i : ι) : Tendsto (fun L : ℕ => scaledRate h (gridSpacing L)
      (realMode (axisMode (m i)))) atTop (𝓝 (kineticCoefficient h * (m i : ℝ)^2)) := by
    simpa only [Function.comp_def, limitRate, axis_momentumSq] using
      (scaledRate_tendsto hs (realMode (axisMode (m i)))).comp hp
  have hb (i : ι) : Tendsto (fun L : ℕ =>
      |scaledRate h (gridSpacing L) (realMode (axisMode (m i))) -
        kineticCoefficient h * (m i : ℝ)^2|) atTop (𝓝 0) := by
    have hzero : |kineticCoefficient h * (m i : ℝ)^2 -
        kineticCoefficient h * (m i : ℝ)^2| = 0 := by rw [sub_self, abs_zero]
    rw [← hzero]
    exact ((ha i).sub (tendsto_const_nhds (x := kineticCoefficient h * (m i : ℝ)^2))).abs
  simpa [envelopeError] using tendsto_finsetSum Finset.univ
    (fun i _ => (tendsto_const_nhds (x := ‖a i‖)).mul (hb i))

/-- The error vanishes as the grid is refined, uniformly over the sampled
sites and any bounded slow-time interval. -/
theorem nativeEnvelope_converges {h : ℝ} (hs : StableBand h)
    (m : ι → ℤ) (a : ι → ℂ) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : ℤ) (τ : ℝ), 0 ≤ τ → τ ≤ T →
      ‖nativeEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
        quadraticPacket m a (τ * kineticCoefficient h) (gridSpacing L * x)‖ < η := by
  have hz : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have ha := (tendsto_const_nhds (x := T)).mul (envelopeError_tendsto hs m a)
  have hb := ((tendsto_const_nhds (x := h)).mul (hz.pow 2)).mul
    (tendsto_const_nhds (x := clockWeight h m a))
  have hc : Tendsto (fun L : ℕ => T * envelopeError h (gridSpacing L) m a +
      (h * gridSpacing L^2) * clockWeight h m a) atTop (𝓝 0) := by
    simpa using ha.add hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hc.eventually (Iio_mem_nhds hη))
  exact ⟨N, fun L _ hL j x τ ht hT =>
    (nativeEnvelope_bound L hs m a j x ht hT).trans_lt (hN L hL)⟩

/-- On actual C19 ticks the full quarter-revival pattern is recovered in
the finite-band long-wave limit, after removing the common rest phase. -/
theorem native_quarter_revival {h : ℝ} (hs : StableBand h) (m : ι → ℤ) (a : ι → ℂ)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : ℤ),
      ‖nativeEnvelope L h m a (atTick h (gridSpacing L) ((1/4) * revivalTime h)) j x -
        (quarterStay * initialPacket m a (gridSpacing L * x) +
          quarterShift * initialPacket m a (gridSpacing L * x + Real.pi))‖ < η := by
  have ht : 0 ≤ (1/4 : ℝ) * revivalTime h := mul_nonneg (by norm_num) (revivalTime_pos hs).le
  obtain ⟨N, hN⟩ := nativeEnvelope_converges hs m a ((1/4) * revivalTime h) hη
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hb := hN L hL j x _ ht le_rfl
  rw [revival_angle hs, show (1/4 : ℝ) * (2 * Real.pi) = Real.pi / 2 by ring,
    quarter_revival] at hb
  exact hb

end
end C19Talbot
