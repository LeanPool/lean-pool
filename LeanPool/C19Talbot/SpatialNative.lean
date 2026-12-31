/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Wigner.PacketGrid

/-! # The carrier-removed spatial readout at committed C19 ticks -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner Complex ComplexConjugate C19Core.CoarseGraining

namespace C19Talbot
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Spatial Fourier phase with the signed integer wave vector. -/
def spatialAngle (m : IntegerMode) (x : LatticeMomentum) : ℝ :=
  momentumDot (realMode m) x

/-- The arbitrary finite-band initial wave on the three-torus. -/
def spatialInitial (m : ι → IntegerMode) (a : ι → ℂ) (x : LatticeMomentum) : ℂ :=
  ∑ i, a i * unitPhase (spatialAngle (m i) x)

/-- Evolve the complete finite-band wave using the quadratic three-axis rate. -/
def spatialQuadratic (m : ι → IntegerMode) (a : ι → ℂ) (angle : ℝ)
    (x : LatticeMomentum) : ℂ :=
  ∑ i, a i * unitPhase (spatialAngle (m i) x) *
    unitPhase (angle * momentumSq (realMode (m i)))

theorem grid_modalRate_zero (L : ℕ) : modalRate L 0 = 361 := by
  unfold modalRate
  have hm : momentum L 0 = fun _ => 0 := by funext d; simp [momentum]
  rw [hm, c19_transport_symbol_zero, add_zero]

/-- Three-dimensional coordinates at the actual sampled lattice sites. -/
def spatialSample (L : ℕ) (x : IntegerMode) : LatticeMomentum :=
  fun d => gridSpacing L * (x d : ℝ)

/-- Native finite-grid packet with the shared rest carrier removed only
in the readout. -/
def spatialEnvelope (L : ℕ) [NeZero L] (h : ℝ) (m : ι → IntegerMode) (a : ι → ℂ)
    (n : ℕ) (j : Fin 2) (x : IntegerMode) : ℂ :=
  packet L h (gridPacket L m a) n j (gridLabel L x) * conj (root L h 0 ^ n)

/-- The native readout remains a first variation of the unchanged
two-field action, including the regulator equation. -/
theorem spatialEnvelope_action_step (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (n : ℕ) (x : IntegerMode) :
    let a' := gridPacket L m a
    let y := gridLabel L x
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond (periodicC19Geometry L))
      (stateOfLayer (packetLine (packet L h a' n) ε))
      (stateOfLayer (packetLine (packet L h a' (n + 1)) ε))
    (∀ j : Fin 2, HasDerivAt
      (fun ε => (next ε).psi y j.succ * conj (root L h 0 ^ (n+2)))
      (spatialEnvelope L h m a (n+2) j x) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi y j) 0 0) := by
  obtain ⟨hm, hc⟩ := packet_native_step L h (gridPacket L m a) n
    (stable_packet_modes L hs) (gridLabel L x)
  exact ⟨fun j => (hm j).mul_const _, hc⟩

theorem spatial_grid_character (L : ℕ) [NeZero L] (m x : IntegerMode) :
    torusChar L (gridLabel L m) (gridLabel L x) =
      unitPhase (spatialAngle m (spatialSample L x)) := by
  rw [grid_character]
  congr 1
  unfold spatialAngle momentumDot realMode spatialSample
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exact mode synthesis of the rest-subtracted native readout at a
committed tick in three dimensions. -/
theorem spatialEnvelope_sum (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (n : ℕ) (j : Fin 2) (x : IntegerMode) :
    spatialEnvelope L h m a n j x =
      ∑ i, a i * unitPhase (spatialAngle (m i) (spatialSample L x)) *
        unitPhase (slowTick h (gridSpacing L) n *
          scaledRate h (gridSpacing L) (realMode (m i))) := by
  unfold spatialEnvelope packet synthesis
  simp_rw [modeAt_gridPacket]
  rw [sum_insertBand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatial_grid_character]
  have hp (u v b c : ℂ) : u * (v * b) * c = b * u * (v * c) := by ring
  rw [hp, native_endpoint_power L hs, grid_modalRate, grid_modalRate_zero]
  congr 2
  unfold scaledRate slowTick
  field_simp [(gridSpacing_pos L).ne']

/-- Comparing the entire wave costs the weighted sum of phase discrepancies.
The estimate is independent of the sampled position. -/
theorem weighted_phase_difference (a : ι → ℂ) (spatial θ φ B : ι → ℝ)
    (h : ∀ i, |θ i - φ i| ≤ B i) :
    ‖(∑ i, a i * unitPhase (spatial i) * unitPhase (θ i)) -
      (∑ i, a i * unitPhase (spatial i) * unitPhase (φ i))‖ ≤ ∑ i, ‖a i‖ * B i := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_mul, unitPhase_norm, mul_one]
  exact mul_le_mul_of_nonneg_left ((unitPhase_sub_le ..).trans (h i)) (norm_nonneg _)

/-- Uniform native-wave error, retaining the explicit error for observing
at the floor of the requested slow time. -/
theorem spatialEnvelope_bound (L : ℕ) [NeZero L] {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (j : Fin 2) (x : IntegerMode) {τ T : ℝ}
    (ht : 0 ≤ τ) (hT : τ ≤ T) :
    ‖spatialEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
      spatialQuadratic m a (τ * kineticCoefficient h) (spatialSample L x)‖ ≤
      ∑ i, ‖a i‖ * (T * |scaledRate h (gridSpacing L) (realMode (m i)) -
        limitRate h (realMode (m i))| + h * gridSpacing L^2 * |limitRate h (realMode (m i))|) := by
  rw [spatialEnvelope_sum L hs]
  unfold spatialQuadratic
  simp_rw [mul_assoc τ]
  apply weighted_phase_difference
  intro i
  let s := slowTick h (gridSpacing L) (atTick h (gridSpacing L) τ)
  let u := scaledRate h (gridSpacing L) (realMode (m i))
  let v := limitRate h (realMode (m i))
  change |s*u - τ*v| ≤ _
  obtain ⟨hle, herr⟩ := slowTick_floor_error hs.1 (gridSpacing_pos L).ne' ht
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.1.le (sq_nonneg _))
  have hd : |s - τ| ≤ h * gridSpacing L^2 := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
    exact herr.le
  rw [show s*u - τ*v = s*(u-v)+(s-τ)*v by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs0]
  exact add_le_add (mul_le_mul_of_nonneg_right (hle.trans hT) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

end
end C19Talbot
