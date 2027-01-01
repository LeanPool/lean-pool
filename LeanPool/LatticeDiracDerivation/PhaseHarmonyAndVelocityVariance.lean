/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from the MIT-licensed gpartin/LeanDiracDerivation at
commit e9790fb49bdc4075f1af374918e24476be59d853.
Historical proof recovery from current action endpoints.
-/

module

public import LeanPool.LatticeDiracDerivation.SpectralTails
public import LeanPool.LatticeDiracDerivation.TransportObservables
public import LeanPool.LatticeDiracDerivation.ScaleIdentifiability
public import LeanPool.LatticeDiracDerivation.UniformVacuumCurrentBridge

/-! Candidate restoration of historical DIRAC-023 and DIRAC-025.
Native tangent energy, momentum-coordinate bridge, and canonical positive
readout remain unchanged. This concerns the continuum-sector plane phase
and velocity expectations, not a calibrated physical clock or nonlinear electron.
-/
@[expose] public section
namespace LeanDirac
namespace PhaseHarmony
open Complex BigOperators
noncomputable section

/-- `k` is lattice momentum, whereas the readout Hamiltonian uses `p = c k`. -/
def groupVelocity (k : LatticeMomentum) (j : Fin 3) : ℝ :=
  c19ContinuumSpeed ^ 2 * k j / tangentEnergy k

/-- The canonical positive-frequency spinor readout. -/
def positiveReadout (k : LatticeMomentum) (q : UniformCell2) : CubicalCell4 :=
  normalizedPositiveFrequencyEmbedding 19 (tangentEnergy k)
    (c19ContinuumSpeed * k 0) (c19ContinuumSpeed * k 1)
    (c19ContinuumSpeed * k 2) q

theorem positive_readout_is_tangent_eigenstate (k : LatticeMomentum) (q : UniformCell2) :
    cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) (positiveReadout k q) =
      fun j => (tangentEnergy k : ℂ) * positiveReadout k q j := by
  exact tangent_eigenstate k q

/-- Arbitrary positive-energy eigenspinor, not only the explicit prepared embedding. -/
theorem current_of_tangent_eigenstate (k : LatticeMomentum) (z : CubicalCell4)
    (heigen : cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (tangentEnergy k : ℂ) * z j)
    (j : Fin 3) :
    cubicalDiracCurrent j z = groupVelocity k j * cubicalCell4Density z := by
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have heigen' : cubicalStandardHamiltonian (19 : ℝ)
      (c19ContinuumSpeed * k 0 : ℝ) (c19ContinuumSpeed * k 1 : ℝ)
      (c19ContinuumSpeed * k 2 : ℝ) z = fun j => (tangentEnergy k : ℂ) * z j := by
    simpa only [Complex.ofReal_ofNat, uniformContinuumPx, uniformContinuumPy,
      uniformContinuumPz] using heigen
  have h := cubical_current_of_real_eigenstate 19 (tangentEnergy k)
    (c19ContinuumSpeed * k 0) (c19ContinuumSpeed * k 1) (c19ContinuumSpeed * k 2)
    j z heigen'
  have hh : tangentEnergy k * cubicalDiracCurrent j z =
      c19ContinuumSpeed ^ 2 * k j * cubicalCell4Density z := by
    fin_cases j <;> simp at h ⊢ <;> nlinarith [h]
  unfold groupVelocity
  field_simp [he]
  nlinarith [hh]

theorem positive_readout_current_is_group_velocity
    (k : LatticeMomentum) (q : UniformCell2) (j : Fin 3) :
    cubicalDiracCurrent j (positiveReadout k q) =
      groupVelocity k j * cubicalCell4Density (positiveReadout k q) :=
  current_of_tangent_eigenstate k (positiveReadout k q)
    (positive_readout_is_tangent_eigenstate k q) j

private theorem tangent_energy_gap (k : LatticeMomentum) :
    c19ContinuumSpeed ^ 2 * (∑ j, k j ^ 2) = tangentEnergy k ^ 2 - 19 ^ 2 := by
  rw [Fin.sum_univ_three]
  have h := tangent_square_continuum k
  rw [chi0] at h
  linear_combination -h

/-- A plane-wave phase sampled along the current-derived group transport. -/
def transportPhaseRate (k : LatticeMomentum) : ℝ :=
  tangentEnergy k - ∑ j, k j * groupVelocity k j

/-- The plane phase evaluated along that tangent transport. -/
def planePhaseAlongTransport (k : LatticeMomentum) (t : ℝ) : ℝ :=
  (∑ j, k j * (groupVelocity k j * t)) - tangentEnergy k * t

/-- The tangent transport phase rate divided by the native rest frequency 19.
The separate positive-to-negative spectral gap is 38. -/
def transportClockRatio (k : LatticeMomentum) : ℝ := transportPhaseRate k / 19

/-- The directional tangent phase velocity. -/
def directionalPhaseVelocity (k : LatticeMomentum) (j : Fin 3) : ℝ :=
  tangentEnergy k / k j

theorem plane_phase_accumulates_clock (k : LatticeMomentum) (t : ℝ) :
    planePhaseAlongTransport k t = -transportPhaseRate k * t := by
  simp [planePhaseAlongTransport, transportPhaseRate, Fin.sum_univ_succ]
  ring

theorem transport_phase_rate_eq_mass_sq_div_energy (k : LatticeMomentum) :
    transportPhaseRate k = 19 ^ 2 / tangentEnergy k := by
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have hv : (∑ j, k j * groupVelocity k j) =
      c19ContinuumSpeed ^ 2 * (∑ j, k j ^ 2) / tangentEnergy k := by
    simp [groupVelocity, Fin.sum_univ_succ]
    ring
  rw [transportPhaseRate, hv, tangent_energy_gap]
  field_simp [he]
  ring

theorem transport_clock_ratio_eq_mass_div_energy (k : LatticeMomentum) :
    transportClockRatio k = 19 / tangentEnergy k := by
  rw [transportClockRatio, transport_phase_rate_eq_mass_sq_div_energy]
  ring

theorem transport_energy_clock_reciprocity (k : LatticeMomentum) :
    (tangentEnergy k / 19) * transportClockRatio k = 1 := by
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  rw [transport_clock_ratio_eq_mass_div_energy]
  field_simp [he]

theorem directional_phase_velocity_keeps_phase_fixed
    (k : LatticeMomentum) (j : Fin 3) (hj : k j ≠ 0) (t : ℝ) :
    k j * (directionalPhaseVelocity k j * t) - tangentEnergy k * t = 0 := by
  unfold directionalPhaseVelocity
  field_simp [hj]
  ring

theorem directional_group_phase_reciprocity
    (k : LatticeMomentum) (j : Fin 3) (hj : k j ≠ 0) :
    groupVelocity k j * directionalPhaseVelocity k j = c19ContinuumSpeed ^ 2 := by
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  unfold groupVelocity directionalPhaseVelocity
  field_simp [he, hj]

/-- The squared tangent group speed. -/
def transportSpeedSq (k : LatticeMomentum) : ℝ := ∑ j, groupVelocity k j ^ 2

theorem transport_clock_ratio_square (k : LatticeMomentum) :
    transportClockRatio k ^ 2 = 1 - transportSpeedSq k / c19ContinuumSpeed ^ 2 := by
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have hc : c19ContinuumSpeed ≠ 0 := by simp [c19ContinuumSpeed]
  have hv : transportSpeedSq k / c19ContinuumSpeed ^ 2 =
      c19ContinuumSpeed ^ 2 * (∑ j, k j ^ 2) / tangentEnergy k ^ 2 := by
    simp [transportSpeedSq, groupVelocity, Fin.sum_univ_succ]
    field_simp [hc, he]
  rw [transport_clock_ratio_eq_mass_div_energy, hv, tangent_energy_gap]
  field_simp [he]
  ring

theorem transport_clock_ratio_sqrt (k : LatticeMomentum) :
    transportClockRatio k = Real.sqrt (1 - transportSpeedSq k / c19ContinuumSpeed ^ 2) := by
  rw [← transport_clock_ratio_square, Real.sqrt_sq_eq_abs, abs_of_nonneg]
  rw [transport_clock_ratio_eq_mass_div_energy]
  exact div_nonneg (by norm_num) (by linarith [tangent_lower k])

theorem transport_clock_ratio_at_rest : transportClockRatio (fun _ => 0) = 1 := by
  rw [transport_clock_ratio_eq_mass_div_energy]
  norm_num [tangentEnergy, c19QuadraticSymbol]

theorem three_four_five_clock_control (k : LatticeMomentum)
    (h : transportSpeedSq k / c19ContinuumSpeed ^ 2 = 9 / 25) :
    transportClockRatio k = 4 / 5 := by
  rw [transport_clock_ratio_sqrt, h]
  norm_num

/-- Direction of spatial momentum; only nonzero modes have an axis. -/
def momentumMagnitude (k : LatticeMomentum) : ℝ := Real.sqrt (∑ j, k j ^ 2)

/-- The normalized tangent momentum direction. -/
def momentumDirection (k : LatticeMomentum) (j : Fin 3) : ℝ := k j / momentumMagnitude k

theorem momentum_magnitude_square (k : LatticeMomentum) :
    momentumMagnitude k ^ 2 = ∑ j, k j ^ 2 := by
  unfold momentumMagnitude
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem momentum_magnitude_positive (k : LatticeMomentum) (hk : k ≠ 0) :
    0 < momentumMagnitude k := by
  unfold momentumMagnitude
  apply Real.sqrt_pos.2
  rw [Fin.sum_univ_three]
  by_contra hn
  have h0 : k 0 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  apply hk
  funext j
  fin_cases j <;> simp [h0,h1,h2]

theorem momentum_direction_unit (k : LatticeMomentum) (hk : k ≠ 0) :
    ∑ j, momentumDirection k j ^ 2 = 1 := by
  have hr := (momentum_magnitude_positive k hk).ne'
  have hs := momentum_magnitude_square k
  simp [momentumDirection, Fin.sum_univ_succ] at hs ⊢
  field_simp [hr]
  nlinarith

/-- Same three Hamiltonian momentum responses, combined along the ray. -/
def longitudinalOperator (k : LatticeMomentum) (z : CubicalCell4) : CubicalCell4 :=
  fun j => ∑ a, (momentumDirection k a : ℂ) * cubicalVelocityOperator a z j

/-- The longitudinal current expectation on the given spinor. -/
def longitudinalCurrent (k : LatticeMomentum) (z : CubicalCell4) : ℝ :=
  ∑ a, momentumDirection k a * cubicalDiracCurrent a z

theorem longitudinal_current_is_operator_expectation (k : LatticeMomentum) (z : CubicalCell4) :
    longitudinalCurrent k z = cubicalCell4RealPair z (longitudinalOperator k z) := by
  simp [longitudinalCurrent, longitudinalOperator, cubicalDiracCurrent,
    cubicalCell4RealPair, Complex.mul_re, Fin.sum_univ_succ]
  ring

theorem longitudinal_operator_is_spatial_hamiltonian (k : LatticeMomentum) (z : CubicalCell4) :
    longitudinalOperator k z = cubicalStandardHamiltonian 0
      ((c19ContinuumSpeed * momentumDirection k 0 : ℝ) : ℂ)
      ((c19ContinuumSpeed * momentumDirection k 1 : ℝ) : ℂ)
      ((c19ContinuumSpeed * momentumDirection k 2 : ℝ) : ℂ) z := by
  funext j
  fin_cases j <;>
    simp [longitudinalOperator, cubicalVelocityOperator, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardAlphaX, cubicalStandardAlphaY,
      cubicalStandardAlphaZ, Fin.sum_univ_succ] <;> ring

theorem longitudinal_operator_square (k : LatticeMomentum) (hk : k ≠ 0) (z : CubicalCell4) :
    longitudinalOperator k (longitudinalOperator k z) =
      fun j => ((c19ContinuumSpeed ^ 2 : ℝ) : ℂ) * z j := by
  rw [longitudinal_operator_is_spatial_hamiltonian, longitudinal_operator_is_spatial_hamiltonian,
    cubical_standard_hamiltonian_square]
  have hu := momentum_direction_unit k hk
  rw [Fin.sum_univ_three] at hu
  have huC : (momentumDirection k 0 : ℂ)^2 +
      (momentumDirection k 1 : ℂ)^2 + (momentumDirection k 2 : ℂ)^2 = 1 := by
    exact_mod_cast hu
  funext j
  push_cast
  linear_combination ((c19ContinuumSpeed : ℂ)^2 * z j) * huC

/-- The normalized longitudinal expectation. -/
def longitudinalMean (k : LatticeMomentum) (z : CubicalCell4) : ℝ :=
  longitudinalCurrent k z / cubicalCell4Density z

/-- The normalized second moment of the longitudinal operator. -/
def longitudinalSecondMoment (k : LatticeMomentum) (z : CubicalCell4) : ℝ :=
  cubicalCell4RealPair z (longitudinalOperator k (longitudinalOperator k z)) /
    cubicalCell4Density z

/-- The centered normalized longitudinal variance. -/
def longitudinalVariance (k : LatticeMomentum) (z : CubicalCell4) : ℝ :=
  longitudinalSecondMoment k z - longitudinalMean k z ^ 2

theorem real_pair_real_smul (a : ℝ) (z : CubicalCell4) :
    cubicalCell4RealPair z (fun j => (a : ℂ) * z j) = a * cubicalCell4Density z := by
  simp [cubicalCell4RealPair, cubicalCell4Density, Complex.mul_re,
    Complex.normSq, Fin.sum_univ_succ]
  ring

theorem longitudinal_second_moment (k : LatticeMomentum) (hk : k ≠ 0)
    (z : CubicalCell4) (hz : cubicalCell4Density z ≠ 0) :
    longitudinalSecondMoment k z = c19ContinuumSpeed ^ 2 := by
  rw [longitudinalSecondMoment, longitudinal_operator_square k hk, real_pair_real_smul]
  field_simp [hz]

theorem longitudinal_mean_on_positive_eigenstate (k : LatticeMomentum) (hk : k ≠ 0)
    (z : CubicalCell4) (hz : cubicalCell4Density z ≠ 0)
    (heigen : cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (tangentEnergy k : ℂ) * z j) :
    longitudinalMean k z = c19ContinuumSpeed ^ 2 * momentumMagnitude k / tangentEnergy k := by
  have hr := (momentum_magnitude_positive k hk).ne'
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have hs := momentum_magnitude_square k
  have hsum : (∑ a, momentumDirection k a * groupVelocity k a) =
      c19ContinuumSpeed ^ 2 * momentumMagnitude k / tangentEnergy k := by
    calc
      (∑ a, momentumDirection k a * groupVelocity k a) =
          c19ContinuumSpeed ^ 2 * (∑ a, k a ^ 2) /
            (momentumMagnitude k * tangentEnergy k) := by
        simp [momentumDirection, groupVelocity, Fin.sum_univ_succ]
        field_simp [hr, he]
      _ = _ := by rw [← hs]; field_simp [hr, he]
  unfold longitudinalMean longitudinalCurrent
  simp only [current_of_tangent_eigenstate k z heigen, ← mul_assoc]
  rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hz, hsum]

theorem longitudinal_variance_is_clock_square (k : LatticeMomentum) (hk : k ≠ 0)
    (z : CubicalCell4) (hz : cubicalCell4Density z ≠ 0)
    (heigen : cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (tangentEnergy k : ℂ) * z j) :
    longitudinalVariance k z = c19ContinuumSpeed ^ 2 * transportClockRatio k ^ 2 := by
  rw [longitudinalVariance, longitudinal_second_moment k hk z hz,
    longitudinal_mean_on_positive_eigenstate k hk z hz heigen,
    transport_clock_ratio_eq_mass_div_energy]
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have hs : c19ContinuumSpeed ^ 2 * momentumMagnitude k ^ 2 =
      tangentEnergy k ^ 2 - 19 ^ 2 := by
    rw [momentum_magnitude_square]; exact tangent_energy_gap k
  calc
    c19ContinuumSpeed ^ 2 - (c19ContinuumSpeed ^ 2 * momentumMagnitude k / tangentEnergy k)^2 =
      c19ContinuumSpeed ^ 2 * (1 - c19ContinuumSpeed ^ 2 * momentumMagnitude k ^ 2 /
        tangentEnergy k ^ 2) := by ring
    _ = _ := by rw [hs]; field_simp [he]; ring

theorem normalized_longitudinal_rms_is_clock_ratio (k : LatticeMomentum) (hk : k ≠ 0)
    (z : CubicalCell4) (hz : cubicalCell4Density z ≠ 0)
    (heigen : cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (tangentEnergy k : ℂ) * z j) :
    Real.sqrt (longitudinalVariance k z) / c19ContinuumSpeed = transportClockRatio k := by
  have hc : 0 < c19ContinuumSpeed := by simp [c19ContinuumSpeed]
  have ht : 0 ≤ transportClockRatio k := by
    rw [transport_clock_ratio_eq_mass_div_energy]
    exact div_nonneg (by norm_num) (by linarith [tangent_lower k])
  rw [longitudinal_variance_is_clock_square k hk z hz heigen,
    ← mul_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg hc.le ht)]
  field_simp [hc.ne']

theorem longitudinal_clock_pythagorean (k : LatticeMomentum) (hk : k ≠ 0)
    (z : CubicalCell4) (hz : cubicalCell4Density z ≠ 0)
    (heigen : cubicalStandardHamiltonian 19 (uniformContinuumPx k) (uniformContinuumPy k)
      (uniformContinuumPz k) z = fun j => (tangentEnergy k : ℂ) * z j) :
    (Real.sqrt (longitudinalVariance k z) / c19ContinuumSpeed) ^ 2 +
      transportSpeedSq k / c19ContinuumSpeed ^ 2 = 1 := by
  rw [normalized_longitudinal_rms_is_clock_ratio k hk z hz heigen, transport_clock_ratio_square]
  ring

/-- The general same-state identity applies to the actual canonical native readout. -/
theorem normalized_native_readout_rms_is_clock (k : LatticeMomentum) (hk : k ≠ 0)
    (q : UniformCell2) (hz : cubicalCell4Density (positiveReadout k q) ≠ 0) :
    Real.sqrt (longitudinalVariance k (positiveReadout k q)) / c19ContinuumSpeed =
      transportClockRatio k :=
  normalized_longitudinal_rms_is_clock_ratio k hk _ hz
    (positive_readout_is_tangent_eigenstate k q)

end
end PhaseHarmony
end LeanDirac
