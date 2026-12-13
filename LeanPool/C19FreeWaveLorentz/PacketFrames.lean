/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The shared chart comparison incorporates Vilin97's LeanPool PR #1325 revision
e19538f82cda038ad2ec24d4e8ad6874699f0a18.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketBand
public import LeanPool.LatticeDiracDerivation.CovariantSolutionTransport

/-! # Continuum phase matching using the derived cubical boost -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

/-- A temporal coordinate and three spatial coordinates in units with normalized cone speed. -/
abbrev FourVector := ℝ × (Fin 3 → ℝ)

/-- The Minkowski bilinear pairing with positive temporal sign. -/
def intervalPair (a b : FourVector) : ℝ :=
  a.1 * b.1 - a.2 0 * b.2 0 - a.2 1 * b.2 1 - a.2 2 * b.2 2

/-- The axial reference boost inherited from the oriented cube's covariant Dirac readout. -/
def nativeContinuumBoost (axis : Fin 3) (rapidity : ℝ) (a : FourVector) : FourVector :=
  (LeanDirac.covariantObservableFiniteBoostEnergy axis rapidity a.1 (a.2 0) (a.2 1) (a.2 2),
    LeanDirac.covariantObservableFiniteBoostMomentum axis rapidity a.1 (a.2 0) (a.2 1) (a.2 2))

/-- The reference rotation of the spatial coordinates with time left fixed. -/
def nativeContinuumRotation (axis : Fin 3) (angle : ℝ) (a : FourVector) : FourVector :=
  (a.1, LeanDirac.covariantObservableFiniteRotationMomentum axis angle (a.2 0) (a.2 1) (a.2 2))

theorem native_rotation_preserves_interval_pair (axis : Fin 3) (angle : ℝ) (a b : FourVector) :
    intervalPair (nativeContinuumRotation axis angle a) (nativeContinuumRotation axis angle b) =
      intervalPair a b := by
  let c := Real.cos (LeanDirac.nativeCubicalSpinScale * angle)
  let s := Real.sin (LeanDirac.nativeCubicalSpinScale * angle)
  let C := c ^ 2 - s ^ 2
  let S := 2 * c * s
  have hunit : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    calc
      _ = (c ^ 2 + s ^ 2) ^ 2 := by dsimp [C, S]; ring
      _ = 1 := by rw [hunit]; norm_num
  have mix (p q x y : ℝ) :
      (C * p + S * q) * (C * x + S * y) + (-S * p + C * q) * (-S * x + C * y) = p * x + q * y := by
    calc
      _ = (C ^ 2 + S ^ 2) * (p * x + q * y) := by ring
      _ = _ := by rw [hCS, one_mul]
  dsimp [C, S, c, s] at mix
  simp only [LeanDirac.native_cubical_spin_scale_eq_half, one_div] at mix
  fin_cases axis
  · simp [nativeContinuumRotation, intervalPair,
      LeanDirac.covariantObservableFiniteRotationMomentum]
    linear_combination - mix (a.2 0) (a.2 1) (b.2 0) (b.2 1)
  · simp [nativeContinuumRotation, intervalPair,
      LeanDirac.covariantObservableFiniteRotationMomentum]
    linear_combination - mix (a.2 0) (a.2 2) (b.2 0) (b.2 2)
  · simp [nativeContinuumRotation, intervalPair,
      LeanDirac.covariantObservableFiniteRotationMomentum]
    linear_combination - mix (a.2 2) (a.2 1) (b.2 2) (b.2 1)

theorem native_boost_preserves_interval_pair (axis : Fin 3) (rapidity : ℝ) (a b : FourVector) :
    intervalPair (nativeContinuumBoost axis rapidity a) (nativeContinuumBoost axis rapidity b) =
      intervalPair a b := by
  let C := Real.cosh (rapidity / 2) ^ 2 + Real.sinh (rapidity / 2) ^ 2
  let S := 2 * Real.cosh (rapidity / 2) * Real.sinh (rapidity / 2)
  have hC : C ^ 2 - S ^ 2 = 1 := by
    calc
      _ = (Real.cosh (rapidity / 2) ^ 2 - Real.sinh (rapidity / 2) ^ 2) ^ 2 := by
        dsimp [C, S]
        ring
      _ = 1 := by rw [Real.cosh_sq_sub_sinh_sq]; norm_num
  have mix (s e p t x : ℝ) (hs : s ^ 2 = S ^ 2) :
      (C * e + s * p) * (C * t + s * x) - (C * p + s * e) * (C * x + s * t) = e * t - p * x := by
    calc
      _ = (C ^ 2 - s ^ 2) * (e * t - p * x) := by ring
      _ = _ := by rw [hs, hC, one_mul]
  have hminus : (-S) ^ 2 = S ^ 2 := by ring
  fin_cases axis
  · simp [nativeContinuumBoost, intervalPair, LeanDirac.covariantObservableFiniteBoostEnergy,
      LeanDirac.covariantObservableFiniteBoostMomentum]
    linear_combination mix S a.1 (a.2 2) b.1 (b.2 2) rfl
  · simp [nativeContinuumBoost, intervalPair, LeanDirac.covariantObservableFiniteBoostEnergy,
      LeanDirac.covariantObservableFiniteBoostMomentum]
    linear_combination mix (-S) a.1 (a.2 1) b.1 (b.2 1) hminus
  · simp [nativeContinuumBoost, intervalPair, LeanDirac.covariantObservableFiniteBoostEnergy,
      LeanDirac.covariantObservableFiniteBoostMomentum]
    linear_combination mix (-S) a.1 (a.2 0) b.1 (b.2 0) hminus

/-- The phase of an entire reference packet, at corresponding events, using
the same boost on the momentum and the normalized spacetime coordinates. -/
theorem continuum_packet_phase_invariant {I : Type*} [Fintype I]
    (axis : Fin 3) (rapidity : ℝ) (mode : I → FourVector) (event : FourVector)
    (a : I → ℂ) :
    (∑ i, a i * wavePhase (-intervalPair (nativeContinuumBoost axis rapidity (mode i))
      (nativeContinuumBoost axis rapidity event))) =
      ∑ i, a i * wavePhase (-intervalPair (mode i) event) := by
  simp_rw [native_boost_preserves_interval_pair]

/-- The reference four-momentum formed from the branch energy and speed-scaled lattice momentum. -/
def observedMomentum (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum) :
    FourVector :=
  (Real.sqrt (branchContinuumSq branch k), fun j => LeanDirac.c19ContinuumSpeed * k j)

/-- Reference event coordinates with distance expressed as travel time at the limiting speed. -/
def observedEvent (t : ℝ) (x : Fin 3 → ℝ) : FourVector :=
  (t, fun j => x j / LeanDirac.c19ContinuumSpeed)

/-- The spatial contribution to a mode's phase at the position `x`. -/
def spatialPacketPhase (k x : Fin 3 → ℝ) : ℝ := ∑ j, k j * x j

theorem observed_phase_eq (branch : PropagatingBranch) (k x : Fin 3 → ℝ) (t : ℝ) :
    -intervalPair (observedMomentum branch k) (observedEvent t x) =
      spatialPacketPhase k x - t * Real.sqrt (branchContinuumSq branch k) := by
  have hc : LeanDirac.c19ContinuumSpeed ≠ 0 := by unfold LeanDirac.c19ContinuumSpeed; positivity
  simp only [intervalPair, observedMomentum, observedEvent, spatialPacketPhase, Fin.sum_univ_three]
  field_simp
  ring

/-- A finite band in an individual chart. The mode increments must solve the
native centered recurrence. Arbitrarily supplied phase frequencies cannot
satisfy the time law assumption. -/
structure PacketChart (I : Type*) (branch : PropagatingBranch) where
  /-- Lattice wave vector for each packet mode. -/
  k : I → LeanDirac.LatticeMomentum
  /-- Principal centered time phase increment for each mode. -/
  theta : I → ℝ
  /-- Time between successive native slices in this chart. -/
  dt : ℝ
  /-- A common upper bound on the absolute value of each momentum coordinate. -/
  radius : ℝ
  dtPositive : 0 < dt
  radiusNonnegative : 0 ≤ radius
  radiusSmall : 2 * radius ≤ 1
  band : ∀ i j, |k i j| ≤ radius
  lowPhase : ∀ i, 0 ≤ theta i ∧ theta i ≤ 1
  phaseLaw : ∀ i, 2 * (1 - Real.cos (theta i)) = dt ^ 2 * branchNativeSq branch (k i)

/-- Finite packet reconstruction between native time samples. At sample
times its coefficient phases follow the checked recurrence. -/
def chartPacket {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (chart : PacketChart I branch) (amplitude : I → ℂ) (t : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  phasePacket amplitude (fun i => spatialPacketPhase (chart.k i) x)
    (fun i => chart.theta i / chart.dt) t

/-- The accumulated error bound from replacing the chart's native phase rates by reference rates.
-/
def chartError {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (chart : PacketChart I branch) (amplitude : I → ℂ) (t : ℝ) : ℝ :=
  |t| * ∑ i, ‖amplitude i‖ * branchFreqBound chart.dt (chart.theta i) chart.radius

theorem chart_frequency_error {I : Type*} {branch : PropagatingBranch}
    (chart : PacketChart I branch) (i : I) :
    |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq branch (chart.k i))| ≤
      branchFreqBound chart.dt (chart.theta i) chart.radius :=
  branch_frequency_error branch (chart.k i) chart.dt (chart.theta i) chart.radius
    chart.dtPositive (chart.lowPhase i).1 (chart.lowPhase i).2 chart.radiusNonnegative
    (chart.band i) chart.radiusSmall (chart.phaseLaw i)

/-- Compare two chart packets using any per-mode frequency bounds when their reference
phase pairings agree. The two native amplitude discrepancies are kept separate. -/
theorem chart_packet_comparison {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (errorA errorB : I → ℝ)
    (herrorA : ∀ i,
      |a.theta i / a.dt - Real.sqrt (branchContinuumSq branch (a.k i))| ≤ errorA i)
    (herrorB : ∀ i,
      |b.theta i / b.dt - Real.sqrt (branchContinuumSq branch (b.k i))| ≤ errorB i)
    (hpair : ∀ i, intervalPair (observedMomentum branch (b.k i)) (observedEvent t' x') =
      intervalPair (observedMomentum branch (a.k i)) (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + |t| * ∑ i, ‖reference i‖ * errorA i) +
      ((∑ i, ‖nativeB i - reference i‖) + |t'| * ∑ i, ‖reference i‖ * errorB i) := by
  let target (chart : PacketChart I branch) (u : ℝ) (y : Fin 3 → ℝ) :=
    phasePacket reference (fun i => spatialPacketPhase (chart.k i) y)
      (fun i => Real.sqrt (branchContinuumSq branch (chart.k i))) u
  have bound (chart : PacketChart I branch) (native : I → ℂ) (u : ℝ) (y : Fin 3 → ℝ)
      (error : I → ℝ) (h : ∀ i,
        |chart.theta i / chart.dt - Real.sqrt (branchContinuumSq branch (chart.k i))| ≤ error i) :
      ‖chartPacket chart native u y - target chart u y‖ ≤
        (∑ i, ‖native i - reference i‖) + |u| * ∑ i, ‖reference i‖ * error i := by
    apply (packet_component_error native reference _ _ _ u).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)
  apply two_frame_packet_bound _ _ (target a t x) (target b t' x') _ _
    (bound a nativeA t x errorA herrorA) (bound b nativeB t' x' errorB herrorB)
  unfold target phasePacket
  simp_rw [← observed_phase_eq branch, hpair]

/-- Native scalar component phases compared in two inertial charts.
This estimate keeps both sets of discrete phase errors, and is uniform in
position. For a spinor or an electric/magnetic component, amplitude transport
and the readout error must also be established. -/
theorem boosted_packet_phase_bound {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (amplitude : I → ℂ) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (axis : Fin 3) (rapidity : ℝ)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      nativeContinuumBoost axis rapidity (observedMomentum branch (a.k i)))
    (hevent : observedEvent t' x' = nativeContinuumBoost axis rapidity (observedEvent t x)) :
    ‖chartPacket a amplitude t x - chartPacket b amplitude t' x'‖ ≤
      chartError a amplitude t + chartError b amplitude t' := by
  simpa only [chartError, sub_self, norm_zero, Finset.sum_const_zero, zero_add] using
    chart_packet_comparison a b amplitude amplitude amplitude t t' x x' _ _
      (chart_frequency_error a) (chart_frequency_error b)
      (fun i => by rw [hmode i, hevent, native_boost_preserves_interval_pair])

/-- A transverse Maxwell polarization is represented by a four-potential
only at the continuum readout. The exterior field is independent of this
readout's choice of potential along the null mode. -/
def gaugeStep (k a : FourVector) (s : ℝ) : FourVector :=
  (a.1 + s * k.1, fun j => a.2 j + s * k.2 j)

/-- The component ordering with time first and the three spatial coordinates after it. -/
def fourCoordinate (a : FourVector) : Fin 4 → ℝ :=
  ![a.1, a.2 0, a.2 1, a.2 2]

/-- The antisymmetric Fourier field amplitude built from wave vector and polarization. -/
def maxwellFourAmplitude (k a : FourVector) (i j : Fin 4) : ℝ :=
  fourCoordinate k i * fourCoordinate a j - fourCoordinate k j * fourCoordinate a i

/-- The Fourier electromagnetic field evaluated on two test directions.
In the normalized Lorentz coordinates its time-space and spatial
components are the electric and magnetic amplitude data. -/
def maxwellPairAmplitude (k a u v : FourVector) : ℝ :=
  intervalPair k u * intervalPair a v - intervalPair k v * intervalPair a u

/-- Both source-free Fourier Maxwell equations follow from the null branch
and the transverse polarization. They are not postulated as a native update. -/
theorem maxwell_null_polarization_equations (k a u v w : FourVector)
    (hn : intervalPair k k = 0) (ha : intervalPair k a = 0) :
    maxwellPairAmplitude k a k u = 0 ∧
    intervalPair k u * maxwellPairAmplitude k a v w +
      intervalPair k v * maxwellPairAmplitude k a w u +
      intervalPair k w * maxwellPairAmplitude k a u v = 0 := by
  have hsym : intervalPair a k = intervalPair k a := by unfold intervalPair; ring
  constructor
  · simp [maxwellPairAmplitude, hn, hsym, ha]
  · unfold maxwellPairAmplitude
    ring

theorem maxwell_pair_boost (axis : Fin 3) (rapidity : ℝ) (k a u v : FourVector) :
    maxwellPairAmplitude (nativeContinuumBoost axis rapidity k)
      (nativeContinuumBoost axis rapidity a) (nativeContinuumBoost axis rapidity u)
      (nativeContinuumBoost axis rapidity v) = maxwellPairAmplitude k a u v := by
  simp [maxwellPairAmplitude, native_boost_preserves_interval_pair]

theorem maxwell_gauge_amplitude (k a : FourVector) (s : ℝ) :
    maxwellFourAmplitude k (gaugeStep k a s) = maxwellFourAmplitude k a := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [maxwellFourAmplitude, fourCoordinate, gaugeStep] <;> ring

/-- A boost can move a spatial transverse polarization out of time gauge.
Its gauge representative recovers zero temporal component and preserves
the null transversality and the exterior amplitude. -/
theorem maxwell_transverse_after_boost (axis : Fin 3) (rapidity : ℝ) (k a : FourVector)
    (hn : intervalPair k k = 0) (ha : intervalPair k a = 0)
    (henergy : (nativeContinuumBoost axis rapidity k).1 ≠ 0) :
    ∃ a' : FourVector,
      a'.1 = 0 ∧ intervalPair (nativeContinuumBoost axis rapidity k) a' = 0 ∧
      maxwellFourAmplitude (nativeContinuumBoost axis rapidity k) a' =
        maxwellFourAmplitude (nativeContinuumBoost axis rapidity k)
          (nativeContinuumBoost axis rapidity a) := by
  let k' := nativeContinuumBoost axis rapidity k
  let b := nativeContinuumBoost axis rapidity a
  let s := -b.1 / k'.1
  have hk' : intervalPair k' k' = 0 :=
    (native_boost_preserves_interval_pair axis rapidity k k).trans hn
  have hb' : intervalPair k' b = 0 :=
    (native_boost_preserves_interval_pair axis rapidity k a).trans ha
  refine ⟨gaugeStep k' b s, ?_, ?_, maxwell_gauge_amplitude k' b s⟩
  · change b.1 + (-b.1 / k'.1) * k'.1 = 0
    rw [div_mul_cancel₀ _ henergy]
    ring
  · have h : intervalPair k' (gaugeStep k' b s) =
        intervalPair k' b + s * intervalPair k' k' := by
      simp [intervalPair, gaugeStep]
      ring
    rw [h, hk', hb', mul_zero, add_zero]

end
end LeanLorentz
