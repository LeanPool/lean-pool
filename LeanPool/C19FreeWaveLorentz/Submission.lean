/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/-
The first three exercises adapt gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The later packet, dispersion, and frame exercises use upstream commit
a0e5f05fb39a14968fe1dbcc4c5116a4c390ee7a, with the collected rotation
revision at 63307b2a2c82d27e4cebdbd56b67887a3b00070f.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/
module

public import LeanPool.C19FreeWaveLorentz.FreeWavePhase
public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion
public import LeanPool.C19FreeWaveLorentz.FreeBoostBand
public import LeanPool.C19FreeWaveLorentz.MassiveWaveCertificate
public import LeanPool.C19FreeWaveLorentz.MatterPacketInterference
public import LeanPool.C19FreeWaveLorentz.DiracPacketAmplitude
public import LeanPool.C19FreeWaveLorentz.DiracPacketFrame
public import LeanPool.C19FreeWaveLorentz.RotationReadout
public import LeanPool.C19FreeWaveLorentz.DiracPacketWindow
public import LeanPool.C19FreeWaveLorentz.FixedBoostRefinement
public import LeanPool.C19FreeWaveLorentz.CommonClock
public import LeanPool.C19FreeWaveLorentz.MovingFringe
public import LeanPool.C19FreeWaveLorentz.TauCetiBridge
public import LeanPool.C19FreeWaveLorentz.ThomasWigner
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/
challenge_pair

open LeanLorentz BigOperators Filter Topology LeanEinstein.V37Substrate

public theorem problem_free_wave_frame_refinement :
    ∀ {I : Type*} [Fintype I] {branch : PropagatingBranch},
      ∀ (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
        (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep),
      ∀ (_hstepA : a.dt ≤ 1 / 4) (_hstepB : b.dt ≤ 1 / 4)
        (_hmode : ∀ i, observedMomentum branch (b.k i) =
          steps.foldl (fun v step => step.apply v) (observedMomentum branch (a.k i)))
        (_hevent : observedEvent t' x' =
          steps.foldl (fun v step => step.apply v) (observedEvent t x)),
      ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
        ((∑ i, ‖nativeA i - reference i‖) + |t| *
          ((∑ i, ‖reference i‖) * freeFrequencyEnvelope branch a.dt a.radius)) +
        ((∑ i, ‖nativeB i - reference i‖) + |t'| *
          ((∑ i, ‖reference i‖) * freeFrequencyEnvelope branch b.dt b.radius)) :=
  _root_.LeanLorentz.free_wave_frame_refinement

public theorem problem_centered_equal_wavelength_bound :
    ∀ (branch : PropagatingBranch) (k k' : LeanDirac.LatticeMomentum) (r dt θ θ' : ℝ),
      ∀ (_hr : 0 ≤ r) (_hk : ∀ j, |k j| ≤ r) (_hk' : ∀ j, |k' j| ≤ r)
        (_hsmall : 2 * r ≤ 1) (_hequal : momentumNormSq k = momentumNormSq k')
        (_hdt : 0 < dt) (_hθ : θ ∈ Set.Icc 0 1) (_hθ' : θ' ∈ Set.Icc 0 1)
        (_hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
        (_hlaw' : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch k'),
      |(θ / dt) ^ 2 - (θ' / dt) ^ 2| ≤ (12 / 125 : ℝ) * momentumNormSq k ^ 3 :=
  _root_.LeanLorentz.centered_equal_wavelength_bound

public theorem problem_construct_axially_boosted_free_chart :
    ∀ {I : Type*} {branch : PropagatingBranch},
      ∀ (a : PacketChart I branch) (axis : Fin 3) (η radius dt : ℝ),
      ∀ (_hr : 0 ≤ radius) (_hsmall : 2 * radius ≤ 1)
        (_hboost : axialPacketBoostRadius branch a.radius η ≤ radius)
        (_hdt : 0 < dt) (_hstep : dt ≤ 1 / 40),
      ∃ b : PacketChart I branch, b.radius = radius ∧ b.dt = dt ∧
        ∀ i, observedMomentum branch (b.k i) =
          nativeContinuumBoost axis η (observedMomentum branch (a.k i)) :=
  _root_.LeanLorentz.construct_axially_boosted_free_chart

public theorem problem_massive_wave_frame_refinement :
    ∀ {I : Type*} [Fintype I],
      ∀ (a b : PacketChart I .matter) (nativeA nativeB reference : I → ℂ)
        (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep),
      ∀ (_hstepA : a.dt ≤ 1 / 40) (_hstepB : b.dt ≤ 1 / 40)
        (_hmode : ∀ i, observedMomentum .matter (b.k i) =
          steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i)))
        (_hevent : observedEvent t' x' =
          steps.foldl (fun v step => step.apply v) (observedEvent t x)),
      ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
        ((∑ i, ‖nativeA i - reference i‖) + (∑ i, ‖nativeB i - reference i‖)) +
          ∑ i, ‖reference i‖ * matterPacketPhaseError a b t t' i :=
  _root_.LeanLorentz.massive_wave_frame_refinement


public theorem problem_massive_wave_interference_bound :
    ∀ {I : Type*} [Fintype I],
      ∀ (a b : PacketChart I .matter) (nativeA nativeB reference : I → ℂ)
      (t t' : ℝ) (x x' : Fin 3 → ℝ) (_hstepA : a.dt ≤ 1 / 40) (_hstepB : b.dt ≤ 1 / 40),
      ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
        ((∑ i, ‖nativeA i - reference i‖) + (∑ i, ‖nativeB i - reference i‖)) +
          (‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖ +
            (correctedMatterPacketRemainder a reference t +
              correctedMatterPacketRemainder b reference t')) :=
  _root_.LeanLorentz.massive_wave_interference_bound

public theorem problem_dirac_axial_packet_interference_bound :
    ∀ {I : Type*} [Fintype I],
      ∀ (a b : PacketChart I .matter) (data : I → LeanDirac.UniformTwoChannelPhase)
      (axis : Fin 3) (η t t' : ℝ) (x x' : Fin 3 → ℝ) (j : Fin 4)
      (_hstepA : a.dt ≤ 1 / 40) (_hstepB : b.dt ≤ 1 / 40)
      (_hsolve : ∀ i, diracChartResidual a i (data i) = 0)
      (_hmode : ∀ i, observedMomentum .matter (b.k i) =
        nativeContinuumBoost axis η (observedMomentum .matter (a.k i)))
      (_hevent : observedEvent t' x' = nativeContinuumBoost axis η (observedEvent t x)),
      let boosted := boostedDiracChartData a b axis η data
      let reference i := diracChartSpinor a i (data i) j
      let nativeA i := centeredDiracChartSpinor a i (data i).1 j
      let nativeB i := LeanDirac.standardCubicalFiniteBoost axis (-η)
        (centeredDiracChartSpinor b i (boosted i).1) j
      let factor := |Real.cosh ((-η) / 2)| + |Real.sinh ((-η) / 2)|
      let correctedGap :=
        ‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖
      let signedSum := ∑ i, ‖reference i‖ * |t * matterFrequencyCorrection a.dt (a.k i) -
        t' * matterFrequencyCorrection b.dt (b.k i)|
      ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
        ((∑ i, diracChartAmplitudeError a i (data i).1) +
          (∑ i, factor * diracChartAmplitudeError b i (boosted i).1)) +
        (min correctedGap signedSum +
          (correctedMatterPacketRemainder a reference t +
            correctedMatterPacketRemainder b reference t')) :=
  _root_.LeanLorentz.dirac_axial_packet_interference_bound

public theorem problem_centered_equal_wavelength_sharp :
    ∀ (branch : PropagatingBranch)
      (k k' : LeanDirac.LatticeMomentum) (r dt θ θ' : ℝ)
      (_hr : 0 ≤ r) (_hk : ∀ j, |k j| ≤ r) (_hk' : ∀ j, |k' j| ≤ r)
      (_hsmall : 2 * r ≤ 1) (_hequal : momentumNormSq k = momentumNormSq k')
      (_hdt : 0 < dt) (_hθ : θ ∈ Set.Icc 0 1) (_hθ' : θ' ∈ Set.Icc 0 1)
      (_hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
      (_hlaw' : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch k'),
      |(θ / dt) ^ 2 - (θ' / dt) ^ 2| ≤
        (36 / 25 : ℝ) * (momentumNormSq k ^ 3 / 60 + momentumNormSq k ^ 4 / 560) :=
  _root_.LeanLorentz.centered_equal_wavelength_sharp

public theorem problem_dirac_frame_packet_bound :
    ∀ {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → LeanDirac.UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (_hstepA : a.dt ≤ 1 / 40) (_hstepB : b.dt ≤ 1 / 40)
    (_hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (_hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i)))
    (_hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)),
      let forward := steps.map FrameStep.spinorStep
      let backward := LeanDirac.covariantObservableInverseLorentzWord forward
      let moved := transportedDiracChartData a b steps data
      let reference (j : Fin 4) (i : I) := diracChartSpinor a i (data i) j
      let nativeA (j : Fin 4) (i : I) := centeredDiracChartSpinor a i (data i).1 j
      let nativeB (j : Fin 4) (i : I) := LeanDirac.covariantObservableApplyLorentzWord backward
        (centeredDiracChartSpinor b i (moved i).1) j
      let amp := (∑ i, diracChartAmplitudeError a i (data i).1) +
        (∑ i, (backward.map diracStepErrorFactor).prod * diracChartAmplitudeError b i (moved i).1)
      let phase (j : Fin 4) :=
        min (‖correctedMatterPacket a (reference j) t x -
            correctedMatterPacket b (reference j) t' x'‖)
          (∑ i, ‖reference j i‖ *
            |t * matterFrequencyCorrection a.dt (a.k i) -
              t' * matterFrequencyCorrection b.dt (b.k i)|) +
        (correctedMatterPacketRemainder a (reference j) t +
          correctedMatterPacketRemainder b (reference j) t')
      diracSpinorSize (fun j => chartPacket a (nativeA j) t x - chartPacket b (nativeB j) t' x') ≤
        Real.sqrt (∑ j, (amp + phase j) ^ 2) :=
  _root_.LeanLorentz.dirac_frame_packet_bound

public theorem problem_face_diagonal_frame_direction :
    ∀ (η energy : ℝ),
      (faceDiagonalFrame η).foldl (fun value step => step.apply value)
        (energy, fun _ => 0) =
        (Real.cosh η * energy,
          ![Real.sqrt 2 / 2 * Real.sinh η * energy,
            Real.sqrt 2 / 2 * Real.sinh η * energy, 0]) :=
  _root_.LeanLorentz.face_diagonal_frame_direction

public theorem problem_clock_fringe_motion_correction :
    ∀ (q ω clock movingClock duration displacement : ℝ)
    (_hclock : clock ≠ 0) (_hmoving : movingClock ≠ 0) (_htime : duration ≠ 0),
      let optical := (ω * duration - q * displacement) / (2 * Real.pi)
      let fringes := q * displacement / (2 * Real.pi)
      let receiver := movingClock * duration / (2 * Real.pi)
      let reference := clock * duration / (2 * Real.pi)
      ((optical + fringes) / receiver) * (receiver / reference) = ω / clock :=
  _root_.LeanLorentz.clock_fringe_motion_correction

public theorem problem_aligned_material_receiver_residual :
    ∀ {S : Type} (g : C19Lattice S) (state : State S) (i : S),
      let p := state.psi
      let c := state.chi
      let gy := Stage1Native.scalarC19Laplacian g (fun j => cartesianCross (c j) (p j) 1) i
      let gx := Stage1Native.scalarC19Laplacian g (fun j => cartesianCross (c j) (p j) 0) i
      let basis := Stage1Native.scalarC19Laplacian g (fun j => c j 2 * p j 0) i
      let mix := Stage1Native.scalarC19Laplacian g (fun j => c j 0 * p j 2) i
      let aligned := -(2 / (chi0 : ℂ) ^ 2) * (gx * star (c i 1) - gy * star (c i 0))
      aligned = (2 / (chi0 : ℂ) ^ 2) * basis * star (c i 0) -
          (2 / (chi0 : ℂ) ^ 2) * (mix * star (c i 0) + gx * star (c i 1)) :=
  _root_.LeanLorentz.aligned_material_receiver_residual

public theorem problem_clock_normalized_axis_face_rotation :
    ∀ (v r dt axis face clock : ℝ)
    (_hr : 0 ≤ r) (_hsmall : 2 * r ≤ 1)
    (_ha : ∀ j, |axialMomentum (Real.sqrt 2 * v) j| ≤ r)
    (_hf : ∀ j, |(![v, v, 0] : LeanDirac.LatticeMomentum) j| ≤ r)
    (_hv : v ≠ 0) (_hdt : 0 < dt) (_hclock : 0 ≤ clock)
    (_hrest : 2 * (1 - Real.cos clock) =
      dt ^ 2 * branchNativeSq .matter (axialMomentum 0))
    (_haxis : axis ∈ Set.Icc 0 1) (_hface : face ∈ Set.Icc 0 1)
    (_hla : 2 * (1 - Real.cos axis) =
      dt ^ 2 * branchNativeSq .light (axialMomentum (Real.sqrt 2 * v)))
    (_hlf : 2 * (1 - Real.cos face) =
      dt ^ 2 * branchNativeSq .light ![v, v, 0]),
      let s := 2 * v ^ 2
      let restRate := clock / dt
      let gap := (face / clock) ^ 2 - (axis / clock) ^ 2
      0 < (s ^ 3 / 60 - s ^ 4 / 560) / restRate ^ 2 ∧
        (s ^ 3 / 60 - s ^ 4 / 560) / restRate ^ 2 ≤ gap ∧
        gap ≤ (36 / 25 : ℝ) * (s ^ 3 / 60 + s ^ 4 / 560) / restRate ^ 2 :=
  _root_.LeanLorentz.clock_normalized_axis_face_rotation

public theorem problem_dirac_joint_packet_bound :
    ∀ {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (steps : List FrameStep)
    (data : I → LeanDirac.UniformTwoChannelPhase)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (_hA : a.dt ≤ 1 / 40) (_hB : b.dt ≤ 1 / 40),
      let amplitudes := diracFrameAmplitudes a b steps data
      diracSpinorSize (fun j => chartPacket a (amplitudes.1 j) t x -
        chartPacket b (amplitudes.2 j) t' x') ≤ Real.sqrt (∑ j,
          (‖correctedMatterPacket a (amplitudes.1 j) t x -
            correctedMatterPacket b (amplitudes.2 j) t' x'‖ +
          (correctedMatterPacketRemainder a (amplitudes.1 j) t +
            correctedMatterPacketRemainder b (amplitudes.2 j) t')) ^ 2) :=
  _root_.LeanLorentz.dirac_joint_packet_bound

public theorem problem_dirac_packet_window_bound :
    ∀ {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (steps : List FrameStep)
    (data : I → LeanDirac.UniformTwoChannelPhase)
    (timeBound timeShiftBound : ℝ) (_hA : a.dt ≤ 1 / 40) (_hB : b.dt ≤ 1 / 40)
    (_hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))),
      let amplitudes := diracFrameAmplitudes a b steps data
      ∀ (t t' : ℝ) (x x' : Fin 3 → ℝ), |t| ≤ timeBound → |t' - t| ≤ timeShiftBound →
        observedEvent t' x' = steps.foldl (fun v step => step.apply v) (observedEvent t x) →
        diracSpinorSize (fun j => chartPacket a (amplitudes.1 j) t x -
          chartPacket b (amplitudes.2 j) t' x') ≤
          Real.sqrt (∑ j, packetWindowBudget a b (amplitudes.1 j) (amplitudes.2 j)
            timeBound timeShiftBound ^ 2) :=
  _root_.LeanLorentz.dirac_packet_window_bound

public theorem problem_fixed_boost_rest_dispersion_floor :
    ∀ (η dt θ : ℝ)
    (_hη : η ≠ 0) (_hband : |axialRestBoostMomentum η| ≤ 1 / 2) (_hdt : 0 < dt)
    (_hθ : θ ∈ Set.Icc 0 1)
    (_hlaw : 2 * (1 - Real.cos θ) =
      dt ^ 2 * branchNativeSq .matter (axialMomentum (axialRestBoostMomentum η)))
    (_hstep : (12 / 121 : ℝ) * dt ^ 2 *
      branchNativeSq .matter (axialMomentum (axialRestBoostMomentum η)) ^ 2 ≤
        (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4),
      0 < (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4 ∧
        (119 / 240 : ℝ) * axialRestBoostMomentum η ^ 4 ≤
          branchContinuumSq .matter (axialMomentum (axialRestBoostMomentum η)) - (θ / dt) ^ 2 :=
  _root_.LeanLorentz.fixed_boost_rest_dispersion_floor

public theorem problem_fixed_calibrated_cell_cannot_shrink :
    ∀ {α : Type*} {l : Filter α} [NeBot l]
    (cell tick nativeGap : α → ℝ) (mass speed : ℝ)
    (_htick : ∀ n, tick n ≠ 0) (_hgap : ∀ n, nativeGap n ≠ 0)
    (_hmass : 0 < mass) (_hspeed : 0 < speed)
    (_hnative : Tendsto nativeGap l (𝓝 chi0))
    (_hfrequency : Tendsto (fun n => nativeGap n / tick n) l (𝓝 mass))
    (_hcone : Tendsto (fun n => LeanDirac.c19ContinuumSpeed * cell n / tick n)
      l (𝓝 speed)),
      ¬ Tendsto cell l (𝓝 0) :=
  _root_.LeanLorentz.fixed_calibrated_cell_cannot_shrink

public theorem problem_rotation_pair_exists :
    ∀ (dt v : ℝ) (_hd : 0 < dt) (_ht : dt ≤ 1 / 40)
    (_h0 : 0 < 2 * v ^ 2) (_hs : 2 * v ^ 2 ≤ 1 / 4),
    Nonempty (RotationPair dt v) :=
  _root_.LeanLorentz.rotation_pair_exists

public theorem problem_rotation_pair_calibration :
    ∀ (dt v : ℝ) (p : RotationPair dt v)
    (_hd : 0 < dt) (_h0 : 0 < 2 * v ^ 2) (_hs : 2 * v ^ 2 ≤ 1 / 4),
    let ε := (p.matterGap - p.lightGap) / 4
    0 < p.lightGap ∧ p.lightGap < p.matterGap ∧
    27 * dt ^ 2 * p.nativeGap / 4 ≤ ε ∧ ε ≤ 364 * dt ^ 2 * p.nativeGap / 4 ∧
    ∀ e, (∃ L R f g, p.Fits L R f g e) ↔ ε ≤ e :=
  _root_.LeanLorentz.rotation_pair_calibration

public theorem problem_rotation_pair_fixed_wavelength :
    ∀ {ι : Type*} {l : Filter ι}
    (dt : ι → ℝ) (v : ℝ)
    (p : ∀ i, RotationPair (dt i) v) (_hd : ∀ i, 0 < dt i)
    (_h0 : 0 < 2 * v ^ 2) (_hs : 2 * v ^ 2 ≤ 1 / 4) (_ht : Tendsto dt l (𝓝 0)),
    let limit := (faceSymbol v - axisSymbol v) / chi0 ^ 2
    0 < limit ∧ Tendsto (fun i => (p i).lightGap) l (𝓝 limit) ∧
      Tendsto (fun i => (p i).matterGap) l (𝓝 limit) :=
  _root_.LeanLorentz.rotation_pair_fixed_wavelength

public theorem problem_rotation_pair_joint_limit :
    ∀ {ι : Type*} {l : Filter ι}
    (dt v : ι → ℝ)
    (p : ∀ i, RotationPair (dt i) (v i)) (_hd : ∀ i, 0 < dt i)
    (_h0 : ∀ i, 0 < 2 * v i ^ 2) (_hs : ∀ i, 2 * v i ^ 2 ≤ 1 / 4)
    (_ht : Tendsto dt l (𝓝 0)) (_hw : Tendsto v l (𝓝 0)),
    Tendsto (fun i => (p i).lightGap / (2 * v i ^ 2) ^ 3) l (𝓝 (1 / 60 / chi0 ^ 2)) ∧
    Tendsto (fun i => (p i).matterGap / (2 * v i ^ 2) ^ 3) l (𝓝 (1 / 60 / chi0 ^ 2)) ∧
    Tendsto (fun i => ((p i).matterGap - (p i).lightGap) /
      (dt i ^ 2 * (2 * v i ^ 2) ^ 3)) l (𝓝 (1 / 360)) :=
  _root_.LeanLorentz.rotation_pair_joint_limit

open LeanLorentz.MovingFringe LeanDirac Real

public theorem problem_signed_record :
    ∀ (k : ℝ) (_hk : k = π / 2 ∨ k = -(π / 2)) (n : ℤ)
    (p : ℤ → ℤ → ℝ) (offset : ℤ → ℝ) (ε : ℝ)
    (_noise : ∀ m ∈ [n, n + 1], ∀ j ∈ [(-1 : ℤ), 0, 1, 2],
      |p m j - offset m - power k m j| ≤ 2 * ε)
    (_margin : 4 * ε + 2 * ε ^ 2 < sin slip),
    (0 < observedTurn p n ↔ k = π / 2) ∧ (observedTurn p n < 0 ↔ k = -(π / 2)) :=
  _root_.LeanLorentz.MovingFringe.signed_record

open LeanLorentz.TauCetiBridge

/-- The selected native continuum shell readout transforms under the independent Lorentzian Spin
group action in each of the three signed axial charts. -/
public theorem problem_native_observed_shell_tauCeti :
    ∀ (branch : PropagatingBranch) (axis : Fin 3)
    (r : ℝ) (k : LeanDirac.LatticeMomentum),
      coordinates axis (observedMomentum branch (boostedWaveMomentum branch axis r k)) =
      spinLift (signedRapidity axis r) • coordinates axis (observedMomentum branch k) :=
  _root_.LeanLorentz.TauCetiBridge.native_observed_shell_tauCeti

/-- For prepared native input and output packet charts satisfying the imported spin action on their
observed mode and event coordinates, finite-spacing phase error remains bounded by the two
existing native chart errors. -/
public theorem problem_native_packet_tauCeti_phase_bound :
    ∀ {J : Type*} [Fintype J] {branch :
  PropagatingBranch}
    (a b : PacketChart J branch) (amplitude : J → ℂ) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (axis : Fin 3) (r : ℝ)
    (_ : ∀ i, coordinates axis (observedMomentum branch (b.k i)) =
      spinLift (signedRapidity axis r) • coordinates axis (observedMomentum branch (a.k i)))
    (_ : coordinates axis (observedEvent t' x') =
      spinLift (signedRapidity axis r) • coordinates axis (observedEvent t x)),
      ‖chartPacket a amplitude t x - chartPacket b amplitude t' x'‖ ≤
      chartError a amplitude t + chartError b amplitude t' :=
  _root_.LeanLorentz.TauCetiBridge.native_packet_tauCeti_phase_bound

/-- A genuinely nonzero massive boost connects prepared rest and moving charts with native axial
momenta 0 and 1/8, exact imported shell action and unit input packet amplitude. -/
public theorem problem_native_nonzero_tauCeti_matter_boost :
    ∃ (r : ℝ) (a b : PacketChart Unit .matter), r ≠ 0 ∧
      a.k () = axialMomentum 0 ∧ b.k () = axialMomentum (1/8) ∧
      coordinates 0 (observedMomentum .matter (b.k ())) =
        spinLift (signedRapidity 0 r) • coordinates 0 (observedMomentum .matter (a.k ())) ∧
      chartPacket a (fun _ => 1) 0 (fun _ => 0) = 1 :=
  _root_.LeanLorentz.TauCetiBridge.native_nonzero_tauCeti_matter_boost

public theorem problem_inherited_half_commutator_01 :
    ∀ (z : CubicalCell4),
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 0 (standardCubicalBoost 1 z) component -
       standardCubicalBoost 1 (standardCubicalBoost 0 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 2 z component :=
  _root_.LeanLorentz.inherited_half_commutator_01

public theorem problem_inherited_half_commutator_12 :
    ∀ (z : CubicalCell4),
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 1 (standardCubicalBoost 2 z) component -
       standardCubicalBoost 2 (standardCubicalBoost 1 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 0 z component :=
  _root_.LeanLorentz.inherited_half_commutator_12

public theorem problem_inherited_half_commutator_20 :
    ∀ (z : CubicalCell4),
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 2 (standardCubicalBoost 0 z) component -
       standardCubicalBoost 0 (standardCubicalBoost 2 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 1 z component :=
  _root_.LeanLorentz.inherited_half_commutator_20

public theorem problem_finite_boost_order_defect_01 :
    ∀ (a b : ℝ) (z : CubicalCell4),
    (fun component =>
      standardCubicalFiniteBoost 0 a
          (standardCubicalFiniteBoost 1 b z) component -
        standardCubicalFiniteBoost 1 b
          (standardCubicalFiniteBoost 0 a z) component) =
      fun component =>
        2 * (Real.sinh (a / 2) : ℂ) * (Real.sinh (b / 2) : ℂ) *
          standardCubicalPlaneBivector 2 z component :=
  _root_.LeanLorentz.finite_boost_order_defect_01

public theorem problem_finite_wigner_spinor_factorization :
    ∀ (a b : ℝ) (z : CubicalCell4),
    finiteWignerRotor a b (finiteResultantBoost a b z) =
      standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) :=
  _root_.LeanLorentz.finite_wigner_spinor_factorization

public theorem problem_finite_resultant_boost_mass_shell :
    ∀ (a b : ℝ),
    finiteBoostEvenNorm a b ^ 2 -
      finiteResultantX a b ^ 2 - finiteResultantY a b ^ 2 = 1 :=
  _root_.LeanLorentz.finite_resultant_boost_mass_shell

public theorem problem_finite_wigner_angle_ratio :
    ∀ (a b : ℝ),
    Real.tan (-(finiteWignerAngle a b / 2)) =
      finiteBoostPlane a b / finiteBoostScalar a b :=
  _root_.LeanLorentz.finite_wigner_angle_ratio

public theorem problem_finite_wigner_rotor_eq_inherited_turn :
    ∀ (a b : ℝ) (z : CubicalCell4),
    finiteWignerRotor a b z =
      standardCubicalContinuousTurn (finiteWignerAngle a b) 2 z :=
  _root_.LeanLorentz.finite_wigner_rotor_eq_inherited_turn

public theorem problem_finite_wigner_inherited_turn_factorization :
    ∀ (a b : ℝ) (z : CubicalCell4),
    standardCubicalContinuousTurn (finiteWignerAngle a b) 2
        (finiteResultantBoost a b z) =
      standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) :=
  _root_.LeanLorentz.finite_wigner_inherited_turn_factorization
