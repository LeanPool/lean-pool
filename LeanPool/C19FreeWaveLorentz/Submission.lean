/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/-
The first three exercises adapt gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The later packet, dispersion, and frame exercises use upstream commit
a0e5f05fb39a14968fe1dbcc4c5116a4c390ee7a.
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
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/
challenge_pair

open LeanLorentz BigOperators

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
