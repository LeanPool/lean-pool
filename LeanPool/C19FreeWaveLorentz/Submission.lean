/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/
module

public import LeanPool.C19FreeWaveLorentz.FreeWavePhase
public import LeanPool.C19FreeWaveLorentz.FreeWaveDispersion
public import LeanPool.C19FreeWaveLorentz.FreeBoostBand
public import LeanPool.C19FreeWaveLorentz.MassiveWaveCertificate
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
