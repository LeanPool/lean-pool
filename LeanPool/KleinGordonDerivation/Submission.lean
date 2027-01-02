/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KleinGordonDerivation.Core.IndependentTauCetiTarget
public import LeanPool.KleinGordonDerivation.Core.KleinGordon010Certificate
public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence
public import LeanPool.KleinGordonDerivation.Core.KleinGordon022Integrated
public import LeanPool.KleinGordonDerivation.Core.KleinGordon023Calibration
public import LeanPool.KleinGordonDerivation.Localization.C19CombesThomas
public import LeanPool.KleinGordonDerivation.Localization.C19RotatingSector
public import LeanPool.KleinGordonDerivation.Localization.C19IntegratedTail
public import LeanPool.KleinGordonDerivation.Localization.C19NonlinearTail
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open KleinGordonFormal Filter KleinGordonFormal.Localization.Rotating
open scoped Topology BigOperators

challenge_pair

public theorem problem_v405_yields_klein_gordon_and_schrodinger :
    V405KleinGordonSchrodingerCertificate :=
  _root_.KleinGordonFormal.v405_yields_klein_gordon_and_schrodinger

public theorem problem_smooth_standard_KG_native_evolution_bound :
    ∀ (dt E0 Mt Ms T : ℝ) (n : ℕ) (f : Wave) (initial : ScalarPhase)
      (_hdt : 0 < dt) (_hdtOne : dt ≤ 1)
      (_hE0 : 0 ≤ E0) (_hMt : 0 ≤ Mt) (_hMs : 0 ≤ Ms)
      (_horizon : (n : ℝ) * dt ≤ T)
      (_hKG : ∀ t x,
        kgOperator speedSq (square chi0) f t
          (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
      (_isotropic : C19IsotropicWave f)
      (_htsmooth : ∀ x, ContDiff ℝ 4 (timeLine f x))
      (_htfourth : ∀ x s, |iteratedDeriv 4 (timeLine f x) s| ≤ Mt)
      (_hssmooth : ∀ t x b, b ∈ positiveBonds →
        ContDiff ℝ 4 (bondLine f t x b))
      (_hsfourth : ∀ t x b, b ∈ positiveBonds → ∀ s,
        |iteratedDeriv 4 (bondLine f t x b) s| ≤ Ms)
      (_hinitial : PhaseErrorBound
        (phaseFromLayers dt (sampledTrajectory dt f) 0) initial E0),
      PhaseErrorBound
        (phaseFromLayers dt (sampledTrajectory dt f) n)
        (nativePhaseEvolution dt initial n)
        (smoothErrorEnvelope T Mt dt E0 Ms) :=
  _root_.KleinGordonFormal.smooth_standard_KG_native_evolution_bound

public theorem problem_smooth_standard_KG_family_converges :
    ∀ {α : Type*} {l : Filter α}
      (T Mt : ℝ)
      (dt E0 Ms : α → ℝ) (steps : α → ℕ)
      (f : α → Wave) (initial : α → ScalarPhase)
      (_hMt : 0 ≤ Mt)
      (_hdtPos : ∀ a, 0 < dt a) (_hdtOne : ∀ a, dt a ≤ 1)
      (_hE0 : ∀ a, 0 ≤ E0 a) (_hMs : ∀ a, 0 ≤ Ms a)
      (_horizon : ∀ a, (steps a : ℝ) * dt a ≤ T)
      (_hKG : ∀ a t x,
        kgOperator speedSq (square chi0) (f a) t
          (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
      (_isotropic : ∀ a, C19IsotropicWave (f a))
      (_htsmooth : ∀ a x, ContDiff ℝ 4 (timeLine (f a) x))
      (_htfourth : ∀ a x s,
        |iteratedDeriv 4 (timeLine (f a) x) s| ≤ Mt)
      (_hssmooth : ∀ a t x b, b ∈ positiveBonds →
        ContDiff ℝ 4 (bondLine (f a) t x b))
      (_hsfourth : ∀ a t x b, b ∈ positiveBonds → ∀ s,
        |iteratedDeriv 4 (bondLine (f a) t x b) s| ≤ Ms a)
      (_hinitial : ∀ a, PhaseErrorBound
        (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) 0)
        (initial a) (E0 a))
      (_hdtLimit : Tendsto dt l (𝓝 0))
      (_hE0Limit : Tendsto E0 l (𝓝 0))
      (_hMsLimit : Tendsto Ms l (𝓝 0)),
      (∀ x, Tendsto (fun a =>
        (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
          (steps a)).position x -
        (nativePhaseEvolution (dt a) (initial a) (steps a)).position x)
        l (𝓝 0)) ∧
      (∀ x, Tendsto (fun a =>
        (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
          (steps a)).velocity x -
        (nativePhaseEvolution (dt a) (initial a) (steps a)).velocity x)
        l (𝓝 0)) :=
  _root_.KleinGordonFormal.smooth_standard_KG_family_converges

open KleinGordonFormal.Shadow KleinGordonFormal.Integrated
open KleinGordonFormal.Calibration KleinGordonFormal.Window

public theorem problem_launch_shadow :
    ∀ {h a T : ℝ} {u v : Pair}, 0 < h → h ≤ 1 / 19 →
      small h u v a → envelope a T ≤ 1 → ∀ n : ℕ, n * h ≤ T →
      PhaseErrorBound (phaseFromLayers h (fun j => (run h u v j).p) n)
        (phaseFromLayers h (tangent h u v) n) (24 * (envelope a T) ^ 3) :=
  _root_.KleinGordonFormal.Shadow.launch_shadow

public theorem problem_box_obstruction :
    ∀ f : Location → ℝ,
      ¬ Tendsto (fun n : ℕ => discrepancy f (1 / n) (box n)) atTop (𝓝 0) :=
  _root_.KleinGordonFormal.Integrated.box_obstruction

public theorem problem_agreement :
    ∀ {h : ℝ}, 0 < h → h ≤ 1 / 19 → ∀ (k : WaveVector) (N : ℕ) {ε : ℝ}, 0 < ε →
      ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ n ≤ N, ∀ m ≤ N,
        0 < power (probe h N k b) n ∧ 0 < power (clock h N k b) m ∧
        0 < reading (clock h N k b) m ∧
        |spatial h N k n b - spaceSymbol k| < ε ∧
        |temporal h N k n m b - spaceSymbol k| < ε ∧
        |temporal h N k n m b - spatial h N k n b| < ε :=
  _root_.KleinGordonFormal.Calibration.agreement

public theorem problem_native_exterior_decay_in_cells :
    ∀ (P S : Finset KleinGordonFormal.Site) (hS : S.Nonempty)
      (u : KleinGordonFormal.Site → ℝ) {gain : ℝ}, (1 / 2 < gain) →
      (∀ y ∈ P, KleinGordonFormal.Localization.boundarySource P u y ≠ 0 → y ∈ S) →
      (∀ x ∈ P, KleinGordonFormal.scalarNext KleinGordonFormal.chi0 (1 / 19)
        (fun y => gain * u y) u x = gain * u x) →
      ∀ {x : KleinGordonFormal.Site}, x ∈ P →
        |u x| ≤ 2 / KleinGordonFormal.Localization.detuning (1 / 19) gain *
          Real.exp (-(KleinGordonFormal.Localization.nativeDecayRate gain *
            KleinGordonFormal.Localization.distanceTo S hS x)) *
          Real.sqrt (∑ y ∈ P, (KleinGordonFormal.Localization.boundarySource P u y) ^ 2) :=
  _root_.KleinGordonFormal.Localization.native_exterior_decay_in_cells

public theorem problem_harmonic_native_update :
    ∀ (p r : KleinGordonFormal.Localization.Rotating.Profile) (dt θ Ω : ℝ),
      (∀ x, dt ^ 2 * KleinGordonFormal.Localization.Rotating.matterLoad p r x =
        2 * (1 - Real.cos Ω) * p x) →
      (∀ x, KleinGordonFormal.Localization.Rotating.substrateLoad p r x = 0) →
      KleinGordonFormal.nativeUpdate dt
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ - Ω), Real.sin (θ - Ω)))
        (KleinGordonFormal.Localization.Rotating.phaseField p r (Real.cos θ, Real.sin θ))
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ + Ω), Real.sin (θ + Ω))) :=
  _root_.KleinGordonFormal.Localization.Rotating.harmonic_native_update

public theorem problem_native_rotating_nonlinear_tail :
    ∀ (p r : KleinGordonFormal.Localization.Rotating.Profile) (S : Finset KleinGordonFormal.Site)
      (hS : S.Nonempty) {θ Ω M : ℝ}, 722 * (1 - Real.cos Ω) ≤ 317 →
      (∀ y, 9 ≤ r y) → (∀ y, 0 ≤ p y) → (∀ y, r y * p y ≤ M) →
      (∀ y ∉ S, 336 ≤ (r y) ^ 2) →
      KleinGordonFormal.nativeUpdate (1 / 19)
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ - Ω), Real.sin (θ - Ω)))
        (KleinGordonFormal.Localization.Rotating.phaseField p r (Real.cos θ, Real.sin θ))
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ + Ω), Real.sin (θ + Ω))) →
      ∀ (n : ℕ) (x : KleinGordonFormal.Site),
        (n : ℝ) ≤ KleinGordonFormal.Localization.distanceTo S hS x →
        p x ≤ M / 9 * (12 / 17 : ℝ)^n :=
  _root_.KleinGordonFormal.Localization.Rotating.native_rotating_nonlinear_tail

public theorem problem_native_rotating_integrated_tail :
    ∀ (p r : KleinGordonFormal.Localization.Rotating.Profile) (S : Finset KleinGordonFormal.Site)
      (_ : S.Nonempty) {θ Ω M : ℝ}, 722 * (1 - Real.cos Ω) ≤ 317 →
      (∀ y, 9 ≤ r y) → (∀ y, 0 ≤ p y) → (∀ y, r y * p y ≤ M) →
      (∀ y ∉ S, 336 ≤ (r y) ^ 2) →
      KleinGordonFormal.nativeUpdate (1 / 19)
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ - Ω), Real.sin (θ - Ω)))
        (KleinGordonFormal.Localization.Rotating.phaseField p r (Real.cos θ, Real.sin θ))
        (KleinGordonFormal.Localization.Rotating.phaseField p r
          (Real.cos (θ + Ω), Real.sin (θ + Ω))) →
      Summable p ∧ Summable (fun x => p x ^ 2) ∧
      (∀ n : ℕ, 0 ≤ (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ∧
        (∑' x, p x ^ 2) - ∑ x ∈ coreWindow S n, p x ^ 2 ≤
          6859 * S.card * (M / 9) ^ 2 * (12 / 17 : ℝ) ^ (n + 1)) ∧
      Tendsto (fun n => ∑ x ∈ coreWindow S n, p x ^ 2) atTop (𝓝 (∑' x, p x ^ 2)) :=
  _root_.KleinGordonFormal.Localization.Rotating.native_rotating_integrated_tail

open scoped Laplacian

public theorem problem_native_sampled_energy_to_independent_target :
    ∀ (ξ : FourierSpace),
    Tendsto (fun h => sampledEnergySq h (fourierWaveVector ξ)) (𝓝[≠] 0)
      (𝓝 (361 - 12 * TauCeti.laplacianSymbol ξ)) :=
  _root_.KleinGordonFormal.native_sampled_energy_to_independent_target

public theorem problem_native_kg_solves_independent_laplacian :
    ∀ (positive : Bool) (ξ x : FourierSpace) (t : ℝ),
    deriv (deriv (fun s => independentKGReadout positive ξ s x)) t -
      12 * Δ (independentKGReadout positive ξ t) x +
      361 * independentKGReadout positive ξ t x = 0 :=
  _root_.KleinGordonFormal.native_kg_solves_independent_laplacian

public theorem problem_native_rest_envelope_to_independent_phase :
    ∀ (ξ : FourierSpace) (t : ℝ),
    Tendsto (fun h => Complex.exp (((-t * scaledEnvelopeFrequency h
      (fourierWaveVector ξ) : ℝ) : ℂ) * Complex.I)) (𝓝[≠] 0)
      (𝓝 (TauCeti.phaseSymbol TauCeti.laplacianSymbol ((6 / 19 : ℝ) * t) ξ)) :=
  _root_.KleinGordonFormal.native_rest_envelope_to_independent_phase

public theorem problem_independent_native_mode_witness :
    ∀ (h : ℝ) (_hh : h ≠ 0),
    ∃ ξ : FourierSpace,
      ξ ≠ 0 ∧
      (∀ phase s, scalarNext chi0 (sampleStep h (fourierWaveVector ξ))
        (mode (scaleWave h (fourierWaveVector ξ)) (phase +
          sampleStep h (fourierWaveVector ξ) * sampledOmega h (fourierWaveVector ξ)))
        (mode (scaleWave h (fourierWaveVector ξ)) phase) s =
        mode (scaleWave h (fourierWaveVector ξ)) (phase -
          sampleStep h (fourierWaveVector ξ) * sampledOmega h (fourierWaveVector ξ)) s) ∧
      independentKGReadout true ξ 0 0 = 1 ∧
      0 < modeKineticSq (fourierWaveVector ξ) :=
  _root_.KleinGordonFormal.independent_native_mode_witness
