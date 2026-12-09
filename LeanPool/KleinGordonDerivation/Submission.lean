/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon014EvolutionConvergence
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

open KleinGordonFormal Filter
open scoped Topology

challenge_pair

public theorem problem_v405_yields_klein_gordon_and_schrodinger :
    V405KleinGordonSchrodingerCertificate :=
  _root_.KleinGordonFormal.v405_yields_klein_gordon_and_schrodinger

public theorem problem_c19_hessian_isotropy :
    ∀ (xx yy zz xy xz yz : ℝ),
      2 * (positiveBonds.map fun b => (b.weight : ℝ) *
        bondHessianQuadratic b xx yy zz xy xz yz).sum =
        speedSq * (xx + yy + zz) :=
  _root_.KleinGordonFormal.c19_hessian_isotropy

public theorem problem_smooth_standard_KG_native_evolution_bound :
    ∀ (dt E0 Mt Ms T : ℝ) (n : ℕ) (f : Wave) (initial : ScalarPhase)
      (_hdt : 0 < dt) (_hdtOne : dt ≤ 1)
      (_hE0 : 0 ≤ E0) (_hMt : 0 ≤ Mt) (_hMs : 0 ≤ Ms)
      (_horizon : (n : ℝ) * dt ≤ T)
      (_hKG : ∀ t x,
        kgOperator speedSq (square chi0) f t
          (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
      (_hessian : C19HessianCompatible f)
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
      (_hessian : ∀ a, C19HessianCompatible (f a))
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
