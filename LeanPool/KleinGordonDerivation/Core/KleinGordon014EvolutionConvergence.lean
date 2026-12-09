/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon013SmoothConsistency

/-! # General smooth-reference evolution convergence -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Filter
open scoped Topology

/-!
This stage turns Stage 13's explicit finite-time estimate into a genuine
convergence theorem for families of arbitrary smooth, non-plane-wave
Klein--Gordon reference trajectories.
-/

/-- Explicit finite-horizon error envelope for smooth KG references. -/
def smoothErrorEnvelope (T Mt dt E0 Ms : ℝ) : ℝ :=
  Real.exp ((forceLipschitz + 1) * T) *
    (E0 + T * (Mt * dt^2 / 12 + 2 * Ms))

/-- Native scalar trajectory obtained by iterating the exact phase step. -/
def nativePhaseEvolution (dt : ℝ) (initial : ScalarPhase) : ℕ → ScalarPhase
  | 0 => initial
  | n + 1 => phaseStep dt (nativePhaseEvolution dt initial n)

theorem smoothErrorEnvelope_tendsto_zero {α : Type*} {l : Filter α}
    (T Mt : ℝ) (dt E0 Ms : α → ℝ)
    (hdt : Tendsto dt l (𝓝 0))
    (hE0 : Tendsto E0 l (𝓝 0))
    (hMs : Tendsto Ms l (𝓝 0)) :
    Tendsto (fun a => smoothErrorEnvelope T Mt (dt a) (E0 a) (Ms a))
      l (𝓝 0) := by
  have hdt2 : Tendsto (fun a => (dt a)^2) l (𝓝 0) := by
    simpa using hdt.pow 2
  have htime : Tendsto (fun a => Mt * (dt a)^2 / 12) l (𝓝 0) := by
    convert (tendsto_const_nhds.mul hdt2).div_const 12 using 1
    simp
  have hspace : Tendsto (fun a => 2 * Ms a) l (𝓝 0) := by
    convert tendsto_const_nhds.mul hMs using 1
    simp
  have hdefect : Tendsto (fun a => Mt * (dt a)^2 / 12 + 2 * Ms a)
      l (𝓝 0) := by
    simpa using htime.add hspace
  have hinside : Tendsto
      (fun a => E0 a + T * (Mt * (dt a)^2 / 12 + 2 * Ms a))
      l (𝓝 0) := by
    convert hE0.add (tendsto_const_nhds.mul hdefect) using 1
    simp
  have hmul := (tendsto_const_nhds : Tendsto
    (fun _ : α => Real.exp ((forceLipschitz + 1) * T)) l
    (𝓝 (Real.exp ((forceLipschitz + 1) * T)))).mul hinside
  simpa [smoothErrorEnvelope] using hmul

theorem phaseErrorBound_tendsto_zero {α : Type*} {l : Filter α}
    (reference lattice : α → ScalarPhase) (error : α → ℝ)
    (hbound : ∀ a, PhaseErrorBound (reference a) (lattice a) (error a))
    (herror : Tendsto error l (𝓝 0)) :
    (∀ x, Tendsto (fun a => (reference a).position x - (lattice a).position x)
      l (𝓝 0)) ∧
    (∀ x, Tendsto (fun a => (reference a).velocity x - (lattice a).velocity x)
      l (𝓝 0)) := by
  constructor
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · exact Eventually.of_forall fun a => by
        simpa [PhaseErrorBound, PhaseBound, ScalarPhase.sub, Real.norm_eq_abs]
          using (hbound a).1 x
    · simpa using herror
  · intro x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · exact Eventually.of_forall fun a => by
        simpa [PhaseErrorBound, PhaseBound, ScalarPhase.sub, Real.norm_eq_abs]
          using (hbound a).2 x
    · simpa using herror

/-- If the time step, initial mismatch, and long-wave fourth-directional
defect all vanish, then the exact native lattice trajectories converge at
every site, in both position and staggered velocity, to arbitrary smooth
standard Klein--Gordon reference trajectories satisfying C19 isotropy. -/
theorem smooth_standard_KG_layer_family_converges
    {α : Type*} {l : Filter α}
    (T Mt : ℝ)
    (dt E0 Ms : α → ℝ) (steps : α → ℕ)
    (f : α → Wave) (lattice : α → ℕ → Site → ℝ)
    (hMt : 0 ≤ Mt)
    (hdtPos : ∀ a, 0 < dt a) (hdtOne : ∀ a, dt a ≤ 1)
    (hE0 : ∀ a, 0 ≤ E0 a) (hMs : ∀ a, 0 ≤ Ms a)
    (horizon : ∀ a, (steps a : ℝ) * dt a ≤ T)
    (hKG : ∀ a t x,
      kgOperator speedSq (square chi0) (f a) t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hessian : ∀ a, C19HessianCompatible (f a))
    (htsmooth : ∀ a x, ContDiff ℝ 4 (timeLine (f a) x))
    (htfourth : ∀ a x s,
      |iteratedDeriv 4 (timeLine (f a) x) s| ≤ Mt)
    (hssmooth : ∀ a t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine (f a) t x b))
    (hsfourth : ∀ a t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine (f a) t x b) s| ≤ Ms a)
    (hlattice : ∀ a j x,
      lattice a (j + 2) x = scalarNext chi0 (dt a)
        (lattice a j) (lattice a (j + 1)) x)
    (hinitial : ∀ a,
      PhaseErrorBound
        (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) 0)
        (phaseFromLayers (dt a) (lattice a) 0) (E0 a))
    (hdtLimit : Tendsto dt l (𝓝 0))
    (hE0Limit : Tendsto E0 l (𝓝 0))
    (hMsLimit : Tendsto Ms l (𝓝 0)) :
    (∀ x, Tendsto (fun a =>
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
        (steps a)).position x -
      (phaseFromLayers (dt a) (lattice a) (steps a)).position x) l (𝓝 0)) ∧
    (∀ x, Tendsto (fun a =>
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
        (steps a)).velocity x -
      (phaseFromLayers (dt a) (lattice a) (steps a)).velocity x) l (𝓝 0)) := by
  apply phaseErrorBound_tendsto_zero
    (fun a => phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
      (steps a))
    (fun a => phaseFromLayers (dt a) (lattice a) (steps a))
    (fun a => smoothErrorEnvelope T Mt (dt a) (E0 a) (Ms a))
  · intro a
    simpa [smoothErrorEnvelope] using
      smooth_standard_KG_general_convergence
        (dt a) (E0 a) Mt (Ms a) T (steps a) (f a) (lattice a)
        (hdtPos a) (hdtOne a) (hE0 a) hMt (hMs a) (horizon a)
        (hKG a) (c19_hessian_compatible_isotropic (f a) (hessian a))
        (htsmooth a) (htfourth a)
        (hssmooth a) (hsfourth a) (hlattice a) (hinitial a)
  · exact smoothErrorEnvelope_tendsto_zero T Mt dt E0 Ms
      hdtLimit hE0Limit hMsLimit

/-- Explicit error bound for the exact native evolution constructed by
iterating `phaseStep`; no external lattice history is assumed. -/
theorem smooth_standard_KG_native_evolution_bound
    (dt E0 Mt Ms T : ℝ) (n : ℕ) (f : Wave) (initial : ScalarPhase)
    (hdt : 0 < dt) (hdtOne : dt ≤ 1)
    (hE0 : 0 ≤ E0) (hMt : 0 ≤ Mt) (hMs : 0 ≤ Ms)
    (horizon : (n : ℝ) * dt ≤ T)
    (hKG : ∀ t x,
      kgOperator speedSq (square chi0) f t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hessian : C19HessianCompatible f)
    (htsmooth : ∀ x, ContDiff ℝ 4 (timeLine f x))
    (htfourth : ∀ x s, |iteratedDeriv 4 (timeLine f x) s| ≤ Mt)
    (hssmooth : ∀ t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine f t x b))
    (hsfourth : ∀ t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine f t x b) s| ≤ Ms)
    (hinitial : PhaseErrorBound
      (phaseFromLayers dt (sampledTrajectory dt f) 0) initial E0) :
    PhaseErrorBound
      (phaseFromLayers dt (sampledTrajectory dt f) n)
      (nativePhaseEvolution dt initial n)
      (smoothErrorEnvelope T Mt dt E0 Ms) := by
  let R := Mt * dt^2 / 12 + 2 * Ms
  have hR : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsolve := standard_KG_and_hessian_solve_directional f hKG hessian
  have hresidual := smooth_reference_residual_bound dt Mt Ms f hdt hMs
    hsolve htsmooth htfourth hssmooth hsfourth
  have hiter := general_phase_iteration_bound dt E0 R
    (phaseFromLayers dt (sampledTrajectory dt f))
    (nativePhaseEvolution dt initial)
    (centeredResidual dt (sampledTrajectory dt f))
    hdt.le hdtOne hE0 hR
    (fun j => phaseFromLayers_forced_step dt
      (sampledTrajectory dt f) j hdt.ne')
    (fun _ => rfl) hinitial hresidual n
  apply phaseErrorBound_mono hiter
  simpa [R, smoothErrorEnvelope] using
    iterationError_finite_time_bound dt E0 R T n hdt.le hE0 hR horizon

/-- General non-plane-wave convergence of the constructed native evolution.
The conclusion is sitewise convergence of both field position and staggered
velocity on every fixed finite time horizon. -/
theorem smooth_standard_KG_family_converges
    {α : Type*} {l : Filter α}
    (T Mt : ℝ)
    (dt E0 Ms : α → ℝ) (steps : α → ℕ)
    (f : α → Wave) (initial : α → ScalarPhase)
    (hMt : 0 ≤ Mt)
    (hdtPos : ∀ a, 0 < dt a) (hdtOne : ∀ a, dt a ≤ 1)
    (hE0 : ∀ a, 0 ≤ E0 a) (hMs : ∀ a, 0 ≤ Ms a)
    (horizon : ∀ a, (steps a : ℝ) * dt a ≤ T)
    (hKG : ∀ a t x,
      kgOperator speedSq (square chi0) (f a) t
        (sitePoint x).1 (sitePoint x).2.1 (sitePoint x).2.2 = 0)
    (hessian : ∀ a, C19HessianCompatible (f a))
    (htsmooth : ∀ a x, ContDiff ℝ 4 (timeLine (f a) x))
    (htfourth : ∀ a x s,
      |iteratedDeriv 4 (timeLine (f a) x) s| ≤ Mt)
    (hssmooth : ∀ a t x b, b ∈ positiveBonds →
      ContDiff ℝ 4 (bondLine (f a) t x b))
    (hsfourth : ∀ a t x b, b ∈ positiveBonds → ∀ s,
      |iteratedDeriv 4 (bondLine (f a) t x b) s| ≤ Ms a)
    (hinitial : ∀ a, PhaseErrorBound
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a)) 0)
      (initial a) (E0 a))
    (hdtLimit : Tendsto dt l (𝓝 0))
    (hE0Limit : Tendsto E0 l (𝓝 0))
    (hMsLimit : Tendsto Ms l (𝓝 0)) :
    (∀ x, Tendsto (fun a =>
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
        (steps a)).position x -
      (nativePhaseEvolution (dt a) (initial a) (steps a)).position x)
      l (𝓝 0)) ∧
    (∀ x, Tendsto (fun a =>
      (phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
        (steps a)).velocity x -
      (nativePhaseEvolution (dt a) (initial a) (steps a)).velocity x)
      l (𝓝 0)) := by
  apply phaseErrorBound_tendsto_zero
    (fun a => phaseFromLayers (dt a) (sampledTrajectory (dt a) (f a))
      (steps a))
    (fun a => nativePhaseEvolution (dt a) (initial a) (steps a))
    (fun a => smoothErrorEnvelope T Mt (dt a) (E0 a) (Ms a))
  · intro a
    exact smooth_standard_KG_native_evolution_bound
      (dt a) (E0 a) Mt (Ms a) T (steps a) (f a) (initial a)
      (hdtPos a) (hdtOne a) (hE0 a) hMt (hMs a) (horizon a)
      (hKG a) (hessian a) (htsmooth a) (htfourth a)
      (hssmooth a) (hsfourth a) (hinitial a)
  · exact smoothErrorEnvelope_tendsto_zero T Mt dt E0 Ms
      hdtLimit hE0Limit hMsLimit

end
end KleinGordonFormal
