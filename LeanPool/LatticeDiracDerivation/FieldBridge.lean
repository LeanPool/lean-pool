/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanEinsteinDerivation. -/
module

public import LeanPool.LatticeDiracDerivation.Core.V37Substrate
public import LeanPool.LatticeDiracDerivation.SubstrateActionFreeDirac
public import LeanPool.LatticeDiracDerivation.UniformVacuumCurrentBridge

/-! # Free Dirac Sector -/

@[expose] public section

namespace LeanEinstein.Stage2.FreeDiracSector
noncomputable section
open LeanDirac Filter Topology

/-- Copy both triplet fields from the maintained Dirac state into the V3.7 representation. -/
def state {S : Type} (q : LeanDirac.State S) : V37Substrate.State S := ⟨q.psi,q.chi⟩
/-- Copy both field velocities into the V3.7 representation. -/
def velocity {S : Type} (v : LeanDirac.Velocity S) : V37Substrate.Velocity S := ⟨v.psiDot,v.chiDot⟩
/-- Transport the reciprocal neighbor map into the V3.7 lattice structure. -/
def lattice {S : Type} (g : LeanDirac.C19Lattice S) : V37Substrate.C19Lattice S :=
  ⟨g.neighbor,g.neighbor_reverse⟩

/-- Equality before linearization, for every state, velocity and reciprocal
C19 geometry, including both directed energy sums and the radial well. -/
theorem action_agrees {S : Type} [Fintype S] (q : LeanDirac.State S)
    (v : LeanDirac.Velocity S) (g : LeanDirac.C19Lattice S) :
    V37Substrate.action (lattice g) (state q) (velocity v)=
      normalizedSubstrateC19Lagrangian q v g := by
  rw [normalized_substrate_action_uses_equal_grade_kinetic_weight]
  rfl

theorem periodic_geometry (L : ℕ) :
    lattice (periodicC19Geometry L)=V37Substrate.periodicC19Geometry L := rfl

/-- V3.7 action on a periodic Dirac Fourier mode with a specified phase and amplitude. -/
def modeAction {L : ℕ} [NeZero L] {k : LatticeMomentum}
    (mode : PeriodicC19FourierMode L k) (phase : UniformTwoChannelPhase) (a : ℝ) :=
  V37Substrate.action (V37Substrate.periodicC19Geometry L)
    (state (periodicModeState chi0 a mode phase.1))
    (velocity (periodicModeVelocity a mode phase.2))

private theorem mode_action_agrees {L : ℕ} [NeZero L] {k : LatticeMomentum}
    (mode : PeriodicC19FourierMode L k) (s : UniformTwoChannelPhase) (t : ℝ) :
    modeAction mode s t=normalizedSubstrateC19Lagrangian
      (periodicModeState chi0 t mode s.1) (periodicModeVelocity t mode s.2) (periodicC19Geometry
        L) := by
  unfold modeAction
  rw [←periodic_geometry,action_agrees]

/-- The punctured quadratic response of this repository's V3.7 action.
No value of the target Hessian is assigned at zero amplitude. -/
def ModeCertificate {L : ℕ} [NeZero L] (k : LatticeMomentum)
    (mode : PeriodicC19FourierMode L k) (s : UniformTwoChannelPhase)
    (radius : ℝ) : Prop :=
    Tendsto (fun a : ℝ => (modeAction mode s a+modeAction mode s (-a)-2*modeAction mode s 0)/a^2)
      (𝓝[≠] 0) (𝓝 (2*periodicSiteCount L*uniformVacuumModalLagrangian chi0 k s.1 s.2)) ∧
    Function.Injective (periodicFullNativeTangentEmbed mode) ∧
    periodicNativeTransverseTangentGenerator chi0 (periodicFullNativeTangentEmbed mode s)=
      periodicFullNativeTangentEmbed mode (uniformVacuumNativeGenerator chi0 k s) ∧
    |c19SpatialRemainder k|≤40*radius^4 ∧
    cubicalCovariantDiracResidual chi0 (uniformActionToStandardDirac chi0 k s)
      (uniformActionToStandardDirac chi0 k (uniformVacuumContinuumGenerator chi0 k s))
      (uniformPlaneWaveSpatialDerivative k (uniformActionToStandardDirac chi0 k s))=fun _ => 0

theorem action_to_dirac {L : ℕ} [NeZero L] (k : LatticeMomentum)
    (mode : PeriodicC19FourierMode L k) (s : UniformTwoChannelPhase)
    (radius : ℝ) (hr : 0 ≤ radius) (hk : ∀ j, |k j| ≤ radius) (small : 2 * radius ≤ 1) :
    ModeCertificate k mode s radius := by
  obtain ⟨inj,gen,_,_,_,_,⟨_,lim,_⟩,_,bound,res⟩ :=
    substrate_action_mode_to_free_dirac k mode s s.1 radius hr hk small
  refine ⟨?_,inj,gen,bound,res⟩
  apply (lim.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ) (a:=0)] with a ha
  have ne : a≠0 := ha
  simp only [periodicNormalizedSubstrateLagrangianTangentQuotient,ite_eq_right ne,
    mode_action_agrees]

/-- Positive-frequency rest mode of the very same tangent readout. Its native
amplitude is normalized here by taking the first position component to be one. -/
def rest := uniformRestPositivePhase chi0 (![1,0] : UniformCell2)

theorem rest_mode :
    uniformPhaseSpaceDensity chi0 (fun _ => 0) rest=4 ∧
    (∀ axis,uniformPhaseSpaceCurrent axis chi0 (fun _ => 0) rest=0) ∧
    cubicalCovariantDiracResidual chi0 (uniformActionToStandardDirac chi0 (fun _ => 0) rest)
      (uniformActionToStandardDirac chi0 (fun _ => 0) (uniformVacuumContinuumGenerator chi0 (fun
        _ => 0) rest))
      (uniformPlaneWaveSpatialDerivative (fun _ => 0) (uniformActionToStandardDirac chi0 (fun
        _ => 0) rest))=fun _ => 0 := by
  have mass : chi0≠0 := by norm_num [chi0]
  refine ⟨?_,fun axis => uniform_positive_rest_dirac_current_zero axis chi0 mass _,?_⟩
  · have eqn := uniform_positive_rest_density_noether_bridge chi0 mass (![1,0] : UniformCell2)
    change chi0*uniformPhaseSpaceDensity chi0 _ rest= _ at eqn
    norm_num [uniformRestPositivePhase,uniformNativePhaseDensity,uniformScalarPhasePair,
      Fin.sum_univ_two,chi0] at eqn
    change uniformPhaseSpaceDensity 19 (fun _ => 0) rest=4
    linarith only [eqn]
  · exact (action_to_dirac _ (periodicC19ZeroMode 2) rest 0 le_rfl (by simp) (by norm_num)).2.2.2.2

end
end LeanEinstein.Stage2.FreeDiracSector
