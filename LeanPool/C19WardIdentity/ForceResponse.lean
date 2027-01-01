/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.OrbitTangent

/-! C19 Ward identity: ForceResponse results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- Full native force with the occupied matter rotation rate removed. -/
def relativeDefect (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (i : Site) : SiteVector :=
  ((vectorForce g q i).1 - rate • (q i).1, (vectorForce g q i).2)

theorem relativeDefect_zero (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (i : Site) : relativeDefect g rate q i = 0 := by
  obtain ⟨hp, hc⟩ := hq i
  apply Prod.ext
  · simp [relativeDefect, hp]
  · simp [relativeDefect, hc]

theorem matter_phase_force_response_zero (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g rate
        (rotatePsi (unitPhase t) ∘ q) i).1 j).re)
      0 0 := by
  have hzero : (fun t : ℝ => ((relativeDefect g rate
      (rotatePsi (unitPhase t) ∘ q) i).1 j).re) = fun _ => 0 := by
    funext t
    rw [relativeDefect_zero g rate _ (matter_phase_relative_orbit_all g rate q hq t) i]
    rfl
  rw [hzero]
  exact hasDerivAt_const 0 (0 : ℝ)

theorem matter_phase_force_response_im_zero (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g rate
        (rotatePsi (unitPhase t) ∘ q) i).1 j).im)
      0 0 := by
  have hzero : (fun t : ℝ => ((relativeDefect g rate
      (rotatePsi (unitPhase t) ∘ q) i).1 j).im) = fun _ => 0 := by
    funext t
    rw [relativeDefect_zero g rate _ (matter_phase_relative_orbit_all g rate q hq t) i]
    rfl
  rw [hzero]
  exact hasDerivAt_const 0 (0 : ℝ)

theorem chi_phase_relative_orbit_all (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (t : ℝ) :
    MatterRelativeEquilibrium g rate (rotateChi (unitPhase t) ∘ q) := by
  have heq : twoPhaseRotate 1 (unitPhase t) ∘ q =
      rotateChi (unitPhase t) ∘ q := by
    funext i
    simp [twoPhaseRotate, rotatePsi, rotateChi]
  rw [← heq]
  exact relative_equilibrium_two_phase_orbit g rate q hq 1 (unitPhase t)
    (by simp) (unitPhase_normSq t)

theorem chi_phase_force_response_zero (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g rate
        (rotateChi (unitPhase t) ∘ q) i).2 j).re)
      0 0 := by
  have hzero : (fun t : ℝ => ((relativeDefect g rate
      (rotateChi (unitPhase t) ∘ q) i).2 j).re) = fun _ => 0 := by
    funext t
    rw [relativeDefect_zero g rate _ (chi_phase_relative_orbit_all g rate q hq t) i]
    rfl
  rw [hzero]
  exact hasDerivAt_const 0 (0 : ℝ)

theorem chi_phase_force_response_im_zero (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (i : Site) (j : Fin 3) :
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g rate
        (rotateChi (unitPhase t) ∘ q) i).2 j).im)
      0 0 := by
  have hzero : (fun t : ℝ => ((relativeDefect g rate
      (rotateChi (unitPhase t) ∘ q) i).2 j).im) = fun _ => 0 := by
    funext t
    rw [relativeDefect_zero g rate _ (chi_phase_relative_orbit_all g rate q hq t) i]
    rfl
  rw [hzero]
  exact hasDerivAt_const 0 (0 : ℝ)

end
end C19Ward
