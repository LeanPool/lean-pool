/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.ChiForceWard

/-! C19 Ward identity: TwoPhaseWard results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- Two independent phase rotations on the exact Psi/chi vector layer. -/
def twoPhaseRotate (zPsi zChi : ℂ) (p : SiteVector) : SiteVector :=
  rotateChi zChi (rotatePsi zPsi p)

/-- The complete native force satisfies an exact two-phase Ward covariance
identity on every state. No equilibrium or spectral input is assumed. -/
theorem full_force_two_phase_ward (g : C19Lattice Site)
    (zPsi zChi : ℂ) (hzPsi : normSq zPsi = 1)
    (hzChi : normSq zChi = 1) (q : VectorLayer Site) :
    vectorForce g (twoPhaseRotate zPsi zChi ∘ q) =
      twoPhaseRotate zPsi zChi ∘ vectorForce g q := by
  change vectorForce g (rotateChi zChi ∘ (rotatePsi zPsi ∘ q)) =
    rotateChi zChi ∘ (rotatePsi zPsi ∘ vectorForce g q)
  rw [vectorForce_rotateChi g zChi hzChi,
    vectorForce_rotate g zPsi hzPsi]

/-- The exact force-free equation has a two-phase orbit. It is a
two-dimensional family when both native fields are nonzero. -/
theorem force_free_two_phase_orbit (g : C19Lattice Site)
    (zPsi zChi : ℂ) (hzPsi : normSq zPsi = 1)
    (hzChi : normSq zChi = 1) (q : VectorLayer Site)
    (hq : vectorForce g q = 0) :
    vectorForce g (twoPhaseRotate zPsi zChi ∘ q) = 0 := by
  rw [full_force_two_phase_ward g zPsi zChi hzPsi hzChi q, hq]
  funext i
  simp [twoPhaseRotate, rotatePsi, rotateChi]

/-- The complete two-phase orbit preserves a matter rotating-frame relative
equilibrium with live, force-balanced chi. -/
theorem relative_equilibrium_two_phase_orbit (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (zPsi zChi : ℂ) (hzPsi : normSq zPsi = 1)
    (hzChi : normSq zChi = 1) :
    MatterRelativeEquilibrium g rate (twoPhaseRotate zPsi zChi ∘ q) := by
  have hp := relative_equilibrium_phase_orbit g rate q hq zPsi hzPsi
  intro i
  rw [show (twoPhaseRotate zPsi zChi ∘ q) =
    rotateChi zChi ∘ (rotatePsi zPsi ∘ q) by rfl]
  rw [vectorForce_rotateChi g zChi hzChi]
  obtain ⟨ha, hc⟩ := hp i
  constructor
  · simpa [Function.comp_apply, rotateChi] using ha
  · simp [Function.comp_apply, rotateChi, hc]

end
end C19Ward
