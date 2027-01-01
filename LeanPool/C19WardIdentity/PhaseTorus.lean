/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.FinalCertificate

/-! # Exact two-phase action on the native matter and substrate fields

The two phases are global, independent, and act on different components of
the same V3.7 native vector state. These are algebraic consequences of the
field representation, not new dynamical variables. -/

@[expose] public section
namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex
noncomputable section

variable {Site : Type}


/-- The exact two-phase rotation acts componentwise. -/
theorem two_phase_components (zPsi zChi : ℂ) (p : SiteVector) :
    twoPhaseRotate zPsi zChi p = (zPsi • p.1, zChi • p.2) := by
  rfl

/-- The independent phase operations commute on every native state. -/
theorem matter_chi_rotation_commute (zPsi zChi : ℂ) (p : SiteVector) :
    rotateChi zChi (rotatePsi zPsi p) =
      rotatePsi zPsi (rotateChi zChi p) := by
  rfl

/-- The two-phase identity fixes every native state. -/
theorem two_phase_identity (p : SiteVector) :
    twoPhaseRotate 1 1 p = p := by
  simp [twoPhaseRotate, rotateChi, rotatePsi]

/-- Composition multiplies the two independent phase parameters
componentwise. This exact law is the group-action certificate. -/
theorem two_phase_compose (aPsi aChi bPsi bChi : ℂ) (p : SiteVector) :
    twoPhaseRotate aPsi aChi (twoPhaseRotate bPsi bChi p) =
      twoPhaseRotate (aPsi*bPsi) (aChi*bChi) p := by
  simp [twoPhaseRotate, rotateChi, rotatePsi, mul_smul]

/-- The phase torus is abelian as an action on the two native fields. -/
theorem two_phase_compose_commutes (aPsi aChi bPsi bChi : ℂ)
    (p : SiteVector) :
    twoPhaseRotate aPsi aChi (twoPhaseRotate bPsi bChi p) =
      twoPhaseRotate bPsi bChi (twoPhaseRotate aPsi aChi p) := by
  rw [two_phase_compose, two_phase_compose]
  simp only [mul_comm]

/-- Complex conjugation supplies the inverse on unit phases without adding
an inverse field or a new action term. -/
theorem two_phase_inverse (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (p : SiteVector) :
    twoPhaseRotate (star zPsi) (star zChi)
      (twoPhaseRotate zPsi zChi p) = p := by
  rw [two_phase_compose]
  have hp : star zPsi * zPsi = 1 := by
    simpa [mul_comm, hzPsi] using Complex.mul_conj zPsi
  have hc : star zChi * zChi = 1 := by
    simpa [mul_comm, hzChi] using Complex.mul_conj zChi
  rw [hp, hc, two_phase_identity]

/-- Inverse composition also works in the opposite order. -/
theorem two_phase_inverse_right (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (p : SiteVector) :
    twoPhaseRotate zPsi zChi
      (twoPhaseRotate (star zPsi) (star zChi) p) = p := by
  rw [two_phase_compose]
  have hp : zPsi * star zPsi = 1 := by
    simpa [hzPsi] using Complex.mul_conj zPsi
  have hc : zChi * star zChi = 1 := by
    simpa [hzChi] using Complex.mul_conj zChi
  rw [hp, hc, two_phase_identity]

/-- The identity acts on an entire native field layer. -/
theorem two_phase_layer_identity (q : VectorLayer Site) :
    twoPhaseRotate 1 1 ∘ q = q := by
  funext i
  exact two_phase_identity (q i)

/-- The group law holds pointwise on a spatially varying native layer. -/
theorem two_phase_layer_compose (aPsi aChi bPsi bChi : ℂ)
    (q : VectorLayer Site) :
    twoPhaseRotate aPsi aChi ∘ (twoPhaseRotate bPsi bChi ∘ q) =
      twoPhaseRotate (aPsi*bPsi) (aChi*bChi) ∘ q := by
  funext i
  exact two_phase_compose aPsi aChi bPsi bChi (q i)

/-- Global unit rotations are reversible on every field layer. -/
theorem two_phase_layer_inverse (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (q : VectorLayer Site) :
    twoPhaseRotate (star zPsi) (star zChi) ∘
      (twoPhaseRotate zPsi zChi ∘ q) = q := by
  funext i
  exact two_phase_inverse zPsi zChi hzPsi hzChi (q i)

/-- Two-phase force covariance composes consistently: rotating twice and
then evaluating the exact force agrees with one product rotation. -/
theorem force_two_phase_composition (g : C19Lattice Site)
    (aPsi aChi bPsi bChi : ℂ)
    (haPsi : normSq aPsi = 1) (haChi : normSq aChi = 1)
    (hbPsi : normSq bPsi = 1) (hbChi : normSq bChi = 1)
    (q : VectorLayer Site) :
    vectorForce g
      (twoPhaseRotate aPsi aChi ∘ (twoPhaseRotate bPsi bChi ∘ q)) =
      twoPhaseRotate (aPsi*bPsi) (aChi*bChi) ∘ vectorForce g q := by
  rw [full_force_two_phase_ward g aPsi aChi haPsi haChi]
  rw [full_force_two_phase_ward g bPsi bChi hbPsi hbChi]
  exact two_phase_layer_compose aPsi aChi bPsi bChi (vectorForce g q)

/-- The rotating-frame equilibrium orbit is closed under a second
independent unit rotation, still on the identical native lattice. -/
theorem relative_equilibrium_phase_composition (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (aPsi aChi bPsi bChi : ℂ)
    (haPsi : normSq aPsi = 1) (haChi : normSq aChi = 1)
    (hbPsi : normSq bPsi = 1) (hbChi : normSq bChi = 1) :
    MatterRelativeEquilibrium g rate
      (twoPhaseRotate aPsi aChi ∘ (twoPhaseRotate bPsi bChi ∘ q)) := by
  apply relative_equilibrium_two_phase_orbit g rate _
    (relative_equilibrium_two_phase_orbit g rate q hq bPsi bChi hbPsi hbChi)
    aPsi aChi haPsi haChi

end
end C19Ward
