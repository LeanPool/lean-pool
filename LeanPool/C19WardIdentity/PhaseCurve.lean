/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.TwoPhaseWard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! C19 Ward identity: PhaseCurve results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- The unfitted unit-speed phase parameter for an inhabitant's native field. -/
def unitPhase (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

theorem unitPhase_normSq (t : ℝ) : normSq (unitPhase t) = 1 := by
  rw [Complex.normSq_apply]
  change Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1
  nlinarith [Real.sin_sq_add_cos_sq t]

theorem unitPhase_zero : unitPhase 0 = 1 := by
  apply Complex.ext <;> simp [unitPhase]

/-- The real component of the native phase has zero first-order change. -/
theorem unitPhase_re_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ => (unitPhase t).re) 0 0 := by
  simpa [unitPhase] using Real.hasDerivAt_cos 0

/-- The imaginary component is the nonzero phase generator at zero. -/
theorem unitPhase_im_hasDerivAt_zero :
    HasDerivAt (fun t : ℝ => (unitPhase t).im) 1 0 := by
  simpa [unitPhase] using Real.hasDerivAt_sin 0

/-- Every global matter-phase point on an exact relative-equilibrium orbit
has the same vanishing native rotating-frame force defect. -/
theorem matter_phase_relative_orbit_all (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (t : ℝ) :
    MatterRelativeEquilibrium g rate (rotatePsi (unitPhase t) ∘ q) :=
  relative_equilibrium_phase_orbit g rate q hq (unitPhase t) (unitPhase_normSq t)

end
end C19Ward
