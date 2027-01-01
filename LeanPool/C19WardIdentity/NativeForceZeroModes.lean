/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.OccupiedWard

/-! C19 Ward identity: NativeForceZeroModes results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans C19Bogoliubov Complex

noncomputable section

variable {Site : Type}

/-- The complete two-field force defect, rather than a selected coordinate,
has zero directional response along the matter phase orbit. -/
theorem matter_phase_full_force_zero_mode (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g rate (rotatePsi (unitPhase t) ∘ q) i)
      0 0 := by
  have heq : (fun t : ℝ => relativeDefect g rate
      (rotatePsi (unitPhase t) ∘ q) i) = fun _ => 0 := by
    funext t
    exact relativeDefect_zero g rate _ (matter_phase_relative_orbit_all g rate q hq t) i
  rw [heq]
  exact hasDerivAt_const 0 (0 : SiteVector)

/-- The same complete force defect has zero response along the independent
chi phase orbit, including the chi spring and reciprocal area force. -/
theorem chi_phase_full_force_zero_mode (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g rate (rotateChi (unitPhase t) ∘ q) i)
      0 0 := by
  have heq : (fun t : ℝ => relativeDefect g rate
      (rotateChi (unitPhase t) ∘ q) i) = fun _ => 0 := by
    funext t
    exact relativeDefect_zero g rate _ (chi_phase_relative_orbit_all g rate q hq t) i
  rw [heq]
  exact hasDerivAt_const 0 (0 : SiteVector)

/-- On precisely the occupied Goldstone seed, both distinct nonzero field
phase directions are zero modes of the exact native rotating-frame force. -/
theorem occupied_seed_full_force_zero_modes (g : C19Lattice Site) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g (-(restRate seed))
        (rotatePsi (unitPhase t) ∘ occupiedSeed) i) 0 0 ∧
    HasDerivAt
      (fun t : ℝ => relativeDefect g (-(restRate seed))
        (rotateChi (unitPhase t) ∘ occupiedSeed) i) 0 0 := by
  exact ⟨matter_phase_full_force_zero_mode g _ _
      (occupied_seed_relative_equilibrium g) i,
    chi_phase_full_force_zero_mode g _ _
      (occupied_seed_relative_equilibrium g) i⟩

end
end C19Ward
