/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.PhaseTorus

/-! # Exact two-parameter Ward force orbit

The full rotating-frame V3.7 force defect vanishes at every point of an
independent pair of unit-phase orbits. The resulting zero responses hold for
the whole native vector rather than a selected coordinate. This does not
assert a general Hessian formula away from the equilibrium orbit. -/

@[expose] public section
namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans Complex
noncomputable section

variable {Site : Type}

/-- Independent unit phases can be applied simultaneously to a full
rotating-frame equilibrium without altering its rate or lattice. -/
theorem relative_equilibrium_two_unit_phases (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q) (t u : ℝ) :
    MatterRelativeEquilibrium g rate
      (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ q) := by
  exact relative_equilibrium_two_phase_orbit g rate q hq
    (unitPhase t) (unitPhase u)
    (unitPhase_normSq t) (unitPhase_normSq u)

/-- The full two-field defect is exactly zero at every point of the
two-dimensional phase orbit. This is a stronger input than one tangent
calculated at the orbit's identity. -/
theorem relative_defect_two_phase_zero (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q) (t u : ℝ) (i : Site) :
    relativeDefect g rate
      (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ q) i = 0 := by
  exact relativeDefect_zero g rate _
    (relative_equilibrium_two_unit_phases g rate q hq t u) i

/-- The force defect remains zero when both phase coordinates vary with a
single parameter, even if their relative angular speed is arbitrary. -/
theorem relative_defect_coupled_phase_path_zero (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (f h : ℝ → ℝ) (t : ℝ) (i : Site) :
    relativeDefect g rate
      (twoPhaseRotate (unitPhase (f t)) (unitPhase (h t)) ∘ q) i = 0 := by
  exact relative_defect_two_phase_zero g rate q hq (f t) (h t) i

/-- The complete force response along any two-phase curve is zero at any
parameter value. No differentiability assumption on the phase functions is
needed because the exact defect is identically zero on the orbit. -/
theorem coupled_phase_force_response_zero (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (f h : ℝ → ℝ) (t₀ : ℝ) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g rate
        (twoPhaseRotate (unitPhase (f t)) (unitPhase (h t)) ∘ q) i)
      0 t₀ := by
  have heq : (fun t : ℝ => relativeDefect g rate
      (twoPhaseRotate (unitPhase (f t)) (unitPhase (h t)) ∘ q) i) =
      fun _ => 0 := by
    funext t
    exact relative_defect_coupled_phase_path_zero g rate q hq f h t i
  rw [heq]
  exact hasDerivAt_const t₀ (0 : SiteVector)

/-- Independent matter-phase response vanishes at every point of the full
two-phase orbit, including after an arbitrary fixed χ rotation. -/
theorem matter_response_on_chi_rotated_orbit (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (u t₀ : ℝ) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g rate
        (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ q) i)
      0 t₀ := by
  exact coupled_phase_force_response_zero g rate q hq id
    (fun _ => u) t₀ i

/-- Independent χ-phase response vanishes after any fixed matter rotation. -/
theorem chi_response_on_matter_rotated_orbit (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (t u₀ : ℝ) (i : Site) :
    HasDerivAt
      (fun u : ℝ => relativeDefect g rate
        (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ q) i)
      0 u₀ := by
  exact coupled_phase_force_response_zero g rate q hq
    (fun _ => t) id u₀ i

/-- A path where the phase coordinates counter-rotate has zero complete
force response. The relative phase need not be held fixed. -/
theorem counter_rotating_force_response_zero (g : C19Lattice Site)
    (rate : ℝ) (q : VectorLayer Site)
    (hq : MatterRelativeEquilibrium g rate q)
    (a b t₀ : ℝ) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g rate
        (twoPhaseRotate (unitPhase (a+t)) (unitPhase (b-t)) ∘ q) i)
      0 t₀ := by
  exact coupled_phase_force_response_zero g rate q hq
    (fun t => a+t) (fun t => b-t) t₀ i

/-- The occupied Goldstone seed has an exact two-dimensional zero-defect
force orbit, with its rate derived from the same V3.7 action. -/
theorem occupied_seed_two_phase_defect_zero (g : C19Lattice Site)
    (t u : ℝ) (i : Site) :
    relativeDefect g (-(restRate C19Bogoliubov.seed))
      (twoPhaseRotate (unitPhase t) (unitPhase u) ∘ occupiedSeed) i = 0 := by
  exact relative_defect_two_phase_zero g _ _
    (occupied_seed_relative_equilibrium g) t u i

/-- The two-parameter occupied orbit has zero full-vector response along
every parameterized pair of phases. -/
theorem occupied_seed_coupled_response_zero (g : C19Lattice Site)
    (f h : ℝ → ℝ) (t₀ : ℝ) (i : Site) :
    HasDerivAt
      (fun t : ℝ => relativeDefect g (-(restRate C19Bogoliubov.seed))
        (twoPhaseRotate (unitPhase (f t)) (unitPhase (h t)) ∘ occupiedSeed) i)
      0 t₀ := by
  exact coupled_phase_force_response_zero g _ _
    (occupied_seed_relative_equilibrium g) f h t₀ i

/-- Both coordinate force responses vanish on the same occupied state and
at arbitrary points of the orbit. -/
theorem occupied_seed_two_coordinate_responses (g : C19Lattice Site)
    (t u : ℝ) (i : Site) :
    HasDerivAt
      (fun x : ℝ => relativeDefect g (-(restRate C19Bogoliubov.seed))
        (twoPhaseRotate (unitPhase x) (unitPhase u) ∘ occupiedSeed) i)
      0 t ∧
    HasDerivAt
      (fun y : ℝ => relativeDefect g (-(restRate C19Bogoliubov.seed))
        (twoPhaseRotate (unitPhase t) (unitPhase y) ∘ occupiedSeed) i)
      0 u := by
  exact ⟨matter_response_on_chi_rotated_orbit g _ _
      (occupied_seed_relative_equilibrium g) u t i,
    chi_response_on_matter_rotated_orbit g _ _
      (occupied_seed_relative_equilibrium g) t u i⟩

end
end C19Ward
