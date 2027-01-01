/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.OccupiedSeed
public import LeanPool.C19Goldstone.Goldstone

/-! C19 Ward identity: OccupiedWard results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans C19Goldstone C19Bogoliubov Complex

noncomputable section

variable {Site : Type}

/-- The Goldstone seed's nonzero matter phase is the literal imaginary
coordinate derivative of its exact full-force orbit. -/
theorem occupied_seed_matter_phase_tangent (i : Site) :
    HasDerivAt
      (fun t : ℝ => ((rotatePsi (unitPhase t) (occupiedSeed (Site := Site) i)).1 0).im)
      (matterAmplitude seed) 0 := by
  simpa [occupiedSeed, polarizedLayer, restPair] using
    matter_orbit_imag_tangent (occupiedSeed (Site := Site)) i 0

/-- The other phase independently changes χ, with Ψ fixed. -/
theorem occupied_seed_chi_phase_tangent (i : Site) :
    HasDerivAt
      (fun t : ℝ => ((rotateChi (unitPhase t) (occupiedSeed (Site := Site) i)).2 1).im)
      (chiAmplitude seed) 0 := by
  simpa [occupiedSeed, polarizedLayer, restPair] using
    chi_orbit_imag_tangent (occupiedSeed (Site := Site)) i 1

theorem occupied_seed_matter_tangent_nonzero : matterAmplitude seed ≠ 0 :=
  (Real.sqrt_pos.mpr (occupation_pos seed_background.belowVacuum)).ne'

theorem occupied_seed_chi_tangent_nonzero : chiAmplitude seed ≠ 0 :=
  (Real.sqrt_pos.mpr seed_background.positive).ne'

/-- The two occupied angular directions cannot cancel one another: their
matter and chi coordinates have disjoint nonzero support. -/
theorem occupied_seed_phase_independence (a b : ℝ)
    (hm : a * (matterPhase seed).matterAngular +
      b * (chiPhase seed).matterAngular = 0)
    (hc : a * (matterPhase seed).chiAngular +
      b * (chiPhase seed).chiAngular = 0) : a = 0 ∧ b = 0 := by
  have hma : a * matterAmplitude seed = 0 := by
    simpa [matterPhase, chiPhase] using hm
  have hcb : b * chiAmplitude seed = 0 := by
    simpa [matterPhase, chiPhase] using hc
  exact ⟨(mul_eq_zero.mp hma).resolve_right occupied_seed_matter_tangent_nonzero,
    (mul_eq_zero.mp hcb).resolve_right occupied_seed_chi_tangent_nonzero⟩

/-- Both nonzero phase directions of the published occupied seed lie in the
zero response of the exact rotating-frame native force. -/
theorem occupied_seed_two_phase_force_response (g : C19Lattice Site) (i : Site) :
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g (-(restRate seed))
        (rotatePsi (unitPhase t) ∘ occupiedSeed) i).1 0).im) 0 0 ∧
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g (-(restRate seed))
        (rotateChi (unitPhase t) ∘ occupiedSeed) i).2 1).im) 0 0 := by
  exact ⟨matter_phase_force_response_im_zero g _ _
      (occupied_seed_relative_equilibrium g) i 0,
    chi_phase_force_response_im_zero g _ _
      (occupied_seed_relative_equilibrium g) i 1⟩

/-- The force-zero directions and the two finite-pitch gapless branches share
the same occupied seed and native action. The branches are imported, not
reproved or inferred from the force identity alone. -/
theorem occupied_seed_ward_and_branches (g : C19Lattice Site) (i : Site) :
    MatterRelativeEquilibrium g (-(restRate seed)) occupiedSeed ∧
    matterAmplitude seed ≠ 0 ∧ chiAmplitude seed ≠ 0 ∧
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g (-(restRate seed))
        (rotatePsi (unitPhase t) ∘ occupiedSeed) i).1 0).im) 0 0 ∧
    HasDerivAt
      (fun t : ℝ => ((relativeDefect g (-(restRate seed))
        (rotateChi (unitPhase t) ∘ occupiedSeed) i).2 1).im) 0 0 ∧
    ∃ slow fast : ℝ,
      PhaseBranch (64/1000) (65/1000) slow ∧
      PhaseBranch (2486/1000) (2487/1000) fast := by
  rcases occupied_seed_two_phase_force_response g i with ⟨hm, hc⟩
  exact ⟨occupied_seed_relative_equilibrium g,
    occupied_seed_matter_tangent_nonzero,
    occupied_seed_chi_tangent_nonzero,
    hm, hc, two_classical_phase_branches⟩

end
end C19Ward
