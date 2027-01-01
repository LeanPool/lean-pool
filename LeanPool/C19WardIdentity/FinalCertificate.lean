/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.ModeIndependence

/-! C19 Ward identity: FinalCertificate results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans C19Goldstone C19Bogoliubov Complex

noncomputable section

variable {Site : Type}

/-- One exact occupied C19 action supports the two independent phase-zero
force directions, exact nonlinear history derivatives in those directions,
and two gapless finite-pitch branches with distinct limiting angular ratios.
The spectral branch construction is inherited from Goldstone, not deduced
from covariance alone. -/
theorem occupied_classical_ward_goldstone_certificate
    (g : C19Lattice Site) (i : Site) :
    MatterRelativeEquilibrium g (-(restRate seed)) occupiedSeed ∧
    (∀ n, HistoryDerivative (fun _ : Site => 1) (matterPhase seed)
      (fun x => nativeModeHistory g seed (fun _ => 1)
        (fun _ => matterPhase seed) x n)) ∧
    (∀ n, HistoryDerivative (fun _ : Site => 1) (chiPhase seed)
      (fun x => nativeModeHistory g seed (fun _ => 1)
        (fun _ => chiPhase seed) x n)) ∧
    HasDerivAt (fun t : ℝ => relativeDefect g (-(restRate seed))
      (rotatePsi (unitPhase t) ∘ occupiedSeed) i) 0 0 ∧
    HasDerivAt (fun t : ℝ => relativeDefect g (-(restRate seed))
      (rotateChi (unitPhase t) ∘ occupiedSeed) i) 0 0 ∧
    (∃ slow fast : ℝ,
      PhaseBranch (64/1000) (65/1000) slow ∧
      PhaseBranch (2486/1000) (2487/1000) fast ∧
      chiPhaseRatio slow ≠ chiPhaseRatio fast) := by
  obtain ⟨hm, hc⟩ := occupied_seed_full_force_zero_modes g i
  exact ⟨occupied_seed_relative_equilibrium g,
    fun n => matter_phase_exact_derivative g n,
    fun n => chi_phase_exact_derivative g n,
    hm, hc, two_gapless_branch_directions_distinct⟩

end
end C19Ward
