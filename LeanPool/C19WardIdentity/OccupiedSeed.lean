/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.ForceResponse
public import LeanPool.C19Goldstone.ZeroModes

/-! C19 Ward identity: OccupiedSeed results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining C19Jeans C19Goldstone C19Bogoliubov Complex

noncomputable section

variable {Site : Type}

/-- The actual occupied background used by the published Goldstone branches,
expressed as a native vector layer. -/
def occupiedSeed : VectorLayer Site :=
  polarizedLayer (restPair seed).1 (restPair seed).2 (fun _ => 0)

/-- The full area-plus-spring force on the Goldstone background is a
rotating-frame equilibrium with its rate fixed by that background. -/
theorem occupied_seed_relative_equilibrium (g : C19Lattice Site) :
    MatterRelativeEquilibrium g (-(restRate seed)) (occupiedSeed (Site := Site)) := by
  intro i
  have hf := homogeneous_forces seed_background g i
  rw [occupiedSeed, polarized_vector_force]
  constructor
  · funext j
    fin_cases j
    · simpa [polarizedLayer, restPair, smul_eq_mul] using hf.1
    · simp [polarizedLayer]
    · simp [polarizedLayer]
  · funext j
    fin_cases j
    · simp [polarizedLayer]
    · simpa [polarizedLayer, restPair] using hf.2
    · simp [polarizedLayer, polarizedChiForce, Pi.mul_def, stencil_const]

end
end C19Ward
