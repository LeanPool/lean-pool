/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity.FirstWard

/-! C19 Ward identity: ForceOrbit results. -/

@[expose] public section

namespace C19Ward

open LeanDirac C19Core.CoarseGraining Complex

noncomputable section

variable {Site : Type}

/-- The full native two-field force at any globally matter-rotated state is
the rotation of its original force. This uses the exact area and chi spring. -/
theorem matter_force_ward (g : C19Lattice Site) (z : ℂ)
    (hz : normSq z = 1) (q : VectorLayer Site) :
    vectorForce g (rotatePsi z ∘ q) = rotatePsi z ∘ vectorForce g q :=
  vectorForce_rotate g z hz q

/-- A force-free state carries a whole unit-phase family of force-free states. -/
theorem matter_phase_force_free_orbit (g : C19Lattice Site) (z : ℂ)
    (hz : normSq z = 1) (q : VectorLayer Site)
    (hq : vectorForce g q = 0) :
    vectorForce g (rotatePsi z ∘ q) = 0 := by
  rw [matter_force_ward g z hz q, hq]
  funext i
  simp [rotatePsi]

/-- A relative equilibrium has a matter force proportional to the matter
amplitude and zero chi force. The coefficient is native, not fitted here. -/
def MatterRelativeEquilibrium (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) : Prop :=
  ∀ i, (vectorForce g q i).1 = rate • (q i).1 ∧
    (vectorForce g q i).2 = 0

/-- Global matter phase preserves any relative-equilibrium family of the
exact two-field force, including a rotating occupied preparation. -/
theorem relative_equilibrium_phase_orbit (g : C19Lattice Site) (rate : ℝ)
    (q : VectorLayer Site) (hq : MatterRelativeEquilibrium g rate q)
    (z : ℂ) (hz : normSq z = 1) :
    MatterRelativeEquilibrium g rate (rotatePsi z ∘ q) := by
  intro i
  rw [matter_force_ward g z hz q]
  obtain ⟨hp, hc⟩ := hq i
  constructor
  · simp only [Function.comp_apply, rotatePsi, hp]
    exact (SMulCommClass.smul_comm rate z (q i).1).symm
  · simp [Function.comp_apply, rotatePsi, hc]

end
end C19Ward
