/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.GlobalPhaseNoether.Symmetry
public import LeanPool.C19Goldstone.Goldstone

/-! C19 Ward identity: Handoff results. -/

@[expose] public section

namespace C19Ward

open LeanDirac
open Complex

noncomputable section


/-- The two independent global phase rotations preserve the exact C19 action. -/
theorem exact_action_two_phase_handoff {Site : Type} {Edge : Type*}
    [Fintype Site] [Fintype Edge]
    (chi0Value B : ℝ) (zPsi zChi : ℂ)
    (hzPsi : normSq zPsi = 1) (hzChi : normSq zChi = 1)
    (s : State Site) (v : Velocity Site) (bond : Edge → Bond Site) :
    substrateLagrangian chi0Value B (LeanNoether.phaseState zPsi zChi s)
      (LeanNoether.phaseVelocity zPsi zChi v) bond =
      substrateLagrangian chi0Value B s v bond :=
  LeanNoether.substrateC19Lagrangian_phase_invariant
    chi0Value B zPsi zChi hzPsi hzChi s v bond

/-- The provider's two finite-pitch branches arise on one occupied history. -/
theorem occupied_two_branch_handoff :
    ∃ slow fast : ℝ,
      C19Goldstone.PhaseBranch (64 / 1000) (65 / 1000) slow ∧
      C19Goldstone.PhaseBranch (2486 / 1000) (2487 / 1000) fast :=
  C19Goldstone.two_classical_phase_branches

end
end C19Ward
