/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WardIdentity
meta import LeanPoolLinters.Challenge

/-! # C19WardIdentity challenge pair -/

challenge_pair

open LeanDirac Complex C19Core.CoarseGraining C19Ward

/-- The full native force transforms covariantly under two unit phases. -/
public theorem problem_full_force_two_phase_ward :
    ∀ {Site : Type}
    (g : C19Lattice Site) (zPsi zChi : ℂ)
    (_hzPsi : normSq zPsi = 1) (_hzChi : normSq zChi = 1)
    (q : VectorLayer Site),
    vectorForce g (twoPhaseRotate zPsi zChi ∘ q) =
      twoPhaseRotate zPsi zChi ∘ vectorForce g q :=
  by
    intro Site g zPsi zChi hzPsi hzChi q
    exact C19Ward.full_force_two_phase_ward g zPsi zChi hzPsi hzChi q
