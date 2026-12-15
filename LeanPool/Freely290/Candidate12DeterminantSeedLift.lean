/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12DeterminantCatalogData
public import LeanPool.Freely290.TenFreelySeeds
public import LeanPool.Freely290.OneTwoThreeNeighborTenSeed

/-! # Candidate 12 determinant seed lift

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section
namespace Freely290

theorem candidate12DeterminantSeedLift {M : Type*} [AddCommGroup M]
    {Q : QuadraticForm ℤ M} (i : Fin 197) (k : Fin 34) (T : Matrix (Fin 4) (Fin 3) ℤ)
    (h :
      matrixSubformCheck (candidate12KnownRegularMatrix (candidate12DeterminantCross i))
          (ternaryUpperMatrix (ternarySubformCandidateCode k)) T =
        true)
    (seed : FreelySeedConclusion Q k) : Candidate12DeterminantConclusion Q i :=
  by
  intro f hf
  apply seed (f.comp T.toLin')
  apply QuadraticMap.ext
  intro x
  exact
    (congrArg (fun P : QuadraticForm ℤ (Fin 4 → ℤ) ↦ P (T.toLin' x)) hf).trans
      (congrArg (fun P : QuadraticForm ℤ (Fin 3 → ℤ) ↦ P x) (matrixSubformCheck_sound h))

end Freely290
