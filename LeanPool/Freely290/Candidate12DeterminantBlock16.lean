/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate12DeterminantCatalogData
public import LeanPool.Freely290.Candidate12Orthogonal75Bundled
public import LeanPool.Freely290.Candidate12RationalExample12DenseInterval
public import LeanPool.Freely290.Candidate12Orthogonal76Bundled
public import LeanPool.Freely290.Candidate12Orthogonal77Bundled
public import LeanPool.Freely290.Candidate12UpgradeOldFamily41Dense

/-! # Candidate 12 determinant block 16

Finite checks and representation data for escalation candidate 12.
-/


@[expose] public section
namespace Freely290

theorem candidate12DeterminantBlock16 {M : Type*} [AddCommGroup M] {Q : QuadraticForm ℤ M}
    (_ : ∀ x, 0 ≤ Q x) (hc : Checks Q critical) (j : Fin 5) :
    Candidate12DeterminantConclusion Q ⟨192 + j.val, by omega⟩ :=
  by
  fin_cases j
  · change Candidate12DeterminantConclusion Q 192
    intro f hf
    have he :=
      matrixQuadraticEqCheck_sound (A :=
        candidate12KnownRegularMatrix (candidate12DeterminantCross 192)) (B :=
        candidate12Orthogonal75BundledMatrix) (by decide +kernel)
    exact candidate12Orthogonal75Bundled_universal_of_comp hc f (hf.trans he)
  · change Candidate12DeterminantConclusion Q 193
    intro f hf
    have he :=
      matrixQuadraticEqCheck_sound (A :=
        candidate12KnownRegularMatrix (candidate12DeterminantCross 193)) (B :=
        candidate12RationalExample12Matrix) (by decide +kernel)
    apply universal_of_comp f
    rw [hf.trans he]
    exact candidate12RationalExample12DenseInterval_universal
  · change Candidate12DeterminantConclusion Q 194
    intro f hf
    have he :=
      matrixQuadraticEqCheck_sound (A :=
        candidate12KnownRegularMatrix (candidate12DeterminantCross 194)) (B :=
        candidate12Orthogonal76BundledMatrix) (by decide +kernel)
    exact candidate12Orthogonal76Bundled_universal_of_comp hc f (hf.trans he)
  · change Candidate12DeterminantConclusion Q 195
    intro f hf
    have he :=
      matrixQuadraticEqCheck_sound (A :=
        candidate12KnownRegularMatrix (candidate12DeterminantCross 195)) (B :=
        candidate12Orthogonal77BundledMatrix) (by decide +kernel)
    exact candidate12Orthogonal77Bundled_universal_of_comp hc f (hf.trans he)
  · change Candidate12DeterminantConclusion Q 196
    intro f hf
    have he :=
      matrixQuadraticEqCheck_sound (A :=
        candidate12KnownRegularMatrix (candidate12DeterminantCross 196)) (B :=
        (candidate12UpgradeOldTarget (candidate12UpgradeOldFamily41DenseIndex 0)))
        (by decide +kernel)
    exact candidate12UpgradeOldFamily41Dense_universal_of_comp 0 hc f (hf.trans he)

end Freely290
