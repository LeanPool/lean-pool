/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.WickModel.Contraction
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # `ExternalsAttached` in the Wick model -/

@[expose] public section

open Complex

namespace QED.WickModel

/-- (X₁₆) No external field is contracted with an external field: every external `Ψ(xᵢ)`,
`Ψ_bar(yⱼ)` and `A(zⱼ)` is contracted with a vertex field, so its propagator is an external leg. -/
def ExternalsAttached {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) :
    Prop :=
  (∀ i j : Fin nf, C.val.1 (.inl i) ≠ .inl j) ∧ ∀ i j : Fin nA, C.val.2 (.inl i) ≠ .inl j

end QED.WickModel

end
