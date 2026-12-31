/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.WickModel.PhotonLine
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

/-! # `PhotonLine.head` in the Wick model -/

@[expose] public section

open Complex

namespace QED.WickModel

/-- (X₁₁) The vertex photon field contracted with the indexing field of an internal photon line. -/
def PhotonLine.head {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} {C : Contraction nf nA κ}
    (g : PhotonLine C) : Wick.PhotonSlot κ :=
  (C.val.2 (.inr g.val)).getRight (Sum.isRight_iff.mpr (g.property.imp fun _ h => h.1))

end QED.WickModel

end
