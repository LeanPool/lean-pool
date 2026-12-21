/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.Line
public import LeanPool.QEDMagneticMoment.Frozen.Wick.PhotonKey
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

/-! # `IsLoopLine` in Wick contractions -/

@[expose] public section

namespace QED.Wick

/-- (V₁₅) The loop line: the internal line with the smallest label, fermion lines (by the vertex of
their `Ψ`) before photon lines (by key) (decision D-19). In a 1PI contraction every internal line
lies on a cycle, so for a 1PI one-loop contraction this is the lowest-labelled line of the
unique cycle. -/
def IsLoopLine {N : ℕ} {κ : Fin N → VertexKind} {C : Contraction κ} (f : Line C) : Prop :=
  ∀ g : Line C, (match f with | .inl f => f.val.val.val | .inr f => N + photonKey f.val) ≤
    (match g with | .inl g => g.val.val.val | .inr g => N + photonKey g.val)

end QED.Wick

end
