/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.Line
public import Mathlib.Data.Option.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

/-! # `Line.ends` in Wick contractions -/

@[expose] public section

namespace QED.Wick

/-- (V₁₁) The end vertices `(tail, head)` of an internal line; momentum flows from tail to head.
A fermion line runs from the vertex of its `Ψ_bar` to the vertex of its `Ψ` (the propagator
`⟨Ψ(x) Ψ_bar(y)⟩` carries momentum from `y` to `x`, (58.19)); a photon line runs from its
smaller-key field to the other. -/
def Line.ends {N : ℕ} {κ : Fin N → VertexKind} {C : Contraction κ} : Line C → Fin N × Fin N
  | .inl f => (((C.val.1 (some f.val)).get (Option.ne_none_iff_isSome.mp f.property)).val,
      f.val.val)
  | .inr g => (g.val.1, ((C.val.2 (some g.val)).get
      (Option.isSome_iff_exists.mpr (g.property.imp fun _ h => h.1))).1)

end QED.Wick

end
