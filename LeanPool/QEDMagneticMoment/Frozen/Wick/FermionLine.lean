/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.Contraction
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

/-! # `FermionLine` in Wick contractions -/

@[expose] public section

namespace QED.Wick

/-- (V₇) The internal fermion lines of a contraction, indexed by the vertex `t` whose `Ψ` is
contracted with the `Ψ_bar` of a vertex (the propagator `⟨Ψ_t Ψ_bar_s⟩`). -/
abbrev FermionLine {N : ℕ} {κ : Fin N → VertexKind} (C : Contraction κ) : Type :=
  {t : FermionVertex κ // C.val.1 (some t) ≠ none}

end QED.Wick

end
