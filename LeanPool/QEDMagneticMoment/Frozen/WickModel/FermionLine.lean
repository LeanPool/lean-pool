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

/-! # `FermionLine` in the Wick model -/

@[expose] public section

open Complex

namespace QED.WickModel

/-- (X₈) The internal fermion lines of a contraction, indexed by the vertex `t` whose `Ψ` is
contracted with the `Ψ_bar` of a vertex (the propagator `⟨Ψ_t Ψ_bar_s⟩`). -/
abbrev FermionLine {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : Type :=
  {t : Wick.FermionVertex κ // (C.val.1 (.inr t)).isRight}

end QED.WickModel

end
