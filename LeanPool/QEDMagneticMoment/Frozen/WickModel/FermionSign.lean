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

/-! # `fermionSign` in the Wick model -/

@[expose] public section

open Complex

namespace QED.WickModel

/-- (X₅) The fermionic (Grassmann) sign of a contraction. The fields are ordered as
`Ψ(x₁) Ψ_bar(y₁) ⋯ Ψ(x_nf) Ψ_bar(y_nf) ∏_t (Ψ_bar_t Ψ_t)`, from the correlator and the bilinears
`Ψ_bar ⋯ Ψ` of
the Lagrangian. Rewriting each `Ψ_bar_t Ψ_t` as `-Ψ_t Ψ_bar_t` gives `(-1)^{#vertices with Ψ_barΨ}`
times
the product of the Grassmann-even pairs `Ψ_a Ψ_bar_a` over all fermion slots `a` (external `xᵢ ↔ yᵢ`
and vertex `t ↔ t`). Its complete contraction with pairing `σ` carries `sign σ` relative to the
reference pairing `a ↔ a`. A closed loop of `k` vertices thus has sign `(-1)^k (-1)^{k-1} = -1`. -/
def fermionSign {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ) : ℤ :=
  (-1) ^ Fintype.card (Wick.FermionVertex κ) * (Equiv.Perm.sign C.val.1 : ℤ)

end QED.WickModel

end
