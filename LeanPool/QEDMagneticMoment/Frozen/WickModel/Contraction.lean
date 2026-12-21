/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.FermionVertex
public import LeanPool.QEDMagneticMoment.Frozen.Wick.PhotonSlot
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

/-! # `Contraction` in the Wick model -/

@[expose] public section

open Complex

namespace QED.WickModel

/-- (X₃) The Wick contractions of the fields of the correlator
`⟨Ψ(x₁) Ψ_bar(y₁) ⋯ Ψ(x_nf) Ψ_bar(y_nf) A(z₁) ⋯ A(z_nA)⟩` with interaction vertices `κ`
((58.17)–(58.18); decision D-23.2), with the fermion and photon fields (V₃), (V₄) of packet 5.
The first component `σ` pairs each `Ψ` field with a `Ψ_bar` field: on the `Ψ` side `inl i` is the
external `Ψ(xᵢ)`, on the `Ψ_bar` side `inl i` is the external `Ψ_bar(yᵢ)`, and `inr t` is the field
of
vertex `t`; the value `σ a = b` means that the `Ψ` at `a` is contracted with the `Ψ_bar` at `b`.
The second component is a fixed-point-free involution pairing the photon fields, `inl j` being
the external `A(zⱼ)`. Flavors are not part of a contraction: they are summed in (X₂₆). -/
abbrev Contraction (nf nA : ℕ) {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  {c : Equiv.Perm (Fin nf ⊕ Wick.FermionVertex κ) × Equiv.Perm (Fin nA ⊕ Wick.PhotonSlot κ) //
    ∀ b, c.2 (c.2 b) = b ∧ c.2 b ≠ b}

end QED.WickModel

end
