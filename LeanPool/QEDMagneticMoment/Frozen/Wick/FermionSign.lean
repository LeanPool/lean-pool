/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Wick.Contraction
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Option
public import Mathlib.Logic.Relation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm

/-! # `fermionSign` in Wick contractions -/

@[expose] public section

namespace QED.Wick

/-- (V₆) The fermionic (Grassmann) sign of a contraction. The fields are ordered as
`Ψ(x) Ψ_bar(y) ∏_t (Ψ_bar_t Ψ_t)`, from the correlator and the bilinears `Ψ_bar ⋯ Ψ` of the
Lagrangian. Rewriting each `Ψ_bar_t Ψ_t` as `-Ψ_t Ψ_bar_t` gives `(-1)^{#vertices with Ψ_barΨ}`
times
`∏_i Ψ_i Ψ_bar_i`, whose complete contraction with pairing `σ` carries `sign σ`. -/
def fermionSign {N : ℕ} {κ : Fin N → VertexKind} (C : Contraction κ) : ℤ :=
  (-1) ^ Fintype.card (FermionVertex κ) * (Equiv.Perm.sign C.val.1 : ℤ)

end QED.Wick

end
