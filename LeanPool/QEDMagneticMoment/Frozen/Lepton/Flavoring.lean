/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Lepton.Flavors
public import LeanPool.QEDMagneticMoment.Frozen.Wick.FermionVertex

/-! # `Flavoring` in heavy-lepton contributions -/

@[expose] public section

namespace QED.Lepton

/-- (F₁) A flavouring of a vertex sequence `κ` for the flavour data `Φ`: the successor of (X₁).
The flavour of the fermion fields `Ψ_bar Ψ` of each vertex that has them; the interaction has a
gauge vertex `e Ψ_bar_f slash(A) Ψ_f` for every flavour `f`, and the counterterm vertices act on the
open-line flavour. -/
abbrev Flavoring {F : Type} (Φ : Flavors F) {N : ℕ} (κ : Fin N → Wick.VertexKind) : Type :=
  {φ : Wick.FermionVertex κ → F // ∀ t, κ t.val ≠ .gauge → φ t = Φ.openLine}

end QED.Lepton

end
