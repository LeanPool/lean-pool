/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.WickModel.Contraction
public import LeanPool.QEDMagneticMoment.Frozen.Lepton.FermionFlavor

/-! # `Preserves` in heavy-lepton contributions -/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.Lepton

/-- (F₃) The contraction `C` preserves the flavouring `φ`, the successor of (X₄): the free
propagator `⟨Ψ_f Ψ_bar_g⟩` vanishes unless `f = g`. -/
def Preserves {F : Type} (Φ : Flavors F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (φ : Flavoring Φ κ) : Prop :=
  ∀ a, fermionFlavor Φ φ (C.val.1 a) = fermionFlavor Φ φ a

end QED.Lepton

end
