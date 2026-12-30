/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.Frozen.Graded.FermionFlavor
public import LeanPool.QEDMagneticMoment.Frozen.WickModel.Contraction

/-! # `Preserves` in graded perturbation theory -/

@[expose] public section

open QED.WickModel (Contraction)

namespace QED.Graded

/-- (G₁′′) The contraction `C` preserves the flavouring `φ`, successor of (F₃): the free
propagator `⟨Ψ_f Ψ_bar_g⟩` vanishes unless `f = g`. -/
def Preserves {F : Type} (Φ : Lepton.Flavors F) {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind}
    (C : Contraction nf nA κ) (φ : Flavoring F κ) : Prop :=
  ∀ a, fermionFlavor Φ φ (C.val.1 a) = fermionFlavor Φ φ a

instance decidablePreserves {F : Type} [DecidableEq F] (Φ : Lepton.Flavors F)
    {nf nA N : ℕ} {κ : Fin N → Wick.VertexKind} (C : Contraction nf nA κ)
    (φ : Flavoring F κ) : Decidable (Preserves Φ C φ) := by
  unfold Preserves
  infer_instance

end QED.Graded

end
