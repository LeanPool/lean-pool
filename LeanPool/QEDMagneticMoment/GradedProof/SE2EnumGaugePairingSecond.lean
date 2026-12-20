/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Modified from QED-dev for Lean Pool. -/

module

public import LeanPool.QEDMagneticMoment.GradedProof.SE2EnumGaugeData

/-! # Second photon pairing of four-gauge self-energy contractions -/

@[expose] public section

namespace QED.GradedProof.SE2

open QED.WickModel QED.TwoLoop.Enumeration

theorem classifyGaugePairingSecond :
    ∀ σ : Equiv.Perm (Fin 1 ⊕ Wick.FermionVertex kindsGggg),
      IsOnePI (withGaugePairing 1 σ) ↔ ∃ D ∈ onePIGggg, D = withGaugePairing 1 σ := by
  decide +kernel

end QED.GradedProof.SE2

end
