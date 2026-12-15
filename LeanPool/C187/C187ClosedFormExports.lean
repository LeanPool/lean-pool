/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187PhysicalWeakResolvent
import all LeanPool.C187.C187PhysicalWeakResolvent

/-! The checked closed form interfaces used by the cutoff limit. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ}

/-- The actual closed physical form is symmetric on real data. -/
theorem symmetric_nativePhysicalForm (ωx ωy g : ℝ) (w : KatoPlane → ℝ)
    (u v : ConfigurationL2 N M) :
    physicalForm ωx ωy g w u v = physicalForm ωx ωy g w v u :=
  physicalForm_symmetric ωx ωy g w u v

/-- At a positive shift the exact closed form has a coercive graph realization. -/
theorem exists_continuous_nativeShiftedForm {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w) (ωx ωy g : ℝ) :
    ∃ shift > (0 : ℝ), ∃ A : oscillatorHilbertGraph N M ωx ωy →L[ℝ]
        oscillatorHilbertGraph N M ωx ωy →L[ℝ] ℝ,
      IsCoercive A ∧ ∀ z y, A z y =
        physicalForm ωx ωy g w (oscillatorHilbertState N M ωx ωy z)
          (oscillatorHilbertState N M ωx ωy y) +
          shift * ⟪oscillatorHilbertState N M ωx ωy z, oscillatorHilbertState N M ωx ωy y⟫_ℝ :=
  exists_continuous_shiftedForm hw hrel ωx ωy g

end C187.PassB

end
