/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLocalMass
public import LeanPool.C187.C187WeakAdditive

/-! # Kato additive -/

public section

open Filter MeasureTheory
open scoped Distributions Topology

namespace C187.PassB

/-- On the printed global absolute Kato class, the fixed-axis mixed
distributional derivative vanishes exactly for additive interactions. -/
theorem planarKato_distributionDerivative_eq_zero_iff_ae_additive
    (k : ℕ) (hk : 0 < k) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) = 0 ↔
      ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
        ∀ᵐ z ∂volume, w z = f z.1 + h z.2 := by
  obtain ⟨hint, hmass⟩ := locallyIntegrable_and_uniformUnitMass_of_planarKato hw hKato
  exact passBDistributionDerivative_eq_zero_iff_ae_additive k hk w hint hmass

end C187.PassB
