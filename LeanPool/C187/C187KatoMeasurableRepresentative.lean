/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AdditiveAxisMass

/-! # Kato measurable representative -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Distributions Topology

namespace C187.PassB

/-- The exact absolute Kato modulus depends only on the interaction's
Lebesgue almost-everywhere equivalence class. -/
theorem planarKato_congr_ae {w v : KatoPlane → ℝ}
    (h : w =ᵐ[volume] v) : planarKato w = planarKato v := by
  funext T
  unfold planarKato
  congr 1
  funext a
  refine lintegral_congr fun t => ?_
  unfold pairHeatAverage
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

/-- A Borel representative of the Lebesgue-measurable physical interaction
preserves the Kato modulus and transfers local integrability and mass back
to the original almost-everywhere class. -/
theorem locallyIntegrable_and_uniformUnitMass_of_aeMeasurable_planarKato
    {w : KatoPlane → ℝ} (hw : AEMeasurable w volume)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    LocallyIntegrable w volume ∧
      ∃ B : ℝ, ∀ a : KatoPlane, (∫ z in closedBall a 1, |w z|) ≤ B := by
  have hv : Tendsto (planarKato (hw.mk w)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← planarKato_congr_ae hw.ae_eq_mk]
    exact hKato
  obtain ⟨hint, B, hmass⟩ := locallyIntegrable_and_uniformUnitMass_of_planarKato hw.measurable_mk hv
  refine ⟨hint.congr hw.ae_eq_mk.symm, B, fun a => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae (hw.ae_eq_mk.mono fun z hz => congrArg abs hz))]
  exact hmass a

/-- The distributional additivity equivalence also holds for the full
Lebesgue-measurable Kato class, allowing modifications on null sets. -/
theorem aeMeasurable_planarKato_distributionDerivative_eq_zero_iff_ae_additive
    (k : ℕ) (hk : 0 < k) {w : KatoPlane → ℝ} (hw : AEMeasurable w volume)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    passBDistributionDerivative k (Distribution.ofFun ⊤ w volume ⊤) = 0 ↔
      ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
        ∀ᵐ z ∂volume, w z = f z.1 + h z.2 := by
  obtain ⟨hi, hm⟩ := locallyIntegrable_and_uniformUnitMass_of_aeMeasurable_planarKato hw hKato
  exact passBDistributionDerivative_eq_zero_iff_ae_additive k hk w hi hm

end C187.PassB
