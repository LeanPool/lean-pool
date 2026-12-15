/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187LaplaceTimeSplit

/-! A Dyson-step Laplace transform for the physical free configuration law. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace C187.PassB

attribute [local irreducible] configFreeLaw configFreeDensity in
/-- The first transition in the configuration Dyson recursion becomes
multiplication by the exact discounted free configuration kernel. -/
theorem configLaplace_dysonStep {L : ℕ} (a : KatoConfiguration L) (q : ℝ)
    (D : KatoConfiguration L → ℝ≥0∞) (hD : Measurable D)
    (G : ℝ × KatoConfiguration L → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ t : ℝ, ∫⁻ s in Ioi (0 : ℝ), if s < t then
      ENNReal.ofReal (Real.exp (-q * t)) *
        ∫⁻ y, (D y * G (t - s, y)) ∂configFreeLaw a s.toNNReal else 0) =
    ∫⁻ y, (D y * ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * u)) * G (u, y)) *
      configFreeResolventKernel q (a, y) := by
  let K (p : ℝ × (KatoConfiguration L × KatoConfiguration L)) :=
    configFreeDensity p.1 p.2.1 p.2.2
  have hK : Measurable K := measurable_configFreeDensity L
  have hBase := laplace_dysonStep (volume : Measure (KatoConfiguration L)) K hK a q D hD G hG
  change _ = ∫⁻ y, (D y * ∫⁻ u in Ioi (0 : ℝ),
    ENNReal.ofReal (Real.exp (-q * u)) * G (u, y)) * discountedHeatKernel K q (a, y)
  rw [← hBase]
  apply lintegral_congr fun t => ?_
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with s hs
  by_cases hst : s < t
  · simp only [ite_eq_left hst, configFreeLaw_eq_density a hs]
    apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.exp (-q * t)) * z)
    have hG' : Measurable (fun y => G (t - s, y)) :=
      hG.comp (measurable_const.prodMk measurable_id)
    have hrow : Measurable (fun y => configFreeDensity s a y) :=
      hK.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hW : Measurable (fun y => D y * G (t - s, y)) := hD.mul hG'
    refine (lintegral_withDensity_eq_lintegral_mul volume hrow hW).trans ?_
    exact lintegral_congr fun y => mul_comm _ _
  · simp only [ite_eq_right hst]


end C187.PassB
