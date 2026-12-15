/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianProduct
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The physical Brownian absolute pair occupation and its uniform Kato bound. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- Taking the spatial supremum after the expected occupation exactly
recovers the configuration-space Kato quantity. -/
theorem configurationKato_eq_brownianOccupation {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (T : ℝ) :
    configurationKato L w T = ⨆ a : KatoConfiguration L,
      ∫⁻ ω, (∫⁻ t in Icc 0 T, ENNReal.ofReal |pairPotential w (configBrownian a t.toNNReal ω)|)
        ∂configBrownianMeasure L := by
  have hV : Measurable (fun x : KatoConfiguration L ↦ ENNReal.ofReal |pairPotential w x|) := by
    simpa only [Real.norm_eq_abs] using (measurable_pairPotential hw).norm.ennreal_ofReal
  unfold configurationKato
  congr 1
  funext a
  rw [lintegral_configBrownianOccupation a T _ hV, restrict_Ioc_eq_restrict_Icc]

/-- The actual uniformly expected absolute occupation tends to zero on
short intervals for every measurable global planar Kato interaction. -/
theorem tendsto_brownianKatoOccupation {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ⨆ a : KatoConfiguration L,
      ∫⁻ ω, (∫⁻ t in Icc 0 T, ENNReal.ofReal |pairPotential w (configBrownian a t.toNNReal ω)|)
        ∂configBrownianMeasure L) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hUpper : Tendsto (fun T ↦ (L.choose 2 : ℝ≥0∞) * planarKato w T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := (L.choose 2 : ℝ≥0∞)) hKato
        (Or.inr (ENNReal.natCast_ne_top (L.choose 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
    (fun _ ↦ bot_le) (fun T ↦ ?_)
  rw [← configurationKato_eq_brownianOccupation hw T]
  exact configurationKato_le hw T

end C187.PassB
