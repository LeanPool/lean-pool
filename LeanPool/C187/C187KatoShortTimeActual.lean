/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianKatoOccupation
public import LeanPool.C187.C187BrownianContinuousConfiguration
public import LeanPool.C187.C187PhysicalKhasminskii

/-!
# Short-time exponential bound from the physical planar Kato assumption

For any fixed nonnegative rate, the uniform configuration Kato bound
makes the literal absolute pair-potential occupation uniformly small.
The short-time Khasminskii estimate then holds for the continuous
configuration paths.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

/-- The nonnegative weight is the absolute value of the literal signed
many-particle pair sum, scaled by the chosen rate. -/
noncomputable def scaledAbsolutePairWeight {L : ℕ} (w : KatoPlane → ℝ)
    (c : ℝ) (x : KatoConfiguration L) : ℝ≥0∞ :=
  ENNReal.ofReal (c * |pairPotential w x|)

private theorem measurable_scaledAbsolutePairWeight {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (c : ℝ) :
    Measurable (scaledAbsolutePairWeight (L := L) w c) := by
  unfold scaledAbsolutePairWeight
  have hm : Measurable (fun x : KatoConfiguration L => |pairPotential w x|) := by
    simpa only [Real.norm_eq_abs] using (measurable_pairPotential hw).norm
  exact (hm.const_mul c).ennreal_ofReal

/-- On one positive interval, the scaled first occupation estimate is at
most one half uniformly over times and starting configurations. -/
theorem exists_configKato_scaled_short_first {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Icc 0 τ, ∀ x : KatoConfiguration L,
      (∫⁻ s in Icc 0 t, ∫⁻ y, scaledAbsolutePairWeight w c y
        ∂configFreeLaw x s.toNNReal) ≤ (2 : ℝ≥0∞)⁻¹ := by
  let U (x : KatoConfiguration L) := ENNReal.ofReal |pairPotential w x|
  have hscale (x : KatoConfiguration L) :
      scaledAbsolutePairWeight w c x = ENNReal.ofReal c * U x :=
    ENNReal.ofReal_mul hc
  have hK : Tendsto (configurationKato L w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    change Tendsto (fun T => configurationKato L w T) (𝓝[>] (0 : ℝ)) (𝓝 0)
    simp_rw [configurationKato_eq_brownianOccupation (L := L) hw]
    exact tendsto_brownianKatoOccupation (L := L) hw hKato
  have hscaled : Tendsto (fun T => ENNReal.ofReal c * configurationKato L w T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal c) hK
      (Or.inr ENNReal.ofReal_ne_top)
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal c * configurationKato L w τ < (2 : ℝ≥0∞)⁻¹ :=
    hscaled.eventually_lt tendsto_const_nhds (by simp)
  have hpos : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ, hτ, hτbound⟩ := (hpos.and hsmall).exists
  refine ⟨τ, hτ, ?_⟩
  intro t ht x
  have hbase : (∫⁻ s in Icc 0 t, ∫⁻ y, U y ∂configFreeLaw x s.toNNReal) ≤
      configurationKato L w τ := by
    calc
      _ ≤ ∫⁻ s in Icc 0 τ, ∫⁻ y, U y ∂configFreeLaw x s.toNNReal :=
        lintegral_mono_set (Icc_subset_Icc_right ht.2)
      _ = ∫⁻ s in Ioc 0 τ, ∫⁻ y, U y ∂configFreeLaw x s.toNNReal := by
        rw [restrict_Ioc_eq_restrict_Icc]
      _ ≤ _ := le_iSup (fun b : KatoConfiguration L =>
        ∫⁻ s in Ioc 0 τ, ∫⁻ y, U y ∂configFreeLaw b s.toNNReal) x
  calc
    _ = ∫⁻ s in Icc 0 t, ENNReal.ofReal c * (∫⁻ y, U y ∂configFreeLaw x s.toNNReal) := by
      apply lintegral_congr
      intro s
      simp_rw [hscale]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal c * (∫⁻ s in Icc 0 t, ∫⁻ y, U y ∂configFreeLaw x s.toNNReal) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * configurationKato L w τ := mul_le_mul_right hbase _
    _ ≤ _ := hτbound.le

/-- At every rate c ≥ 0 the continuous native configuration occupation
is finite almost surely and has exponential expectation at most two,
uniformly on a positive short interval and across starting configurations. -/
theorem continuousConfigBrownian_khasminskii_of_planarKato {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ T ∈ Icc 0 τ, ∀ a : KatoConfiguration L,
      (∀ᵐ ω ∂configBrownianMeasure L,
        (∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w c
          (continuousConfigBrownian a s.toNNReal ω)) ≠ ∞) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp
        ((∫⁻ s in Icc 0 T, scaledAbsolutePairWeight w c
          (continuousConfigBrownian a s.toNNReal ω)).toReal)) ∂configBrownianMeasure L) ≤ 2 := by
  obtain ⟨τ, hτ, hfirst⟩ := exists_configKato_scaled_short_first (L := L) hw hKato c hc
  refine ⟨τ, hτ, ?_⟩
  intro T hT a
  have hq : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  have hnative :=
    configBrownian_khasminskii_shortTime (scaledAbsolutePairWeight w c)
      (measurable_scaledAbsolutePairWeight hw c) hq hfirst T hT a
  have htwo : (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ = 2 := by
    rw [← ENNReal.tsum_geometric, ENNReal.tsum_geometric_two]
  have heq := ae_continuousConfigBrownianOccupation_eq a T (scaledAbsolutePairWeight w c)
  refine ⟨?_, ?_⟩
  · filter_upwards [heq, hnative.1] with ω hω hfin
    rw [hω]
    exact hfin
  · have hsame := lintegral_congr_ae (heq.mono fun _ h =>
      congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Real.exp z.toReal)) h)
    exact hsame.le.trans (htwo ▸ hnative.2)

end C187.PassB
