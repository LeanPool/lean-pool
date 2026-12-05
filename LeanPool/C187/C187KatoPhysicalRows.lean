/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187FreeHeatDensity
public import LeanPool.C187.C187KatoResolvent

/-! # Kato physical rows -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace C187.PassB

/-- The positive free resolvent kernel in the labeled configuration space. -/
noncomputable def configFreeResolventKernel {L : ℕ} (rate : ℝ)
    (ab : KatoConfiguration L × KatoConfiguration L) : ℝ≥0∞ :=
  discountedHeatKernel (fun p ↦ configFreeDensity p.1 p.2.1 p.2.2) rate ab

theorem measurable_configFreeResolventKernel (L : ℕ) (rate : ℝ) :
    Measurable (configFreeResolventKernel (L := L) rate) :=
  measurable_discountedHeatKernel (measurable_configFreeDensity L) rate

theorem configFreeResolventKernel_symmetric {L : ℕ} (rate : ℝ)
    (a b : KatoConfiguration L) :
    configFreeResolventKernel rate (a, b) = configFreeResolventKernel rate (b, a) :=
  discountedHeatKernel_symmetric (fun t _ x y ↦ configFreeDensity_symmetric t x y) rate a b

private theorem lintegral_configFreeDensity_weighted {L : ℕ} {W : KatoConfiguration L → ℝ≥0∞}
    (hW : Measurable W) {t : ℝ} (ht : 0 < t) (a : KatoConfiguration L) :
    (∫⁻ y, W y * configFreeDensity t a y) = ∫⁻ y, W y ∂configFreeLaw a t.toNNReal := by
  let μ : Measure (KatoConfiguration L) := volume
  have hpair : Measurable (fun y : KatoConfiguration L ↦ (t, (a, y))) := by
    exact measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hd := (measurable_configFreeDensity L).comp hpair
  change Measurable (configFreeDensity (L := L) t a) at hd
  calc
    (∫⁻ y, W y * configFreeDensity t a y ∂μ) = ∫⁻ y, configFreeDensity t a y * W y ∂μ :=
      lintegral_congr (fun _ ↦ mul_comm _ _)
    _ = ∫⁻ y, W y ∂μ.withDensity (configFreeDensity t a) :=
      (lintegral_withDensity_eq_lintegral_mul μ hd hW).symm
    _ = ∫⁻ y, W y ∂configFreeLaw a t.toNNReal :=
      congrArg (fun ν ↦ ∫⁻ y, W y ∂ν) (configFreeLaw_eq_density a ht).symm

/-- The full many-body free resolvent row against the actual absolute pair
sum is controlled by the labeled configuration occupation bound. -/
theorem configFreeResolventKernel_row_le {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) {T : ℝ} (hT : 0 < T) (a : KatoConfiguration L) :
    (∫⁻ y, ENNReal.ofReal |pairPotential w y| *
      configFreeResolventKernel (Real.log 2 / T) (a, y)) ≤ 2 * configurationKato L w T := by
  let W : KatoConfiguration L → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |pairPotential w y|
  have hW : Measurable W :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_pairPotential hw))
  let P : ℝ → KatoConfiguration L → Measure (KatoConfiguration L) :=
    fun t x ↦ configFreeLaw x t.toNNReal
  let Q : ℝ × KatoConfiguration L → ℝ≥0∞ :=
    (fun p : KatoConfiguration L × ℝ ↦ ∫⁻ y, W y ∂configFreeLaw p.1 p.2.toNNReal) ∘ Prod.swap
  have hs : Measurable (Prod.swap : ℝ × KatoConfiguration L → KatoConfiguration L × ℝ) :=
    measurable_swap
  have hQ : Measurable Q :=
    (measurable_configFreeLaw_average (L := L) (f := W) hW).comp hs
  have hsemi : ∀ s > 0, ∀ t > 0, ∀ x, Q (s + t, x) = ∫⁻ y, Q (t, y) ∂P s x := by
    intro s hs t ht x
    have hst : (s + t).toNNReal = s.toNNReal + t.toNNReal := Real.toNNReal_add hs.le ht.le
    exact (congrArg (fun time ↦ ∫⁻ y, W y ∂configFreeLaw x time) hst).trans
      (lintegral_configFreeLaw_comp x s.toNNReal t.toNNReal hW).symm
  have hocc (x : KatoConfiguration L) :
      (∫⁻ t in Ioc (0 : ℝ) T, Q (t, x)) ≤ configurationKato L w T :=
    le_iSup (fun z : KatoConfiguration L ↦ ∫⁻ t in Ioc (0 : ℝ) T, Q (t, z)) x
  have hprob (t : ℝ) (_ht : 0 < t) (x : KatoConfiguration L) : IsProbabilityMeasure (P t x) := by
    change IsProbabilityMeasure (configFreeLaw x t.toNNReal)
    infer_instance
  let rate := Real.log 2 / T
  calc
    (∫⁻ y, W y * configFreeResolventKernel rate (a, y)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) *
          ∫⁻ y, W y * configFreeDensity t a y :=
      discountedHeatKernel_weighted_row (μ := (volume : Measure (KatoConfiguration L)))
        hW (measurable_configFreeDensity L) rate a
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-rate * t)) * Q (t, a) := by
      apply lintegral_congr_ae
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht ↦
        congrArg (fun q : ℝ≥0∞ ↦ ENNReal.ofReal (Real.exp (-rate * t)) * q)
          (lintegral_configFreeDensity_weighted hW ht a)))
    _ ≤ _ := discounted_occupation_le hQ P hprob hsemi hT hocc a

/-- The source Kato assumption gives arbitrarily small rows of the exact
many-body free resolvent against the absolute interaction. -/
theorem exists_configFreeResolventKernel_row_le {L : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ rate > 0, ∀ a : KatoConfiguration L,
      (∫⁻ y, ENNReal.ofReal |pairPotential w y| * configFreeResolventKernel rate (a, y))
        ≤ ENNReal.ofReal ε := by
  have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hevent : ∀ᶠ T in 𝓝[>] (0 : ℝ),
      configurationKato L w T < ENNReal.ofReal (ε / 2) :=
    (configurationKato_tendsto_zero hw hKato).eventually (gt_mem_nhds hhalf)
  have hpos : ∀ᶠ T : ℝ in 𝓝[>] (0 : ℝ), T ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨T, hT, hsmall⟩ := (hpos.and hevent).exists
  refine ⟨Real.log 2 / T, div_pos (Real.log_pos (by norm_num)) hT, fun a ↦ ?_⟩
  refine (configFreeResolventKernel_row_le hw hT a).trans ?_
  calc
    2 * configurationKato L w T ≤ 2 * ENNReal.ofReal (ε / 2) := mul_le_mul_right hsmall.le _
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end C187.PassB
