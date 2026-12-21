/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetLawOfScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheetMetricComposition
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualMetricLaw

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetCubeScale
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetIdentification

/-! # Airy sheet metric composition -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open PathLaws.BrownianBridgeGibbs PathLaws.DL.Draft
open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `E:stable-st`, assuming the metric law from
DL-PROVE-DOV-SHEET-ACTUAL-METRIC-LAW, the positive cube witness from
DL-PROVE-HL-CUBE, and the law identification from DL-PROVE-HL-SHEET-ID. -/
theorem airySheet_metricComposition_provider_of_deps
    (h_airySheet_actual_metric_law : ∀ (P : ProbabilityMeasure LineEnsemble)
      (_hP : Tendsto paddedLaw atTop (𝓝 P)) (σ : ProbabilityMeasure Sheet),
      IsAirySheetLaw P σ →
      IsDyadicSheetCompositionLaw σ ∧
      ∀ (a b : ℝ), 0 < a → 0 < b →
        let μ := (σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))
        μ.map airySheetRealSeamComposition = σ.toMeasure.map (scaleField (a + b)) ∧
        ∀ᵐ q ∂μ,
          (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
            ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
              airySheetRealSeamComposition q p = q.1 (p.1, w) + q.2 (w, p.2)) ∧
          (∀ x y v : ℝ, q.1 (x, v) + q.2 (v, y) ≤ airySheetRealSeamComposition q (x, y)) ∧
          ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
            IsLeast (sheetSeamMaximizers q.1 q.2 p) (left p) ∧
            IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p))
    (h_airySheet_positive_cube_sum : ∀ (s t : ℝ), 0 < s → 0 < t → ∃ r : ℝ, 0 < r ∧ r ^ 3 = s ^ 3 + t
      ^ 3)
    (h_isAirySheet_iff_actual : ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝
      P) →
      ∀ σ : ProbabilityMeasure Sheet, IsAirySheet σ ↔ IsAirySheetLaw P σ)
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheet σ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (S T : Ω → Sheet) (hS : Measurable S) (hT : Measurable T)
    (hSlaw : μ.toMeasure.map S = airySheetLawOfScale σ s hs)
    (hTlaw : μ.toMeasure.map T = airySheetLawOfScale σ t ht)
    (hind : IndepFun S T μ.toMeasure) :
    ∃ (r : ℝ) (hr : 0 < r), r ^ 3 = s ^ 3 + t ^ 3 ∧
      ∃ Q : Ω → Sheet, Measurable Q ∧
        μ.toMeasure.map Q = airySheetLawOfScale σ r hr ∧
        ∀ᵐ ω ∂μ.toMeasure, IsAirySheetMetricComposition (S ω) (T ω) (Q ω) := by
  -- Identify the actual law and apply the metric law at the cubed scales.
  obtain ⟨P, ⟨R, hR, hlim⟩, hσP⟩ := hσ
  have hP : Tendsto paddedLaw atTop (𝓝 P) := by
    have heq : R = paddedLaw := by
      funext n
      apply ProbabilityMeasure.toMeasure_injective
      exact hR n
    simpa only [heq] using hlim
  have hactual := (h_isAirySheet_iff_actual P hP σ).mp ⟨P, ⟨R, hR, hlim⟩, hσP⟩
  obtain ⟨r, hr, hr3⟩ := h_airySheet_positive_cube_sum s t hs ht
  obtain ⟨hlaw, hevent⟩ := (h_airySheet_actual_metric_law P hP σ hactual).2 (s ^ 3) (t ^ 3)
    (pow_pos hs 3) (pow_pos ht 3)
  -- Independence supplies the product law of the pair of sheets.
  let F : Ω → Sheet × Sheet := fun ω => (S ω, T ω)
  have hF : Measurable F := hS.prodMk hT
  have hpair : μ.toMeasure.map F =
      (σ.toMeasure.map (scaleField (s ^ 3))).prod (σ.toMeasure.map (scaleField (t ^ 3))) := by
    rw [hind.map_prod_eq_prod_map_map hS.aemeasurable hT.aemeasurable, hSlaw, hTlaw]
    rfl
  refine ⟨r, hr, hr3, airySheetRealSeamComposition ∘ F,
    measurable_airySheetRealSeamComposition.comp hF, ?_, ?_⟩
  · -- The seam map transports the product law to the required scale.
    rw [← Measure.map_map measurable_airySheetRealSeamComposition hF, hpair, hlaw]
    change σ.toMeasure.map (scaleField (s ^ 3 + t ^ 3)) = σ.toMeasure.map (scaleField (r ^ 3))
    rw [hr3]
  · -- Each endpoint belongs to a square where a maximizing seam is attained.
    have hevent' : ∀ᵐ ω ∂μ.toMeasure,
        (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
          ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
            airySheetRealSeamComposition (F ω) p = (F ω).1 (p.1, w) + (F ω).2 (w, p.2)) ∧
        (∀ x y v : ℝ, (F ω).1 (x, v) + (F ω).2 (v, y) ≤
          airySheetRealSeamComposition (F ω) (x, y)) := by
      rw [← hpair] at hevent
      filter_upwards [ae_of_ae_map hF.aemeasurable hevent] with ω hω
      exact ⟨hω.1, hω.2.1⟩
    filter_upwards [hevent'] with ω hω
    intro x z
    obtain ⟨m, hm⟩ := exists_nat_gt (max |x| |z|)
    have hp : (x, z) ∈ airySheetEndpointSquare m :=
      ⟨(le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le⟩
    obtain ⟨N, hN⟩ := hω.1 m
    obtain ⟨w, _, hw⟩ := hN (x, z) hp
    exact ⟨⟨w, hw.symm⟩, fun _ ⟨v, hv⟩ => hv ▸ hω.2 x z v⟩

/-- DOV `E:stable-st`: apply `airySheet_metricComposition_provider_of_deps` to the actual metric law. -/
theorem airySheet_metricComposition_provider {Ω : Type*} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheet σ)
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (S T : Ω → Sheet) (hS : Measurable S) (hT : Measurable T)
    (hSlaw : μ.toMeasure.map S = airySheetLawOfScale σ s hs)
    (hTlaw : μ.toMeasure.map T = airySheetLawOfScale σ t ht)
    (hind : IndepFun S T μ.toMeasure) :
    ∃ (r : ℝ) (hr : 0 < r), r ^ 3 = s ^ 3 + t ^ 3 ∧
      ∃ Q : Ω → Sheet, Measurable Q ∧
        μ.toMeasure.map Q = airySheetLawOfScale σ r hr ∧
        ∀ᵐ ω ∂μ.toMeasure, IsAirySheetMetricComposition (S ω) (T ω) (Q ω) := by
  exact airySheet_metricComposition_provider_of_deps
    (airySheet_actual_metric_law_of_deps airySheet_actual_exists_and_tendsto)
    airySheet_positive_cube_sum isAirySheet_iff_actual μ σ hσ s t hs ht S T hS hT hSlaw hTlaw hind

end PathLaws.DL
end
