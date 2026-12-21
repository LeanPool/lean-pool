/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitField
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsAirySheet
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.UnitParams
import LeanPool.KPZDirectedLandscape.Identification.BLPPLandscape.Environment
import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetExistsUniqueAndCoupling
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetActualExistenceQuantitativeWired
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetIdentification
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHActualAiryPathLimit
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumFixedSlabLimit

/-! # The unit-slab Brownian field converges to the Airy sheet

DOV Theorem 8.3 (Airy sheet limit, in the package as `airySheet_actual_exists_and_tendsto`)
gives convergence in law of the preliminary Airy sheet at `N = k + 1` rows. The unit
readout at scale `k` is an affine reparametrization of it with parameters tending to the
identity (`unitScaleParams_tendsto`), so it has the same limit. -/

public section

open MeasureTheory ProbabilityTheory Filter PathLaws PathLaws.DL PathLaws.DL.Draft
open scoped Topology

namespace KPZIdentification.BLPPLandscape

/-- Any Airy sheet law is the limit of the preliminary sheet laws of any independent
Brownian environment (DOV Theorem 8.3 with uniqueness of the Airy sheet). -/
theorem preliminaryAirySheet_law_tendsto_of_isAirySheet
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j)
      β.toMeasure)
    (hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    Tendsto (fun n : ℕ => ProbabilityMeasure.map β
      (fun B => preliminaryAirySheet (sheetBrownianRows n B))) atTop (𝓝 σ) := by
  obtain ⟨L, hL, -⟩ := rescaledMelon_actual_padded_path_limit
    (fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
      (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0)) (fun _ => rfl)
  obtain ⟨σ₀, hσ₀, -, hlim⟩ := airySheet_actual_exists_and_tendsto β hB hind L hL
  have hσ₀' : IsAirySheet σ₀ := (isAirySheet_iff_actual L hL σ₀).2 hσ₀
  obtain ⟨σ', -, huniq, -⟩ := airySheet_exists_unique_and_coupling
  have he : σ = σ₀ := (huniq σ hσ).trans (huniq σ₀ hσ₀').symm
  rw [he]
  exact hlim

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (W : ℤ → Ω → C(ℝ, ℝ))

omit [IsProbabilityMeasure μ] in
/-- The preliminary Airy sheet of the sample rows is almost everywhere measurable. -/
theorem aemeasurable_samplePreliminarySheet (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ)
    (n : ℕ) :
    AEMeasurable (fun ω => preliminaryAirySheet (sheetBrownianRows n (environmentOf W ω))) μ :=
  (continuous_preliminaryAirySheet.comp (continuous_sheetBrownianRows n)).measurable
    |>.comp_aemeasurable (aemeasurable_environmentOf μ W hW)

/-- The preliminary Airy sheets of the sample rows converge in law to any Airy sheet. -/
theorem samplePreliminarySheet_tendstoInDistribution
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    TendstoInDistribution
      (fun n ω => preliminaryAirySheet (sheetBrownianRows n (environmentOf W ω))) atTop
      (fun f => f) (fun _ => μ) σ.toMeasure := by
  refine ⟨aemeasurable_samplePreliminarySheet μ W hW, aemeasurable_id, ?_⟩
  have hlim := preliminaryAirySheet_law_tendsto_of_isAirySheet (environmentLaw μ W hW)
    (environmentLaw_brownian μ W hW) (environmentLaw_iIndepFun μ W hW hind) σ hσ
  have hσeq : (⟨σ.toMeasure.map (fun f => f), inferInstance⟩ :
      ProbabilityMeasure C(ℝ × ℝ, ℝ)) = σ := by
    apply Subtype.ext
    exact Measure.map_id
  rw [hσeq]
  apply hlim.congr
  intro n
  apply Subtype.ext
  change (μ.map (environmentOf W)).map (fun B => preliminaryAirySheet (sheetBrownianRows n B)) =
    μ.map (fun ω => preliminaryAirySheet (sheetBrownianRows n (environmentOf W ω)))
  have hm : Measurable (fun B : SheetBrownianEnvironment =>
      preliminaryAirySheet (sheetBrownianRows n B)) :=
    (continuous_preliminaryAirySheet.comp (continuous_sheetBrownianRows n)).measurable
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (aemeasurable_environmentOf μ W hW)]
  rfl

/-- **Unit slab, DOV Theorem 8.3 in `(x, s)_n` coordinates.** The unit-slab Brownian field
`blppUnitField W k` converges in law to any Airy sheet law. -/
theorem blppUnitField_tendstoInDistribution
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (hσ : IsAirySheet σ) :
    TendstoInDistribution (blppUnitField W) atTop (fun f => f) (fun _ => μ) σ.toMeasure := by
  have hpair := brownian_fixed_slab_pair_deterministic μ σ.toMeasure _ (fun f => f)
    unitScaleParams (1, 1, 0, 0)
    (samplePreliminarySheet_tendstoInDistribution μ W hW hind σ hσ) unitScaleParams_tendsto
  have h := hpair.continuous_comp continuous_unitSheetTransform
  apply h.congr
  · intro n
    filter_upwards with ω
    rfl
  · filter_upwards with f
    exact unitSheetTransform_one f

end KPZIdentification.BLPPLandscape

end
