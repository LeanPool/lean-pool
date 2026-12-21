/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetMetricAllDurations
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetUnitMetricLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicProjectiveFamily
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport

/-! # Airy sheet actual metric law -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV Proposition 9.2, assuming `airySheet_actual_exists_and_tendsto`
from DL-PROVE-DOV-SHEET-ACTUAL-EXISTENCE-QUANTITATIVE. -/
theorem airySheet_actual_metric_law_of_deps
    (h_airySheet_actual_exists_and_tendsto :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment),
      (∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure) →
      iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure →
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
        ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
          (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
          Tendsto (fun n : ℕ => ProbabilityMeasure.map β
            (fun B => preliminaryAirySheet (sheetBrownianRows n B))) atTop (𝓝 σ))
    (P : ProbabilityMeasure LineEnsemble)
    (hP : Tendsto paddedLaw atTop (𝓝 P)) (σ : ProbabilityMeasure Sheet)
    (hσ : IsAirySheetLaw P σ) :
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
          IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p) := by
  -- The countable Brownian law supplies independent integer-indexed coordinates.
  obtain ⟨Q, hQ, _, hQBrownian⟩ := exists_independent_two_sided_brownian_coordinates_aux
  let : IsProbabilityMeasure Q := hQ
  let W : Measure C(ℝ, ℝ) := Q.map (fun b => b 0)
  let : IsProbabilityMeasure W := (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply
    0).aemeasurable).2 inferInstance
  have hW : IsTwoSidedBrownianReal id W := by
    apply (hQBrownian 0).of_identDistrib
    exact ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, by rw [Measure.map_id]⟩
  let βm : Measure SheetBrownianEnvironment := Measure.infinitePi (fun _ : ℤ => W)
  let : IsProbabilityMeasure βm := inferInstance
  let β : ProbabilityMeasure SheetBrownianEnvironment := ⟨βm, inferInstance⟩
  have hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure :=
    iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)
  have hB : ∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure
    := by
    intro j
    have hm := measurePreserving_eval_infinitePi (fun _ : ℤ => W) j
    have hlaw : IdentDistrib id (fun B : SheetBrownianEnvironment => B j) W β.toMeasure :=
      ⟨aemeasurable_id, hm.measurable.aemeasurable, by
        change W.map id = (Measure.infinitePi (fun _ : ℤ => W)).map (Function.eval j)
        rw [Measure.map_id, hm.map_eq]⟩
    exact hW.of_identDistrib hlaw
  -- Uniqueness identifies the prescribed law with the literal full-sequence limit.
  obtain ⟨τ, _, huniq, hlim⟩ := h_airySheet_actual_exists_and_tendsto β hB hind P hP
  have hστ : σ = τ := huniq σ hσ
  subst τ
  have hunit := fun θ hθ hθ1 => airySheet_unit_metric_law β
    (fun j B => B j) hB hind σ hlim θ hθ hθ1
  have hunit' : ∀ θ : ℝ, 0 < θ → θ < 1 →
      let μ := (σ.toMeasure.map (scaleField θ)).prod (σ.toMeasure.map (scaleField (1 - θ)))
      μ.map airySheetMeasurableComposition = σ.toMeasure ∧
      ∀ᵐ q ∂μ,
        (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
          ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
            ∀ v : ℝ, q.1 (p.1, v) + q.2 (v, p.2) ≤ q.1 (p.1, w) + q.2 (w, p.2)) ∧
        ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
          IsLeast (sheetSeamMaximizers q.1 q.2 p) (left p) ∧
          IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p) := by
    intro θ hθ hθ1
    obtain ⟨hlaw, hevent⟩ := hunit θ hθ hθ1
    refine ⟨congrArg ProbabilityMeasure.toMeasure hlaw, ?_⟩
    filter_upwards [hevent] with q hq
    obtain ⟨hw, ha, _, _, he⟩ := hq
    refine ⟨?_, he⟩
    intro m
    obtain ⟨R, hR, hRval⟩ := hw m
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine ⟨N, ?_⟩
    intro p hp
    obtain ⟨w, hw', hwval, hmax⟩ := airySheetCompactComposition_attains R hR q.1 q.2 p
    have hp' : p ∈ Icc (-(m : ℝ)) m ×ˢ Icc (-(m : ℝ)) m :=
      ⟨abs_le.mp hp.1, abs_le.mp hp.2⟩
    refine ⟨w, ⟨by linarith [hw'.1], by linarith [hw'.2]⟩, ?_⟩
    intro v
    rw [← hwval, ← hRval p hp']
    exact (ha p.1 p.2).choose_spec.2 v
  -- Positive scaling transfers the unit law, and attainment identifies composers.
  have hall (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
    airySheet_metric_all_durations σ hunit' ha hb
  have hresult (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      let μ := (σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))
      μ.map airySheetRealSeamComposition = σ.toMeasure.map (scaleField (a + b)) ∧
      ∀ᵐ q ∂μ,
        (∀ m : ℕ, ∃ N : ℕ, ∀ p ∈ airySheetEndpointSquare m,
          ∃ w ∈ Icc (-(N : ℝ)) (N : ℝ),
            airySheetRealSeamComposition q p = q.1 (p.1, w) + q.2 (w, p.2)) ∧
        (∀ x y v : ℝ, q.1 (x, v) + q.2 (v, y) ≤ airySheetRealSeamComposition q (x, y)) ∧
        ∃ left right : ℝ × ℝ → ℝ, Monotone left ∧ Monotone right ∧ ∀ p,
          IsLeast (sheetSeamMaximizers q.1 q.2 p) (left p) ∧
          IsGreatest (sheetSeamMaximizers q.1 q.2 p) (right p) := by
    obtain ⟨hlaw, hevent⟩ := hall a b ha hb
    have heq : ∀ᵐ q ∂((σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))),
        airySheetRealSeamComposition q = airySheetMeasurableComposition q := by
      filter_upwards [hevent] with q hq
      exact airySheetRealSeamComposition_eq_airySheetMeasurableComposition q
        (mem_airySheetCompositionDomain_of_maximizers q hq.1)
    refine ⟨(Measure.map_congr heq).trans hlaw, ?_⟩
    filter_upwards [hevent, heq] with q hq heq'
    obtain ⟨hw, left, right, hl, hr, he⟩ := hq
    refine ⟨?_, ?_, left, right, hl, hr, he⟩
    · intro m
      obtain ⟨N, hN⟩ := hw m
      refine ⟨N, ?_⟩
      intro p hp
      obtain ⟨w, hw', hmax⟩ := hN p hp
      exact ⟨w, hw', heq' ▸ airySheetMeasurableComposition_eq_of_maximizers q hw p w hmax⟩
    · intro x y v
      have hm := (he (x, y)).1.1
      have hv := airySheetMeasurableComposition_eq_of_maximizers q hw (x, y) (left (x, y)) hm
      rw [heq', hv]
      exact hm v
  refine ⟨?_, hresult⟩
  intro a b ha hb
  obtain ⟨hlaw, hevent⟩ := hresult a b ha hb
  change ((σ.toMeasure.map (scaleField a)).prod (σ.toMeasure.map (scaleField b))).map
    airySheetRealSeamComposition = σ.toMeasure.map (scaleField (a + b)) ∧ _
  refine ⟨hlaw, ?_⟩
  filter_upwards [hevent] with q hq
  intro x y
  obtain ⟨m, hm⟩ := exists_nat_gt (max |x| |y|)
  have hp : (x, y) ∈ airySheetEndpointSquare m :=
    ⟨(le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le⟩
  obtain ⟨N, hN⟩ := hq.1 m
  obtain ⟨w, _, hw⟩ := hN (x, y) hp
  exact ⟨hq.2.1 x y, w, hw.symm⟩

end PathLaws.DL
end
