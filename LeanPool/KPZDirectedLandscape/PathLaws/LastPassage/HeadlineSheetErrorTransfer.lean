/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetErrorsAsymptoticallySmall
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField

/-! # Headline sheet error transfer -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory
open PathLaws.DL.Draft

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "Trajectory[" w "]" =>
  (fun j : ℕ => Nat.casesOn j w.1 (fun n => preliminaryAirySheet (w.2 n)))

/-- DOV `T:airy-sheet`, `E:super-exp`: transfer the compact exponential errors
through the law of the entire coupled trajectory. -/
theorem airySheet_coupled_errors_of_trajectory
    (π : ProbabilityMeasure AirySheetCouplingSpace)
    (ρ : ProbabilityMeasure (ℕ → Sheet))
    (hπ : π.map (fun w => Trajectory[w]) = ρ)
    (hρ : ∀ (K : Set (ℝ × ℝ)) (hK : IsCompact K),
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      let e : C(K, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
      ∃ a : ℝ, 1 < a ∧
        (∀ᶠ n : ℕ in atTop,
          Integrable (fun u => a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2)))
            ρ.toMeasure) ∧
        Tendsto (fun n => ∫ u, a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2))
          ∂ρ.toMeasure) atTop (𝓝 1)) :
    AirySheetErrorsAsymptoticallySmall π.toMeasure
      (fun n w => preliminaryAirySheet (w.2 n) - w.1) := by
  classical
  -- The complete trajectory and each error field are measurable.
  have ht : Measurable (fun w : AirySheetCouplingSpace => (Trajectory[w] : ℕ → Sheet)) := by
    apply Measurable.of_eval
    intro j
    cases j with
    | zero => exact measurable_fst
    | succ n =>
      exact continuous_preliminaryAirySheet.measurable.comp
        ((measurable_pi_apply n).comp measurable_snd)
  have hm : ∀ n, Measurable (fun w : AirySheetCouplingSpace =>
      preliminaryAirySheet (w.2 n) - w.1) := by
    intro n
    exact (continuous_preliminaryAirySheet.measurable.comp
      ((measurable_pi_apply n).comp measurable_snd)).sub measurable_fst
  refine ⟨hm, ?_⟩
  intro K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : C(K, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨a, ha, hi, hc⟩ := hρ K hK
  have hmap : Measure.map (fun w : AirySheetCouplingSpace => (Trajectory[w] : ℕ → Sheet))
    π.toMeasure =
      ρ.toMeasure := by
    rw [← ProbabilityMeasure.toMeasure_map, hπ]
  have heq (f : Sheet) : f.comp e = f.restrict K := by
    ext x
    rfl
  -- Transfer the eventual integrability through the trajectory law.
  have htransfer (n : ℕ) (hn : Integrable
      (fun u : ℕ → Sheet => a ^ (‖(u (n + 1) - u 0).comp e‖ ^ ((3 : ℝ) / 2)))
      ρ.toMeasure) :
      Integrable (fun w => airySheetErrorWeight K hK a ha
        (preliminaryAirySheet (w.2 n) - w.1)) π.toMeasure := by
    have hh := (integrable_map_measure (μ := π.toMeasure)
      (hmap ▸ hn.aestronglyMeasurable) ht.aemeasurable).1 (hmap ▸ hn)
    simpa only [Function.comp_def, Nat.casesOn, Nat.rec_zero, airySheetErrorWeight, ← heq] using hh
  refine ⟨a, ha, ?_, ?_⟩
  · filter_upwards [hi] with n hn
    exact htransfer n hn
  · -- The expectations agree eventually, which preserves their limit.
    apply hc.congr'
    filter_upwards [hi] with n hn
    have hh := integral_map (μ := π.toMeasure) ht.aemeasurable
      (hmap ▸ hn.aestronglyMeasurable)
    simpa only [hmap, Function.comp_def, Nat.casesOn, Nat.rec_zero, airySheetErrorWeight, ← heq]
      using hh

end PathLaws.DL
