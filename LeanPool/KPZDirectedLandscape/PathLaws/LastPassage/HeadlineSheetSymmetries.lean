/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawUniqueness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumDyadicStationarySymmetries
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonPrefixWeakLimit

/-! # Headline sheet symmetries -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

/-- DOV `L:airy-facts`: the actual sheet law has terminal-shift and reflection
symmetry, assuming `airySheet_brownian_environment_exists` from DL-PROVE-HL-ENV
and `airySheet_actual_exists_and_tendsto` from
DL-PROVE-DOV-SHEET-ACTUAL-EXISTENCE-QUANTITATIVE. -/
theorem airySheet_actual_symmetries_of_deps
    (h_airySheet_brownian_environment_exists :
      ∃ β : ProbabilityMeasure SheetBrownianEnvironment,
        (∀ j : ℤ, IsTwoSidedBrownianReal
          (fun B : SheetBrownianEnvironment => B j) β.toMeasure) ∧
        iIndepFun (fun (j : ℤ) (B : SheetBrownianEnvironment) => B j) β.toMeasure)
    (h_airySheet_actual_exists_and_tendsto :
      ∀ (β : ProbabilityMeasure SheetBrownianEnvironment),
      (∀ j : ℤ, IsTwoSidedBrownianReal (fun B : SheetBrownianEnvironment => B j) β.toMeasure) →
      iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure →
      ∀ (P : ProbabilityMeasure LineEnsemble), Tendsto paddedLaw atTop (𝓝 P) →
        ∃ σ : ProbabilityMeasure Sheet, IsAirySheetLaw P σ ∧
          (∀ τ : ProbabilityMeasure Sheet, IsAirySheetLaw P τ → τ = σ) ∧
          Tendsto (fun n : ℕ => ProbabilityMeasure.map β
            (fun B => preliminaryAirySheet (sheetBrownianRows n B))) atTop (𝓝 σ))
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ) :
    (∀ a : ℝ, σ.toMeasure.map (terminalShiftFiniteField 1 1 a) = σ.toMeasure) ∧
    σ.toMeasure.map airySheetReflection = σ.toMeasure := by
  -- Use one Brownian environment and identify its limit with the prescribed law.
  obtain ⟨β, hB, hind⟩ := h_airySheet_brownian_environment_exists
  obtain ⟨τ, _, huniq, hlim⟩ := h_airySheet_actual_exists_and_tendsto β hB hind L hL
  have hστ : σ = τ := huniq σ hσ
  subst τ
  -- Interpret the weak limit as convergence in distribution of the literal sheets.
  have hdist : TendstoInDistribution
      (fun n B => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ))))
      atTop id (fun _ => β.toMeasure) σ.toMeasure := by
    refine ⟨fun n => (continuous_preliminaryAirySheet.comp
      (continuous_sheetBrownianRows n)).measurable.aemeasurable, aemeasurable_id, ?_⟩
    have hid : σ.map id = σ := ProbabilityMeasure.toMeasure_injective Measure.map_id
    change Tendsto (fun n => β.map (fun B => preliminaryAirySheet (sheetBrownianRows n B)))
      atTop (𝓝 (σ.map id))
    rwa [hid]
  -- Transfer the preliminary terminal-shift and reflection laws to the limit.
  have hs := preliminaryAirySheet_limit_symmetries β.toMeasure σ.toMeasure
    (fun j B => B j) hB hind id id strictMono_id hdist
  simpa only [Measure.map_id] using hs.2

end PathLaws.DL
