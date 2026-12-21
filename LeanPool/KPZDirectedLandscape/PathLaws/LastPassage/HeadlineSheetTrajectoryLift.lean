/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.AirySheetCouplingSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.ObservationTrajectoryLift

/-! # Headline sheet trajectory lift -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.DL.Draft

namespace PathLaws.DL

local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "Trajectory[" w "]" =>
  (fun j : ℕ => Nat.casesOn j w.1 (fun n => preliminaryAirySheet (w.2 n)))

/-- This Lean auxiliary construction fills the omitted lift for the coupling cited in
DOV `T:airy-sheet` and `L:Sn-tight`. Its input is
`exists_observation_trajectory_lift`, which supplies the full observation trajectory
and the row tuples with their prescribed finite-size laws. -/
theorem airySheet_lift_size_trajectory
    (β : ProbabilityMeasure SheetBrownianEnvironment)
    (ρ : ProbabilityMeasure (ℕ → Sheet))
    (hρ : ∀ n, ρ.map (fun u => u (n + 1)) =
      β.map (fun B => preliminaryAirySheet (sheetBrownianRows n B))) :
    ∃ π : ProbabilityMeasure AirySheetCouplingSpace,
      π.map (fun w => Trajectory[w]) = ρ ∧
      ∀ n, π.map (fun w => w.2 n) = β.map (sheetBrownianRows n) := by
  classical
  -- Lift the given observation law through every finite-size sheet map.
  let P (n : ℕ) : Measure (RowProfiles n) := (β.map (sheetBrownianRows n)).toMeasure
  have (n : ℕ) : IsProbabilityMeasure (P n) := by dsimp [P]; infer_instance
  have hm (n : ℕ) : ρ.toMeasure.map (fun u => u (n + 1)) =
      (P n).map preliminaryAirySheet := by
    have h := congrArg ProbabilityMeasure.toMeasure (hρ n)
    simp only [ProbabilityMeasure.toMeasure_map] at h
    rw [show P n = (β.map (sheetBrownianRows n)).toMeasure from rfl,
      ProbabilityMeasure.toMeasure_map, Measure.map_map
      continuous_preliminaryAirySheet.measurable (continuous_sheetBrownianRows n).measurable]
    exact h
  obtain ⟨μ, hμ, hfst, hrows, hread⟩ := PathLaws.exists_observation_trajectory_lift
    P (fun _ => preliminaryAirySheet) (fun _ => continuous_preliminaryAirySheet.measurable)
    ρ.toMeasure hm
  let : IsProbabilityMeasure μ := hμ
  -- Keep time zero and the row tuples in the coupling space.
  let F : ((ℕ → Sheet) × ((n : ℕ) → RowProfiles n)) → AirySheetCouplingSpace :=
    fun x => (x.1 0, x.2)
  have hF : Measurable F := by fun_prop
  let π : ProbabilityMeasure AirySheetCouplingSpace := ⟨μ.map F, inferInstance⟩
  refine ⟨π, ?_, ?_⟩
  · -- The readout relation identifies the reconstructed whole trajectory almost surely.
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map F).map (fun w => Trajectory[w]) = ρ.toMeasure
    have hT : Measurable (fun w : AirySheetCouplingSpace => (Trajectory[w] : ℕ → Sheet)) := by
      apply Measurable.of_eval
      intro j
      cases j with
      | zero => exact measurable_fst
      | succ n =>
        change Measurable (fun w : AirySheetCouplingSpace => preliminaryAirySheet (w.2 n))
        exact (show Measurable (preliminaryAirySheet : RowProfiles n → Sheet) from
          continuous_preliminaryAirySheet.measurable).comp
            ((measurable_pi_apply n).comp measurable_snd)
    rw [Measure.map_map hT hF, ← hfst, Measure.fst]
    apply Measure.map_congr
    filter_upwards [hread] with x hx
    funext j
    cases j with
    | zero => rfl
    | succ n => exact hx n
  · -- Every row projection retains its prescribed size law.
    intro n
    apply ProbabilityMeasure.toMeasure_injective
    change (μ.map F).map (fun w => w.2 n) = P n
    rw [Measure.map_map (show Measurable (fun w : AirySheetCouplingSpace => w.2 n) from
      (measurable_pi_apply n).comp measurable_snd) hF]
    exact hrows n

end PathLaws.DL
