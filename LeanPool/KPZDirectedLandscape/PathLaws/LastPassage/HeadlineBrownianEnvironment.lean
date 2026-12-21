/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.IndependentCoordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MeasureTransport
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetBrownianJointReadout

/-! # Headline brownian environment -/

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws

namespace PathLaws.DL

/-- A countable family of independent standard two-sided Brownian paths,
constructed from the accepted Wiener path law. Source: T:airy-sheet. -/
theorem airySheet_brownian_environment_exists :
    ∃ β : ProbabilityMeasure SheetBrownianEnvironment,
      (∀ j : ℤ, IsTwoSidedBrownianReal
        (fun B : SheetBrownianEnvironment => B j) β.toMeasure) ∧
      iIndepFun (fun (j : ℤ) (B : SheetBrownianEnvironment) => B j) β.toMeasure := by
  -- Take the standard one-curve Brownian law from the accepted existence theorem.
  obtain ⟨μ, ⟨hμ, hBrownian⟩, _⟩ :=
    existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure μ := hμ
  have hStandard : IsTwoSidedBrownianReal id μ :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider μ id).mpr (by simpa
      [is_two_sided_brownian_with_drift, linearDriftPath] using hBrownian.2)
  -- Its countable product over integer row indices is the environment law.
  let βm : Measure SheetBrownianEnvironment := Measure.infinitePi (fun _ : ℤ => μ)
  let : IsProbabilityMeasure βm := inferInstance
  let β : ProbabilityMeasure SheetBrownianEnvironment := ⟨βm, inferInstance⟩
  -- Product coordinates are independent under this law.
  have hind : iIndepFun (fun j (B : SheetBrownianEnvironment) => B j) β.toMeasure :=
    iIndepFun_infinitePi (X := fun _ : ℤ => id) (fun _ => measurable_id)
  -- Each coordinate has the one-curve marginal law, so Brownianity transfers.
  have hB : ∀ j : ℤ, IsTwoSidedBrownianReal
      (fun B : SheetBrownianEnvironment => B j) β.toMeasure := by
    intro j
    have hm := measurePreserving_eval_infinitePi (fun _ : ℤ => μ) j
    have hlaw : IdentDistrib id (fun B : SheetBrownianEnvironment => B j) μ β.toMeasure := by
      refine ⟨aemeasurable_id, hm.measurable.aemeasurable, ?_⟩
      change μ.map id = (Measure.infinitePi (fun _ : ℤ => μ)).map (Function.eval j)
      rw [Measure.map_id, hm.map_eq]
    exact hStandard.of_identDistrib hlaw
  exact ⟨β, hB, hind⟩

end PathLaws.DL

end
