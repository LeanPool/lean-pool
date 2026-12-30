/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Uniqueness -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.Provider

/-- Two real Brownian coordinate laws on continuous one-sided paths agree, by
the finite-evaluation uniqueness step used in `prop:polyexist`. -/
theorem brownian_coordinate_law_eq :
    ∀ W W' : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      IsBrownianReal (fun u w => w u) (W' : Measure C(ℝ≥0, ℝ)) →
      W = W' := by
  intro W W' hW hW'
  apply ProbabilityMeasure.toMeasure_injective
  -- Apply continuous-path extensionality on the whole time domain.
  apply eq_of_finset_eval_map_eq_on_dense _ _ (Set.univ : Set ℝ≥0) dense_univ
  intro F
  -- Relabel the finite observations to use the Brownian finite-dimensional law.
  let I : Finset ℝ≥0 := F.image (fun u => u.val)
  let r : (I → ℝ) → (F → ℝ) := fun w u =>
    w ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
  have hr : Measurable r := .of_eval fun _ => measurable_pi_apply _
  have he : Measurable (fun w : C(ℝ≥0, ℝ) => fun u : I => w u) :=
    .of_eval fun u => ContinuousMap.measurable_eval (u : ℝ≥0)
  have hfinite :
      (W : Measure C(ℝ≥0, ℝ)).map (fun w => fun u : I => w u) =
        (W' : Measure C(ℝ≥0, ℝ)).map (fun w => fun u : I => w u) :=
    (hW.hasLaw I).map_eq.trans (hW'.hasLaw I).map_eq.symm
  have hrelabeled := congrArg (fun μ : Measure (I → ℝ) => μ.map r) hfinite
  simpa only [Measure.map_map hr he, Function.comp_def, r] using hrelabeled

end PathLaws.Provider
