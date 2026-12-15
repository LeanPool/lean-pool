/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! The finite product probability space of uniform threshold labels. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IrregularRegular

/-- The uniform probability measure on `[0,1]`, viewed as a measure on `ℝ`. -/
noncomputable def uniformUnit : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance : IsProbabilityMeasure uniformUnit := ⟨by
  simp [uniformUnit, Real.volume_Icc]⟩

/-- The joint law of the independent vertex labels. -/
noncomputable def labelMeasure (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi (fun _ : V => uniformUnit)

instance (V : Type*) [Fintype V] : IsProbabilityMeasure (labelMeasure V) := by
  unfold labelMeasure
  infer_instance

/-- The coordinate projections of the product space are independent. -/
theorem label_indep (V : Type*) [Fintype V] :
    iIndepFun (fun v (x : V → ℝ) => x v) (labelMeasure V) := by
  exact iIndepFun_pi (μ := fun _ : V => uniformUnit)
    (X := fun _ : V => (id : ℝ → ℝ)) (fun _ => measurable_id.aemeasurable)

/-- Every coordinate has the required uniform marginal. -/
theorem label_marginal (V : Type*) [Fintype V] (v : V) :
    (labelMeasure V).map (fun x => x v) = uniformUnit :=
  (measurePreserving_eval (fun _ : V => uniformUnit) v).map_eq

end IrregularRegular
