/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Semigroup.Labels

/-!
# Folding successive blocks of labels

Integrating the second-block event probability over the first block gives the
event probability for the full ordered vector.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem semigroup_label_lintegral {N : ℕ} (hN : 0 < N) (k l : ℕ) (y : Config N)
    (A : Set (Config N)) :
    (∫⁻ a : Fin k → Fin N,
      semigroupLabelMeasure hN l
        ((fun b => (List.ofFn b).foldl attempt ((List.ofFn a).foldl attempt y)) ⁻¹' A)
      ∂(semigroupLabelMeasure hN k)) =
    semigroupLabelMeasure hN (k + l) ((fun a => (List.ofFn a).foldl attempt y) ⁻¹' A) := by
  let E : Set ((Fin k → Fin N) × (Fin l → Fin N)) :=
    (fun p => (List.ofFn p.2).foldl attempt ((List.ofFn p.1).foldl attempt y)) ⁻¹' A
  let B : Set (Fin (k + l) → Fin N) := (fun a => (List.ofFn a).foldl attempt y) ⁻¹' A
  have hB : semigroupSplitLabels ⁻¹' E = B := by
    ext a
    change (List.ofFn (semigroupSplitLabels a).2).foldl attempt
      ((List.ofFn (semigroupSplitLabels a).1).foldl attempt y) ∈ A ↔
      (List.ofFn a).foldl attempt y ∈ A
    rw [semigroup_foldl_split y a]
  have : IsProbabilityMeasure (semigroupLabelMeasure hN l) := by
    let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    unfold semigroupLabelMeasure
    infer_instance
  change _ = semigroupLabelMeasure hN (k + l) B
  rw [← hB, ← Measure.map_apply Measurable.of_discrete (MeasurableSet.of_discrete : MeasurableSet
    E),
    semigroup_label_map_split, ← lintegral_indicator_one (MeasurableSet.of_discrete : MeasurableSet
      E),
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  apply lintegral_congr
  intro a
  let Ea : Set (Fin l → Fin N) :=
    (fun b => (List.ofFn b).foldl attempt ((List.ofFn a).foldl attempt y)) ⁻¹' A
  change semigroupLabelMeasure hN l Ea = ∫⁻ b, E.indicator 1 (a, b) ∂(semigroupLabelMeasure hN l)
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete : MeasurableSet Ea)]
  apply lintegral_congr
  intro b
  rfl

end KPZDirectedLandscape.TASEP
