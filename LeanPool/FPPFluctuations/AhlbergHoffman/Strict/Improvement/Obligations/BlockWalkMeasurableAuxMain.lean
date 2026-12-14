/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxOffer

/-!
# Helpers for `blockWalk_measurable`: the selected block walk

Source: Part V, Sections 3.2, 4.3 and 9.4.

The selected block walk is the primary chain if `∑_{i ∈ [t_m, t_{m+1})} Z_i ≤ U(t_m, t_{m+1})` and
the alternative walk of
the selected pair otherwise. The sum and the cost `U` of the selected pair are measurable (selecting
by the countably
many values of the selected ends and of the selected pair), so the selected block walk is the
measurable choice between
two measurable walks. No hypothesis on the scale, the phase or the geometry is needed.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The selected block walk is measurable (with the discrete `σ`-algebra on `Option AnyWalk`). -/
theorem measurable_blockWalk (hPF : IsIIDWeights P F) (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) :
    letI := worldMeasurableSpace π.U BlockLabel
    Measurable (blockWalk π L φ m) := by
  let _ := worldMeasurableSpace π.U BlockLabel
  have hsum : Measurable (fun x : World π.U BlockLabel =>
      ∑ i ∈ Finset.Ico (selectedEnd π L φ m x) (selectedEnd π L φ (m + 1) x), crossingCost π L φ i
        x) :=
    copyMeasurable_select (k := fun x => (selectedEnd π L φ m x, selectedEnd π L φ (m + 1) x))
      ((measurable_selectedEnd hPF π L φ m).prodMk (measurable_selectedEnd hPF π L φ (m + 1)))
      (F := fun b x => ∑ i ∈ Finset.Ico b.1 b.2, crossingCost π L φ i x)
      (fun b => Finset.measurable_sum _ fun i _ => OfferIndependenceAux.measurable_crossingCost hPF
        π L φ i)
  have hoff : Measurable (fun x : World π.U BlockLabel =>
      offerCost π L φ m (selectedPair π L φ m x) x) :=
    copyMeasurable_select (k := selectedPair π L φ m) (measurable_selectedPair hPF π L φ m)
      (F := fun c x => offerCost π L φ m c x)
      (fun c => OfferIndependenceAux.measurable_offerCost hPF π L φ m c)
  have hwalk : Measurable (fun x : World π.U BlockLabel =>
      offerBlockWalk π L φ m (selectedPair π L φ m x) x) :=
    copyMeasurable_select (k := selectedPair π L φ m) (measurable_selectedPair hPF π L φ m)
      (F := fun c x => offerBlockWalk π L φ m c x)
      (fun c => measurable_offerBlockWalk hPF π L φ m c)
  unfold blockWalk
  exact Measurable.ite (measurableSet_le hsum hoff) (measurable_primaryBlockWalk hPF π L φ m) hwalk

end AhlbergHoffman.Strict.Improvement.BlockWalkMeasurableAux
