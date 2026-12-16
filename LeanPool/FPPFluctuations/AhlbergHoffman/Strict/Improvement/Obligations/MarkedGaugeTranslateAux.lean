/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreserving

/-!
# Translation covariance of the centered conditional mean (helpers for `markedGauge_translate`)

The lattice translation `worldShift U z` of worlds is a measurable equivalence that preserves the
world law
(`worldTranslate_measurePreserving`). It commutes with merging along a region, up to translating the
region
(`mergeWorld_worldShift`). Hence the centered conditional mean of a variable at the translated world
is the centered
conditional mean, along the translated region, of the translated variable
(`centeredCond_worldShift`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

variable {U : PrivateField} {Λ : Type}

/-- The translation of worlds by `z` is a measurable embedding (it is a measurable equivalence with
inverse the
translation by `-z`). -/
theorem measurableEmbedding_worldShift (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField) {Λ :
    Type}
    (z : ℤ × ℤ) :
    letI := worldMeasurableSpace U Λ
    MeasurableEmbedding (worldShift U z : World U Λ → World U Λ) := by
  let := worldMeasurableSpace U Λ
  have h1 := (worldTranslate_measurePreserving P F hPF U (Λ := Λ) z).measurable
  have h2 := (worldTranslate_measurePreserving P F hPF U (Λ := Λ) (-z)).measurable
  let e : World U Λ ≃ᵐ World U Λ :=
    { toFun := worldShift U z
      invFun := worldShift U (-z)
      left_inv := fun x => by rw [worldShift_comp, add_neg_cancel, worldShift_zero]
      right_inv := fun x => by rw [worldShift_comp, neg_add_cancel, worldShift_zero]
      measurable_toFun := h1
      measurable_invFun := h2 }
  exact e.measurableEmbedding

/-- Merging two translated worlds along `I` is the translate of merging along the translated region.
-/
theorem mergeWorld_worldShift (I : Set Plane) (z : ℤ × ℤ) (x y : World U Λ) :
    mergeWorld I (worldShift U z x) (worldShift U z y) =
      worldShift U z (mergeWorld {p | p - toPlane z ∈ I} x y) := by
  classical
  have hE : ∀ e : Edge, edgeMidpoint (Bridge.edgeShift z e) - toPlane z = edgeMidpoint e := fun e =>
  by
    rw [edgeMidpoint_edgeShift, add_sub_cancel_right]
  have hI : ∀ i : U.Index, U.location (U.shift z i) - toPlane z = U.location i := fun i => by
    rw [U.location_shift, add_sub_cancel_right]
  refine Prod.ext ?_ ?_
  · funext e
    change (if edgeMidpoint e ∈ I then x.1 (Bridge.edgeShift z e) else y.1 (Bridge.edgeShift z e)) =
      if edgeMidpoint (Bridge.edgeShift z e) - toPlane z ∈ I then x.1 (Bridge.edgeShift z e)
        else y.1 (Bridge.edgeShift z e)
    rw [hE]
  · funext ℓ
    refine Prod.ext ?_ ?_
    · funext i
      change (if U.location i ∈ I then (x.2 ℓ).1 (U.shift z i) else (y.2 ℓ).1 (U.shift z i)) =
        if U.location (U.shift z i) - toPlane z ∈ I then (x.2 ℓ).1 (U.shift z i)
          else (y.2 ℓ).1 (U.shift z i)
      rw [hI]
    · funext e
      change (if edgeMidpoint e ∈ I then (x.2 ℓ).2 (Bridge.edgeShift z e) else (y.2 ℓ).2
      (Bridge.edgeShift z e)) =
        if edgeMidpoint (Bridge.edgeShift z e) - toPlane z ∈ I then (x.2 ℓ).2 (Bridge.edgeShift z e)
          else (y.2 ℓ).2 (Bridge.edgeShift z e)
      rw [hE]

/-- The centered conditional mean at a translated world is the centered conditional mean of the
translated variable
along the translated region. -/
theorem centeredCond_worldShift (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField) {Λ :
    Type}
    (z : ℤ × ℤ) (I : Set Plane) (G : World U Λ → ℝ) (x : World U Λ) :
    centeredCond P I G (worldShift U z x) =
      centeredCond P {p | p - toPlane z ∈ I} (fun y => G (worldShift U z y)) x := by
  let := worldMeasurableSpace U Λ
  have hmp := worldTranslate_measurePreserving P F hPF U (Λ := Λ) z
  have hemb := measurableEmbedding_worldShift P F hPF U (Λ := Λ) z
  have hint : ∀ H : World U Λ → ℝ,
      ∫ y, H (worldShift U z y) ∂(worldLaw P U Λ) = ∫ y, H y ∂(worldLaw P U Λ) :=
    fun H => hmp.integral_comp hemb H
  unfold centeredCond condMean
  simp only []
  rw [← hint (fun y => G (mergeWorld I (worldShift U z x) y)), ← hint G]
  simp only [mergeWorld_worldShift]

end AhlbergHoffman.Strict.Improvement
