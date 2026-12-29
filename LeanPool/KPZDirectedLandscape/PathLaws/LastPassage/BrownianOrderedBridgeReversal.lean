/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeDisintegration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeOccupationAux

/-! # Time reversal of ordered Brownian bridges -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.DL

private theorem measurable_reverse (T : ℝ≥0) :
    Measurable (reverseIntervalPath 0 (T : ℝ)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

/-- Coordinatewise reversal exchanges endpoints in the restricted bridge product,
by `map_reverseIntervalPath_brownianBridgeLaw_provider` and `measurableSet_ordered_paths`. -/
theorem map_orderedBridgeRestricted_reverse {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    (orderedBridgeRestricted T hT x y).map
      (fun X i => reverseIntervalPath 0 (T : ℝ) (X i)) =
    orderedBridgeRestricted T hT y x := by
  let R := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => reverseIntervalPath 0 (T : ℝ) (X i)
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u : Icc (0 : ℝ) (T : ℝ), StrictMono (fun i => X i u)}
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_reverse T).comp (measurable_pi_apply i)
  -- Reflection is an involution on the closed time interval.
  have hA : R ⁻¹' A = A := by
    ext X
    constructor
    · intro h u
      let v : Icc (0 : ℝ) (T : ℝ) := ⟨(T : ℝ) - u, by constructor <;> linarith [u.property.1,
                                                        u.property.2]⟩
      have hv := h v
      simpa only [R, A, mem_ofPred_eq, reverseIntervalPath, ContinuousMap.coe_mk,
        zero_add, v, sub_sub_cancel] using hv
    · intro h u
      simpa only [R, reverseIntervalPath, ContinuousMap.coe_mk, zero_add] using
        h ⟨(T : ℝ) - u, by constructor <;> linarith [u.property.1, u.property.2]⟩
  -- The scalar bridge reversal lifts to the finite independent product.
  have hprod : (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
      standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).map R =
      Measure.pi fun i => (brownianBridgeLaw hT (y i) (x i)
        standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)) := by
    rw [Measure.pi_map_pi (fun _ => (measurable_reverse T).aemeasurable)]
    congr 1
    funext i
    simpa only [BridgeOccupationAux.scaledPathLaw_one] using
      map_reverseIntervalPath_brownianBridgeLaw_provider standardWienerPathLaw
        standardWienerPathLaw_isBrownian 1 T hT (x i) (y i)
  -- Restriction commutes with the measurable map because the event is invariant.
  change ((Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i)
    standardWienerPathLaw : Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))).restrict A).map R = _
  rw [← hA, ← Measure.restrict_map hR (measurableSet_ordered_paths : MeasurableSet A), hprod]
  rfl

/-- Coordinatewise reversal exchanges the endpoints of the normalized ordered bridge,
by `map_orderedBridgeRestricted_reverse` and `orderedBrownianBridgeKernel`. -/
theorem map_orderedBrownianBridgeKernel_reverse {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    (orderedBrownianBridgeKernel T hT x ⟨y, hy⟩).map
      (fun X i => reverseIntervalPath 0 (T : ℝ) (X i)) =
    orderedBrownianBridgeKernel T hT y ⟨x, hx⟩ := by
  -- The pushforward identity preserves total mass and hence the normalizing factor.
  have hm : orderedBridgeRestricted T hT x y univ =
      orderedBridgeRestricted T hT y x univ := by
    rw [← map_orderedBridgeRestricted_reverse T hT x y, Measure.map_apply_of_aemeasurable]
    · rfl
    · exact (Measurable.of_eval fun i =>
        (measurable_reverse T).comp (measurable_pi_apply i)).aemeasurable
    · exact MeasurableSet.univ
  change ((orderedBridgeRestricted T hT x y univ)⁻¹ •
    orderedBridgeRestricted T hT x y).map _ =
    (orderedBridgeRestricted T hT y x univ)⁻¹ • orderedBridgeRestricted T hT y x
  rw [Measure.map_smul, hm, map_orderedBridgeRestricted_reverse]
  exact (Measurable.of_eval fun i =>
    (measurable_reverse T).comp (measurable_pi_apply i)).aemeasurable

end PathLaws.DL
