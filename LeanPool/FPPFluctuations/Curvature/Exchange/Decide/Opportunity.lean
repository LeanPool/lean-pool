/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import Mathlib.MeasureTheory.Measure.Prod

/-! Fresh-randomness sections and the opportunity event (pl:5023–5034). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance

/-- The opportunity event `L_r` (x:op, pl:5029): `A_r ∩ B_r ∩ P_r ∩ {P_T(K_r) ≥ p_*/2}`. -/
noncomputable def opportunity (A B Pr : Set PairSample) (K : Set (PairSample × Fresh))
    (pstar : ℝ≥0∞) : Set PairSample :=
  A ∩ B ∩ Pr ∩ {z | pstar / 2 ≤ freshLaw {u | (z, u) ∈ K}}

/-- `P_T(K_r)` is an exterior quantity when every section of `K_r` is (pl:5028). -/
theorem isDeterminedOutside_freshLaw_section (Hole : Set (Bool × RCoord))
    {K : Set (PairSample × Fresh)} (hK : ∀ u, IsDeterminedOutside Hole {z | (z, u) ∈ K})
    (c : ℝ≥0∞) : IsDeterminedOutside Hole {z | c ≤ freshLaw {u | (z, u) ∈ K}} := by
  intro x y hxy
  have hSections : {u | (x, u) ∈ K} = {u | (y, u) ∈ K} :=
    Set.ext fun u => hK u x y hxy
  change c ≤ freshLaw {u | (x, u) ∈ K} ↔ c ≤ freshLaw {u | (y, u) ∈ K}
  rw [hSections]

theorem measurableSet_opportunity {A B Pr : Set PairSample} {K : Set (PairSample × Fresh)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hP : MeasurableSet Pr) (hK : MeasurableSet K)
    (pstar : ℝ≥0∞) : MeasurableSet (opportunity A B Pr K pstar) := by
  have hSection : Measurable fun z => freshLaw {u | (z, u) ∈ K} :=
    measurable_measure_prodMk_left hK
  exact ((hA.inter hB).inter hP).inter (measurableSet_le measurable_const hSection)

end FPPCurvature
