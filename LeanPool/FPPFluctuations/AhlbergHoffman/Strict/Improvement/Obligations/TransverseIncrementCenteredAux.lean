/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.TransverseIncrementCenteredAuxBasic

/-!
# Measurability of the signed crossing trip and of the potential increment
(`transverseIncrement_centered`)

The signed trip through the canonical crossing vertex (the integrand of `networkComparison`) and the
potential
increment between two marked cuts are measurable functions of the world. The trip is a function of
the crossing
vertex, whose fibres are measurable, and of the signed excesses of the two copy walks, which are
measurable for each
fixed pair of occurrence coordinates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.TransverseIncrementCenteredAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The signed excess between two measurable occurrence coordinates is measurable. -/
theorem measurable_signedExcess (h : Plane →L[ℝ] ℝ) (n : ℕ+) {w : Ω → Config} (hw : Measurable w)
    {R : Ω → ParametrizedWalk} (hR : Measurable (fun x => (R x).val)) {a b : Ω → ℝ}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => signedExcess h n (w x) (R x) (a x) (b x)) := by
  unfold signedExcess
  exact Measurable.ite (measurableSet_le ha hb) (copyMeasurable_forward h n hw hR ha hb)
    (copyMeasurable_forward h n hw hR hb ha).neg

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The signed trip of two copies through their canonical crossing vertex (`0` if there is none). -/
noncomputable def trip (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ)
    (w : World π.U Λ) : ℝ :=
  Option.elim (crossingVertex π cA cB o w) 0 fun k =>
    signedExcess f.h n w.1 (copyWalk π cA w) (copyCut π cA w i) (k.1 : ℝ) +
      signedExcess f.h n w.1 (copyWalk π cB w) (k.2 : ℝ) (copyCut π cB w i')

/-- The signed trip is a measurable function of the world. -/
theorem measurable_trip (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (trip π cA cB o i i') := by
  let _ := worldMeasurableSpace π.U Λ
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hV : Measurable (fun x : World π.U Λ => crossingVertex π cA cB o x) :=
    measurable_to_countable' fun v => measurableSet_crossingVertex_eq π cA cB o v
  have hRA := copyMeasurable_walk π cA
  have hRB := copyMeasurable_walk π cB
  have hcA : Measurable (fun w : World π.U Λ => copyCut π cA w (i : ℝ)) :=
    Roads.measurable_cutParameter hRA (i : ℝ)
  have hcB : Measurable (fun w : World π.U Λ => copyCut π cB w (i' : ℝ)) :=
    Roads.measurable_cutParameter hRB (i' : ℝ)
  have hsel := copyMeasurable_select hV (F := fun v (w : World π.U Λ) =>
      Option.elim v 0 fun k =>
        signedExcess f.h n w.1 (copyWalk π cA w) (copyCut π cA w i) (k.1 : ℝ) +
          signedExcess f.h n w.1 (copyWalk π cB w) (k.2 : ℝ) (copyCut π cB w i')) (fun v => by
    rcases v with _ | ⟨a, b⟩
    · exact measurable_const
    · exact (measurable_signedExcess f.h n measurable_fst hRA hcA measurable_const).add
        (measurable_signedExcess f.h n measurable_fst hRB measurable_const hcB))
  exact hsel

/-- The potential increment between the marked cut `i'` of `cB` and the marked cut `i` of `cA` is
measurable.
-/
theorem measurable_increment (π : RoadPair P g n) (cA cB : RoadCopy Λ) (i i' : ℤ) :
    letI := worldMeasurableSpace π.U Λ
    Measurable (fun x : World π.U Λ =>
      (occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
        (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal) := by
  let _ := worldMeasurableSpace π.U Λ
  have hRA := copyMeasurable_walk π cA
  have hRB := copyMeasurable_walk π cB
  exact (copyMeasurable_occurrencePotential f.h n measurable_fst hRB
    (Roads.measurable_cutParameter hRB (i' : ℝ))).sub
    (copyMeasurable_occurrencePotential f.h n measurable_fst hRA
      (Roads.measurable_cutParameter hRA (i : ℝ)))

end AhlbergHoffman.Strict.Improvement.TransverseIncrementCenteredAux
