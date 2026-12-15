/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAuxLocal
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutExcessStationaryAuxCov
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTail
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjoint

/-! # Stationarity and assembly of the iid tail field -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.AccessJIidAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- A common translation of all inputs transports the entire finite correction. -/
theorem identDistrib_field
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (ap : AccessParams) (cS : ℝ) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    IdentDistrib (field π ap cS z) (field π ap cS z')
      (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hΦ := AccessFieldIidAux.measurePreserving_transform (P := P) F hPF a b z z' π.U
  have heq : field π ap cS z =ᵐ[worldLaw P π.U (Bool × ℤ)]
      field π ap cS z' ∘ AccessFieldIidAux.transform a b z z' π.U := by
    filter_upwards
      [AccessFieldIidAux.ae_accessField_transform F hPF p hp hMoment hAtom hμ π ha hb ap.S ap.rObs
        z z',
       CutExcessStationaryAux.ae_cutExcess_selectedIndex_transform F hPF p hp hMoment hAtom hμ
        π ha hb ap z z'] with x hY hE
    change field π ap cS z x = field π ap cS z' (AccessFieldIidAux.transform a b z z' π.U x)
    unfold field
    rw [hY, sum_neighbors ap.K z, sum_neighbors ap.K z']
    rw [Finset.sum_congr rfl (fun d (_ : d ∈ neighbors ap.K 0) => (hE d).1)]
  refine ⟨(measurable_field π ap cS z).aemeasurable,
    (measurable_field π ap cS z').aemeasurable, ?_⟩
  calc
    Measure.map (field π ap cS z) (worldLaw P π.U (Bool × ℤ)) =
        Measure.map (field π ap cS z' ∘ AccessFieldIidAux.transform a b z z' π.U)
          (worldLaw P π.U (Bool × ℤ)) := Measure.map_congr heq
    _ = Measure.map (field π ap cS z')
        (Measure.map (AccessFieldIidAux.transform a b z z' π.U)
          (worldLaw P π.U (Bool × ℤ))) :=
      (Measure.map_map (measurable_field π ap cS z') hΦ.measurable).symm
    _ = Measure.map (field π ap cS z') (worldLaw P π.U (Bool × ℤ)) := by rw [hΦ.map_eq]

end AhlbergHoffman.Strict.Improvement.AccessJIidAux
