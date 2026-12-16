/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrementTransverse
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrict

/-! # Relabelling and the triangle inequality for marked gauge errors. -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

attribute [local instance] AhlbergHoffman.Strict.PrivateField.sampleMeasurable
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace

namespace AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ Λ' : Type}

/-- Change the label of a road copy while retaining its type and lattice shift. -/
def relabel (e : Λ → Λ') (c : RoadCopy Λ) : RoadCopy Λ' :=
  ⟨c.isB, c.shift, e c.label⟩

/-- Pull the private input of each retained label back along the map `e`. -/
def restrict (U : PrivateField) (e : Λ → Λ') (x : World U Λ') : World U Λ :=
  (x.1, fun l => x.2 (e l))

theorem measurable_restrict (U : PrivateField) (e : Λ → Λ') :
    Measurable (restrict U e) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun l => (measurable_pi_apply (e l)).comp
    measurable_snd)

theorem integral_restrict (U : PrivateField) (e : Λ → Λ') (he : Function.Injective e)
    (F : World U Λ → ℝ) (hF : Measurable F) :
    ∫ x, F (restrict U e x) ∂(worldLaw P U Λ') = ∫ x, F x ∂(worldLaw P U Λ) := by
  rw [← worldLaw_map_restrict P U e he]
  exact (integral_map (measurable_restrict U e).aemeasurable hF.aestronglyMeasurable).symm

theorem gauge_relabel (π : RoadPair P g n) (e : Λ → Λ') (he : Function.Injective e)
    (c : RoadCopy Λ) (i : ℤ) (x : World π.U Λ') :
    markedGauge π (relabel e c) x i = markedGauge π c (restrict π.U e x) i := by
  have hF := MarkedGaugeIncrementTransverseAux.measurable_copyForward π c i 100
  have hmerge (y : World π.U Λ') :
      restrict π.U e (mergeWorld (gaugeWindow g n c i) x y) =
        mergeWorld (gaugeWindow g n c i) (restrict π.U e x) (restrict π.U e y) := rfl
  have h1 := integral_restrict (P := P) π.U e he (fun y => copyForward π c y i 100) hF
  have h2 := integral_restrict (P := P) π.U e he
    (fun y => copyForward π c (mergeWorld (gaugeWindow g n c i) (restrict π.U e x) y) i 100)
    (hF.comp ((copyMeasurable_merge π.U (gaugeWindow g n c i)).comp
      (measurable_const.prodMk measurable_id)))
  unfold markedGauge centeredCond condMean
  change anchorOffset π c.isB -
      ((∫ y, copyForward π c (restrict π.U e (mergeWorld (gaugeWindow g n c i) x y)) i 100
        ∂(worldLaw P π.U Λ')) -
       ∫ y, copyForward π c (restrict π.U e y) i 100 ∂(worldLaw P π.U Λ')) = _
  simp only [hmerge, h1, h2]

/-- Difference between the marked gauge and the potential at the same cut. -/
noncomputable def error (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (x : World π.U Λ) : ℝ :=
  markedGauge π c x i - ExteriorProjectionAux.pot π c i x

/-- Integrated absolute difference between the gauge errors at two marked cuts. -/
noncomputable def distance (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |error π d j x - error π c i x| ∂(worldLaw P π.U Λ)

theorem measurable_error (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    Measurable (error π c i) :=
  (measurable_const.sub (copyMeasurable_centered π _
    (MarkedGaugeIncrementTransverseAux.measurable_copyForward π c i 100))).sub
      (ExteriorProjectionAux.measurable_pot π c i)

theorem distance_eq (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ) :
    distance π c d i j =
      ∫⁻ x, ENNReal.ofReal |markedGauge π d x j - markedGauge π c x i -
        ((occurrencePotential f.h n x.1 (copyWalk π d x) (copyCut π d x j)).toReal -
          (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)|
        ∂(worldLaw P π.U Λ) := by
  unfold distance
  congr 1
  funext x
  congr 2
  unfold error ExteriorProjectionAux.pot
  ring

theorem distance_symm (π : RoadPair P g n) (c d : RoadCopy Λ) (i j : ℤ) :
    distance π c d i j = distance π d c j i := by
  unfold distance
  simp only [abs_sub_comm]

theorem distance_triangle (π : RoadPair P g n) (c d e : RoadCopy Λ) (i j k : ℤ) :
    distance π c e i k ≤ distance π c d i j + distance π d e j k := by
  calc
    distance π c e i k ≤ ∫⁻ x, (ENNReal.ofReal |error π d j x - error π c i x| +
        ENNReal.ofReal |error π e k x - error π d j x|) ∂(worldLaw P π.U Λ) := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [add_comm] using abs_sub_le (error π e k x) (error π d j x) (error π c i x))
    _ = _ := lintegral_add_left
      ((continuous_abs.measurable.comp ((measurable_error π d j).sub (measurable_error π c
        i))).ennreal_ofReal) _

theorem distance_relabel (π : RoadPair P g n) (e : Λ → Λ') (he : Function.Injective e)
    (c d : RoadCopy Λ) (i j : ℤ) :
    distance π (relabel e c) (relabel e d) i j = distance π c d i j := by
  have herr (a : RoadCopy Λ) (k : ℤ) (x : World π.U Λ') :
      error π (relabel e a) k x = error π a k (restrict π.U e x) := by
    unfold error
    rw [gauge_relabel π e he]
    rfl
  unfold distance
  simp only [herr]
  have hmp : MeasurePreserving (restrict π.U e) (worldLaw P π.U Λ') (worldLaw P π.U Λ) :=
    ⟨measurable_restrict π.U e, worldLaw_map_restrict P π.U e he⟩
  exact hmp.lintegral_comp ((continuous_abs.measurable.comp ((measurable_error π d j).sub
    (measurable_error π c i))).ennreal_ofReal)

end AhlbergHoffman.Strict.Improvement.MarkedGaugeIncrementAux
