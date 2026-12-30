/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxLink
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AnchorMeansAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslate
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrict
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreserving

/-!
# Relabelling, translating and the whole periods of the walls (helpers for `link_law_translate`)

* `relabel e`: the world in which label `ℓ` reads the inputs of the label `e ℓ`. For a bijection `e`
it preserves the
  world law (`worldLaw_map_restrict`) and commutes with merging, so it moves the marked gauge to the
  marked
  gauge of the relabelled copy (`markedGauge_relabel`).
* `worldTransform W e = worldShift W ∘ relabel e`. It preserves the world law
(`worldTranslate_measurePreserving`),
  and the copies of the transformed world correspond to the copies, translated by `W` and relabelled
  by
  `e`, of the original world (`walkCorr_transform`, `markedGauge_transform`).
* Almost surely the walk of a copy translated by a whole number `r` of periods is the walk of the
copy reindexed, with
  the nominal clock shifted by `r` (`ae_corr_translate`, from the covariance of the roads and
  `prepare_law`), and so is
  its marked gauge, the centered conditional mean being compatible with almost sure equalities of
  the conditioned
  variable (`ae_markedGauge_period`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

open AhlbergHoffman.Strict.Improvement.AnchorMeansAux
  AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {U : PrivateField} {Λ : Type}

/-! ### Relabelling worlds -/

/-- The world in which the label `ℓ` reads the inputs of the label `e ℓ`. -/
def relabel (e : Λ → Λ) (x : World U Λ) : World U Λ := (x.1, fun ℓ => x.2 (e ℓ))

theorem copyWalk_relabel (π : RoadPair P g n) (e : Λ → Λ) (c : RoadCopy Λ) (x : World π.U Λ) :
    copyWalk π c (relabel e x) = copyWalk π ⟨c.isB, c.shift, e c.label⟩ x := rfl

theorem mergeWorld_relabel (e : Λ → Λ) (I : Set Plane) (x y : World U Λ) :
    mergeWorld I (relabel e x) (relabel e y) = relabel e (mergeWorld I x y) := rfl

/-- The relabelling along a bijection is a measurable embedding. -/
theorem measurableEmbedding_relabel (U : PrivateField) (e : Λ ≃ Λ) :
    letI := worldMeasurableSpace U Λ
    MeasurableEmbedding (relabel (U := U) e) := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have h1 : ∀ e' : Λ ≃ Λ, Measurable (relabel (U := U) e') := fun e' =>
    measurable_fst.prodMk (measurable_pi_iff.2 fun ℓ => (measurable_pi_apply (e' ℓ)).comp
      measurable_snd)
  let E : World U Λ ≃ᵐ World U Λ :=
    { toFun := relabel e
      invFun := relabel e.symm
      left_inv := fun x => by
        refine Prod.ext rfl (funext fun ℓ => ?_)
        simp [relabel]
      right_inv := fun x => by
        refine Prod.ext rfl (funext fun ℓ => ?_)
        simp [relabel]
      measurable_toFun := h1 e
      measurable_invFun := h1 e.symm }
  exact E.measurableEmbedding

/-- The relabelling along a bijection preserves the world law (`worldLaw_map_restrict`). -/
theorem measurePreserving_relabel (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField)
    (e : Λ ≃ Λ) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (relabel (U := U) e) (worldLaw P U Λ) (worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  exact ⟨(measurableEmbedding_relabel U e).measurable, worldLaw_map_restrict P U e e.injective⟩

/-- The marked gauge in a relabelled world is the marked gauge of the relabelled copy. -/
theorem markedGauge_relabel (P : Measure Config) [IsProbabilityMeasure P] (π : RoadPair P g n) (e :
  Λ ≃ Λ)
    (c : RoadCopy Λ) (x : World π.U Λ) (i : ℤ) :
    markedGauge π c (relabel e x) i = markedGauge π ⟨c.isB, c.shift, e c.label⟩ x i := by
  let := worldMeasurableSpace π.U Λ
  have hmp := measurePreserving_relabel P π.U e
  have hemb := measurableEmbedding_relabel π.U e
  have hint : ∀ H : World π.U Λ → ℝ,
      ∫ y, H (relabel e y) ∂(worldLaw P π.U Λ) = ∫ y, H y ∂(worldLaw P π.U Λ) :=
    fun H => hmp.integral_comp hemb H
  unfold markedGauge
  congr 1
  unfold centeredCond condMean
  simp only []
  rw [← hint (fun y => copyForward π c (mergeWorld (gaugeWindow g n c i) (relabel e x) y) i 100),
    ← hint (fun y => copyForward π c y i 100)]
  simp only [mergeWorld_relabel]
  rfl

/-! ### The transformation of worlds -/

/-- Relabel along `e`, then translate by `W`. -/
def worldTransform (U : PrivateField) (W : ℤ × ℤ) (e : Λ ≃ Λ) (x : World U Λ) : World U Λ :=
  worldShift U W (relabel e x)

theorem measurePreserving_worldTransform (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField)
    (W : ℤ × ℤ) (e : Λ ≃ Λ) :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (worldTransform U W e) (worldLaw P U Λ) (worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  exact (worldTranslate_measurePreserving P F hPF U (Λ := Λ) W).comp (measurePreserving_relabel P U
    e)

/-- A copy of the transformed world corresponds to the copy, translated by `W` and relabelled by
`e`, of the world.
-/
theorem walkCorr_transform (π : RoadPair P g n) (W : ℤ × ℤ) (e : Λ ≃ Λ) (c : RoadCopy Λ)
    (x : World π.U Λ) :
    WalkCorr π (⟨c.isB, c.shift + W, e c.label⟩ : RoadCopy Λ) c x (worldTransform π.U W e x) 0 0 W
      := by
  obtain ⟨R, h1, h2⟩ := copyWalk_worldShift π c W (relabel e x)
  refine ⟨⟨fun m => ?_, fun t => ?_⟩, rfl⟩
  · change (copyWalk π (c.translate W) (relabel e x)).val.1 (m + 0) =
      (copyWalk π c (worldShift π.U W (relabel e x))).val.1 m + W
    rw [h1, h2]
    simp [translateWalk, add_assoc]
  · change (copyWalk π (c.translate W) (relabel e x)).val.2 (t + ((0 : ℤ) : ℝ)) =
      (copyWalk π c (worldShift π.U W (relabel e x))).val.2 t + ((0 : ℤ) : ℝ)
    rw [h1, h2]
    simp [translateWalk]

theorem markedGauge_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (W : ℤ × ℤ) (e : Λ ≃ Λ) (c : RoadCopy Λ)
    (x : World π.U Λ) (i : ℤ) :
    markedGauge π c (worldTransform π.U W e x) i =
      markedGauge π (⟨c.isB, c.shift + W, e c.label⟩ : RoadCopy Λ) x i := by
  calc markedGauge π c (worldTransform π.U W e x) i
      = markedGauge π (⟨c.isB, c.shift + W, c.label⟩ : RoadCopy Λ) (relabel e x) i :=
        markedGauge_translate P F hPF p hp hMoment hAtom μ hμ f g n π c W i (relabel e x)
    _ = markedGauge π (⟨c.isB, c.shift + W, e c.label⟩ : RoadCopy Λ) x i :=
        markedGauge_relabel P π e (⟨c.isB, c.shift + W, c.label⟩ : RoadCopy Λ) x i

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
