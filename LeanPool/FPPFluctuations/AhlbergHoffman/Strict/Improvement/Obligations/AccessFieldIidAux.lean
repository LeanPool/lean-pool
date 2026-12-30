/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Probability.IdentDistrib
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccessFieldIidAuxBasic

/-!
# Helpers for `accessField_iid`: measurability, locality and translation covariance of the access
field

Source: Part V, Section 7.1.

* `measurable_accessField`: `Y_z` is a measurable function of the world (the conditional mean is a
parametric integral of
  the measurable box excess).
* `accessField_mergeWorld`: `Y_z` is unchanged when the inputs outside the observation region of `z`
are resampled, which is
  the pointwise form of "`Y_z` is a function of the central inputs" (Part V, Section 7.1).
* `ae_boxExcess_transform`, `ae_boxCharge_transform`, `ae_accessField_transform`: almost surely the
box excess, the charge
  and the access field of the cell `z` are those of the cell `z'` in the world transformed by the
  relabelling and the lattice
  translation of the `(A,B)`-coordinate translation `z - z'` (Part V, Section 7, "integer
  translations in these coordinates preserve the
  joint law").
* `identDistrib_accessField`: the access fields of two cells are identically distributed.
* `accessField_iid_aux`: the statement of `accessField_iid`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux (worldTransform labelShift
  labelShift_injective measurePreserving_worldTransform gridCrossingVertex_transform)

namespace AhlbergHoffman.Strict.Improvement.AccessFieldIidAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Measurability and locality -/

/-- The conditional mean of a measurable function is a measurable function of the world. -/
theorem measurable_condMean (P : Measure Config) [IsProbabilityMeasure P] (U : PrivateField) {Λ :
  Type}
    (I : Set Plane) (G : World U Λ → ℝ) (hG : Measurable[worldMeasurableSpace U Λ, inferInstance]
      G) :
    Measurable[worldMeasurableSpace U Λ, inferInstance] (condMean P I G) := by
  let := worldMeasurableSpace U Λ
  have := WorldLawIndep.isProbabilityMeasure_worldLaw P U Λ
  have h : Measurable (fun p : World U Λ × World U Λ => G (mergeWorld I p.1 p.2)) :=
    hG.comp (WorldLawIndep.measurable_mergeWorld I)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

/-- The access field is a measurable function of the world. -/
theorem measurable_accessField (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (accessField π S rObs z) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have h := measurable_condMean P π.U (observationRegion g n rObs z) (fun y => boxExcess π S z y)
    (BoxExcessIntegrableAux.measurable_boxExcess π S z)
  exact ((h.const_mul (π.value)⁻¹).neg).max measurable_const

/-- The access field only depends on the inputs located in the observation region of its cell. -/
theorem accessField_mergeWorld (π : RoadPair P g n) (S rObs : ℕ) (z : ℤ × ℤ) (x y : World π.U (Bool
  × ℤ)) :
    accessField π S rObs z (mergeWorld (observationRegion g n rObs z) x y) = accessField π S rObs z
      x := by
  unfold accessField boxCharge condMean
  simp only [mergeWorld_mergeWorld_right]

/-! ### Translation covariance -/

/-- The transformation of worlds associated with the translation of the cell `z'` to the cell `z`.
-/
noncomputable def transform (a b z z' : ℤ × ℤ) (U : PrivateField) (x : World U (Bool × ℤ)) :
    World U (Bool × ℤ) :=
  worldTransform U (labelShift (z.1 - z'.1) (z.2 - z'.2)) (shiftVec a b z z') x

theorem measurePreserving_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (a b z z' : ℤ × ℤ) (U :
      PrivateField) :
    letI := worldMeasurableSpace U (Bool × ℤ)
    MeasurePreserving (transform a b z z' U) (worldLaw P U (Bool × ℤ)) (worldLaw P U (Bool × ℤ)) :=
  measurePreserving_worldTransform P F hPF U (labelShift_injective _ _) (shiftVec a b z z')

/-- Almost surely the box excess of the cell `z` is that of the cell `z'` in the transformed world.
-/
theorem ae_boxExcess_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S : ℕ) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      boxExcess π S z x = boxExcess π S z' (transform a b z z' π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hSW := gridCrossingVertex_transform F hPF p hp hMoment hAtom hμ π ha hb
    (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) (z'.1 - ((S / 2 : ℕ) : ℤ)) (z'.2 - ((S / 2
      : ℕ) : ℤ))
  have hNE := gridCrossingVertex_transform F hPF p hp hMoment hAtom hμ π ha hb
    (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) (z'.1 + ((S / 2 : ℕ) : ℤ)) (z'.2 + ((S / 2
      : ℕ) : ℤ))
  have e1 : z.1 - ((S / 2 : ℕ) : ℤ) - (z'.1 - ((S / 2 : ℕ) : ℤ)) = z.1 - z'.1 := by ring
  have e2 : z.2 - ((S / 2 : ℕ) : ℤ) - (z'.2 - ((S / 2 : ℕ) : ℤ)) = z.2 - z'.2 := by ring
  have e3 : z.1 + ((S / 2 : ℕ) : ℤ) - (z'.1 + ((S / 2 : ℕ) : ℤ)) = z.1 - z'.1 := by ring
  have e4 : z.2 + ((S / 2 : ℕ) : ℤ) - (z'.2 + ((S / 2 : ℕ) : ℤ)) = z.2 - z'.2 := by ring
  rw [e1, e2] at hSW
  rw [e3, e4] at hNE
  filter_upwards [hSW, hNE] with x h1 h2
  have hSW' : southWestCorner π S z x =
      (southWestCorner π S z' (transform a b z z' π.U x)).map (· + shiftVec a b z z') := h1
  have hNE' : northEastCorner π S z x =
      (northEastCorner π S z' (transform a b z z' π.U x)).map (· + shiftVec a b z z') := h2
  unfold boxExcess
  rw [hSW', hNE']
  generalize southWestCorner π S z' (transform a b z z' π.U x) = c1
  generalize northEastCorner π S z' (transform a b z z' π.U x) = c2
  rcases c1 with _ | p0 <;> rcases c2 with _ | q0 <;> simp only [Option.map_none, Option.map_some]
  have hpass : (restrictedPassage (transform a b z z' π.U x).1 (boxEdges g n S z') p0 q0) =
      restrictedPassage x.1 (boxEdges g n S z) (p0 + shiftVec a b z z') (q0 + shiftVec a b z z') :=
    restrictedPassage_edgeShift x.1 (shiftVec a b z z') (boxEdges g n S z') (boxEdges g n S z)
      (fun e => edgeShift_mem_boxEdges_iff ha hb S z z' e) p0 q0
  rw [hpass, toPlane_add_lattice, toPlane_add_lattice, add_sub_add_right_eq_sub]

/-- Almost surely the charge of the cell `z` is that of the cell `z'` in the transformed world. -/
theorem ae_boxCharge_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S rObs : ℕ) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      boxCharge π S rObs z x = boxCharge π S rObs z' (transform a b z z' π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hΦ := measurePreserving_transform (P := P) F hPF a b z z' π.U
  have hmerge := mergeWorld_measurePreserving_core P F hPF π.U (Λ := Bool × ℤ) (observationRegion g
    n rObs z)
  have hbe := ae_boxExcess_transform F hPF p hp hMoment hAtom hμ π ha hb S z z'
  have hxy := hmerge.quasiMeasurePreserving.ae hbe
  have hx := Measure.ae_ae_of_ae_prod hxy
  filter_upwards [hx] with x hx
  have hmg : ∀ y : World π.U (Bool × ℤ), transform a b z z' π.U (mergeWorld (observationRegion g n
    rObs z) x y) =
      mergeWorld (observationRegion g n rObs z') (transform a b z z' π.U x) (transform a b z z' π.U
        y) :=
    fun y => by
      unfold transform
      rw [worldTransform_mergeWorld, setOf_sub_mem_observationRegion ha hb]
  have hH : Measurable (fun y : World π.U (Bool × ℤ) =>
      boxExcess π S z' (mergeWorld (observationRegion g n rObs z') (transform a b z z' π.U x) y)) :=
    (BoxExcessIntegrableAux.measurable_boxExcess π S z').comp
      ((WorldLawIndep.measurable_mergeWorld _).comp (measurable_const.prodMk measurable_id))
  have hint := integral_map (μ := worldLaw P π.U (Bool × ℤ)) hΦ.measurable.aemeasurable
    (φ := transform a b z z' π.U) hH.aestronglyMeasurable
  rw [hΦ.map_eq] at hint
  unfold boxCharge condMean
  congr 1
  calc ∫ y, boxExcess π S z (mergeWorld (observationRegion g n rObs z) x y) ∂(worldLaw P π.U (Bool
    × ℤ))
      = ∫ y, boxExcess π S z' (transform a b z z' π.U (mergeWorld (observationRegion g n rObs z) x
        y))
          ∂(worldLaw P π.U (Bool × ℤ)) := integral_congr_ae hx
    _ = ∫ y, boxExcess π S z' (mergeWorld (observationRegion g n rObs z') (transform a b z z' π.U x)
          (transform a b z z' π.U y)) ∂(worldLaw P π.U (Bool × ℤ)) := by simp only [hmg]
    _ = ∫ y, boxExcess π S z' (mergeWorld (observationRegion g n rObs z') (transform a b z z' π.U
      x) y)
          ∂(worldLaw P π.U (Bool × ℤ)) := hint.symm

/-- Almost surely the access field of the cell `z` is that of the cell `z'` in the transformed
world.
-/
theorem ae_accessField_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S rObs : ℕ) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      accessField π S rObs z x = accessField π S rObs z' (transform a b z z' π.U x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [ae_boxCharge_transform F hPF p hp hMoment hAtom hμ π ha hb S rObs z z'] with x hx
  unfold accessField
  rw [hx]

/-- The access fields of two cells are identically distributed. -/
theorem identDistrib_accessField
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (S rObs : ℕ) (z z' : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    IdentDistrib (accessField π S rObs z) (accessField π S rObs z')
      (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hΦ := measurePreserving_transform (P := P) F hPF a b z z' π.U
  have hae := ae_accessField_transform F hPF p hp hMoment hAtom hμ π ha hb S rObs z z'
  refine ⟨(measurable_accessField π S rObs z).aemeasurable, (measurable_accessField π S rObs
    z').aemeasurable, ?_⟩
  calc Measure.map (accessField π S rObs z) (worldLaw P π.U (Bool × ℤ))
      = Measure.map (accessField π S rObs z' ∘ transform a b z z' π.U) (worldLaw P π.U (Bool × ℤ))
        :=
        Measure.map_congr hae
    _ = Measure.map (accessField π S rObs z') (Measure.map (transform a b z z' π.U)
          (worldLaw P π.U (Bool × ℤ))) :=
        (Measure.map_map (measurable_accessField π S rObs z') hΦ.measurable).symm
    _ = Measure.map (accessField π S rObs z') (worldLaw P π.U (Bool × ℤ)) := by rw [hΦ.map_eq]

/-! ### Assembly -/

/-- The statement of `accessField_iid`. -/
theorem accessField_iid_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∃ r₀₀ : ℕ, ∀ r₀ : ℕ, r₀₀ ≤ r₀ → ∀ S rObs : ℕ, Even S →
      100 * (rObs + r₀) < S →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ c : ℤ × ℤ,
        letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
        (∀ z : ℤ × ℤ, Measurable (accessField π S rObs z)) ∧
        iIndepFun (fun z : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
            accessField π S rObs z.val) (worldLaw P π.U (Bool × ℤ)) ∧
        ∀ z z' : ℤ × ℤ, (S : ℤ) ∣ z.1 - c.1 → (S : ℤ) ∣ z.2 - c.2 →
          (S : ℤ) ∣ z'.1 - c.1 → (S : ℤ) ∣ z'.2 - c.2 →
          IdentDistrib (accessField π S rObs z) (accessField π S rObs z')
            (worldLaw P π.U (Bool × ℤ)) (worldLaw P π.U (Bool × ℤ)) := by
  refine ⟨1, one_pos, fun s => ⟨0, fun r₀ _ S rObs _ hS g _ _ => ?_⟩⟩
  obtain ⟨q, hq⟩ := GridCornerPotentialMeanAux.exists_lattice_period g
  refine ⟨q, 1, fun n hqn _ π c => ?_⟩
  obtain ⟨a, b, ha, hb⟩ := hq n hqn
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hdisj : Pairwise fun k k' : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
      Disjoint (observationRegion g n rObs k.val) (observationRegion g n rObs k'.val) :=
    fun k k' hkk' => disjoint_observationRegion S rObs r₀ hS c k.property k'.property fun h => hkk'
        (Subtype.ext
      h)
  have hind : iIndepFun (fun k : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} =>
      accessField π S rObs k.val) (worldLaw P π.U (Bool × ℤ)) :=
    WorldLawIndep.worldLaw_indep_disjoint_aux P hPF.1 π.U (Λ := Bool × ℤ)
      (fun k : {z : ℤ × ℤ // (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2} => observationRegion g n
        rObs k.val)
      hdisj (β := fun _ => ℝ) (fun k => accessField π S rObs k.val)
      (fun k => measurable_accessField π S rObs k.val)
      (fun k => Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun y =>
        accessField_mergeWorld π S rObs k.val x y)
  refine ⟨fun z => measurable_accessField π S rObs z, hind, ?_⟩
  intro z z' _ _ _ _
  exact identDistrib_accessField F hPF p hp hMoment hAtom hμ π ha hb S rObs z z'

end AhlbergHoffman.Strict.Improvement.AccessFieldIidAux
