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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldTranslateMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawMapRestrict
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PotentialIntegrable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking

/-!
# Probabilistic helpers for `gridCorner_potential_mean`

Source: Part V, Section 7 (integer translations of the grid coordinates preserve the joint law) and
Part V, Section 7.1.

Translating a world by a lattice vector `z = Δ₁ nA + Δ₂ nB` and relabelling the grid roads by `(Δ₁,
Δ₂)` preserves the world
law (`worldTranslate_measurePreserving`, `worldLaw_map_restrict`). Each grid road is moved to the
road with the shifted label, translated along its own
direction by an integer number of periods, so by `AdmissibleRoad.covariance` its walk is re-indexed
(`ae_copyWalk_covariance`, `ae_comparison`). Hence the canonical vertex of the crossing `(i, j)` is
the translate by `z` of
the canonical vertex of the crossing `(i - Δ₁, j - Δ₂)` in the transformed world
(`gridCrossingVertex_transform`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-! ### Covariance of the walk of a copy along its own direction -/

theorem preparedInput_translate (π : RoadPair P g n) (c : RoadCopy Λ) (x : World π.U Λ) (m : ℤ)
    (z₁ : ℤ × ℤ) (hz : toPlane z₁ = (n : ℝ) • ((m : ℝ) • copyDirection g c)) :
    MarkedGaugeMeanAux.preparedInput π (c.translate z₁) x =
      ((MarkedGaugeMeanAux.preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift z₁),
        (MarkedGaugeMeanAux.preparedInput π c x).2 ∘ ⇑(π.U.shift z₁)) := by
  have hstrip : stripEdges g n (copyDirection g c) (c.shift + z₁) =
      stripEdges g n (copyDirection g c) c.shift :=
    stripEdges_add_period g n (copyDirection g c) c.shift z₁ m hz
  have hcd : copyDirection g (c.translate z₁) = copyDirection g c := rfl
  have hsh : (c.translate z₁).shift = c.shift + z₁ := rfl
  have hlb : (c.translate z₁).label = c.label := rfl
  refine Prod.ext ?_ ?_
  · funext e
    have he : Bridge.edgeShift (c.shift + z₁) e = Bridge.edgeShift c.shift (Bridge.edgeShift z₁ e)
      := by
      rw [Bridge.edgeShift_add]
      rfl
    simp only [MarkedGaugeMeanAux.preparedInput, hcd, hsh, hlb, Function.comp_apply]
    rw [hstrip, he]
  · funext i
    simp only [MarkedGaugeMeanAux.preparedInput, hsh, hlb, Function.comp_apply]
    rw [π.U.shift_add]

/-- Almost surely, the walk of a copy is re-indexed by the walk of the copy translated along its own
direction by an
integer number of periods (unit-period covariance of the road). -/
theorem ae_copyWalk_covariance
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ (m : ℤ) (z₁ : ℤ × ℤ),
      toPlane z₁ = (n : ℝ) • ((m : ℝ) • copyDirection g c) →
      ∃ k : ℤ, (∀ j : ℤ, (copyWalk π c x).val.1 (j + k) = (copyWalk π (c.translate z₁) x).val.1 j) ∧
        ∀ t : ℝ, (copyWalk π c x).val.2 (t + k) = (copyWalk π (c.translate z₁) x).val.2 t + m := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hmp := MarkedGaugeMeanAux.measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  have hcov : ∀ᵐ q ∂(P.prod (Measure.infinitePi π.U.law)), ∀ (i : ℤ) (z : ℤ × ℤ),
      toPlane z = (n : ℝ) • ((i : ℝ) • copyDirection g c) →
      ∃ k : ℤ,
        (∀ j : ℤ, (MarkedGaugeMeanAux.copyRule π c q).val.1 (j + k) =
          (MarkedGaugeMeanAux.copyRule π c (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘
              ⇑(π.U.shift z))).val.1
          j + z) ∧
        ∀ t : ℝ, (MarkedGaugeMeanAux.copyRule π c q).val.2 (t + k) =
          (MarkedGaugeMeanAux.copyRule π c (q.1 ∘ ⇑(Bridge.edgeShift z), q.2 ∘
              ⇑(π.U.shift z))).val.2
          t + i := by
    unfold MarkedGaugeMeanAux.copyRule
    cases hb : c.isB
    · simpa [copyDirection, hb] using π.roadA.covariance
    · simpa [copyDirection, hb] using π.roadB.covariance
  filter_upwards [hmp.quasiMeasurePreserving.ae hcov] with x hx m z₁ hz₁
  obtain ⟨k, hk1, hk2⟩ := hx m z₁ hz₁
  have hprep := preparedInput_translate π c x m z₁ hz₁
  have hw1 : copyWalk π c x = translateWalk
      (MarkedGaugeMeanAux.copyRule π c (MarkedGaugeMeanAux.preparedInput π c x)) c.shift :=
    MarkedGaugeMeanAux.copyWalk_eq π c x
  have hw2 : copyWalk π (c.translate z₁) x = translateWalk
      (MarkedGaugeMeanAux.copyRule π c
        ((MarkedGaugeMeanAux.preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift z₁),
          (MarkedGaugeMeanAux.preparedInput π c x).2 ∘ ⇑(π.U.shift z₁))) (c.shift + z₁) := by
    rw [MarkedGaugeMeanAux.copyWalk_eq, hprep]
    rfl
  refine ⟨k, fun j => ?_, fun t => ?_⟩
  · rw [hw1, hw2]
    change (MarkedGaugeMeanAux.copyRule π c (MarkedGaugeMeanAux.preparedInput π c x)).val.1 (j +
        k) +
    c.shift = _ + _
    rw [hk1 j]
    abel
  · rw [hw1, hw2]
    exact hk2 t

/-! ### Transformations of the world -/

/-- Relabelling of the roads of a world along `σ`: the inputs of the label `ℓ` are those of the
label `σ ℓ`.
-/
def relabel (U : PrivateField) {Λ : Type} (σ : Λ → Λ) (x : World U Λ) : World U Λ :=
  (x.1, fun ℓ => x.2 (σ ℓ))

/-- Relabelling followed by the lattice translation of every input. -/
def worldTransform (U : PrivateField) {Λ : Type} (σ : Λ → Λ) (z : ℤ × ℤ) (x : World U Λ) : World U Λ
:=
  worldShift U z (relabel U σ x)

theorem measurable_relabel (U : PrivateField) (σ : Λ → Λ) :
    letI := worldMeasurableSpace U Λ
    Measurable (relabel U σ) := by
  let _ := U.sampleMeasurable
  exact measurable_fst.prodMk
    (Measurable.of_eval fun ℓ => (measurable_pi_apply (σ ℓ)).comp measurable_snd)

theorem measurePreserving_worldTransform
    (P : Measure Config) [IsProbabilityMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {σ : Λ → Λ} (hσ : Function.Injective σ) (z : ℤ × ℤ)
    :
    letI := worldMeasurableSpace U Λ
    MeasurePreserving (worldTransform U σ z) (worldLaw P U Λ) (worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  have h1 : MeasurePreserving (relabel U σ) (worldLaw P U Λ) (worldLaw P U Λ) :=
    ⟨measurable_relabel U σ, worldLaw_map_restrict P U σ hσ⟩
  exact (worldTranslate_measurePreserving P F hPF U z).comp h1

/-- The walk of a relabelled copy is the walk of the copy in the relabelled world. -/
theorem copyWalk_relabel (π : RoadPair P g n) (σ : Λ → Λ) (c : RoadCopy Λ) (x : World π.U Λ) :
    copyWalk π ⟨c.isB, c.shift, σ c.label⟩ x = copyWalk π c (relabel π.U σ x) := rfl

/-- The covariance of the walk of `c`, compared with the walk of `c'` in the transformed world. -/
theorem ae_comparison
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (σ : Λ → Λ) (c c' : RoadCopy Λ) (z z₁ : ℤ × ℤ)
    (m : ℤ) (hb : c.isB = c'.isB) (hl : c.label = σ c'.label) (hs : c.shift + z₁ = c'.shift + z)
    (hz : toPlane z₁ = (n : ℝ) • ((m : ℝ) • copyDirection g c)) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∃ k : ℤ,
      (∀ j : ℤ, (copyWalk π c x).val.1 (j + k) =
        (copyWalk π c' (worldTransform π.U σ z x)).val.1 j + z) ∧
      ∀ t : ℝ, (copyWalk π c x).val.2 (t + k) = (copyWalk π c' (worldTransform π.U σ z x)).val.2 t +
          m
      := by
  let := worldMeasurableSpace π.U Λ
  filter_upwards [ae_copyWalk_covariance F hPF p hp hMoment hAtom hμ π c] with x hx
  obtain ⟨k, hk1, hk2⟩ := hx m z₁ hz
  have hc : c.translate z₁ = ⟨c'.isB, c'.shift + z, σ c'.label⟩ := by
    unfold RoadCopy.translate
    rw [hb, hs, hl]
  obtain ⟨R, hR1, hR2⟩ := copyWalk_worldShift π c' z (relabel π.U σ x)
  have h3 : copyWalk π (c.translate z₁) x = copyWalk π (c'.translate z) (relabel π.U σ x) := by
    rw [hc]
    rfl
  refine ⟨k, fun j => ?_, fun t => ?_⟩
  · rw [hk1 j, h3, hR2]
    unfold worldTransform
    rw [hR1]
    change R.val.1 j + (c'.shift + z) = R.val.1 j + c'.shift + z
    abel
  · rw [hk2 t, h3, hR2]
    unfold worldTransform
    rw [hR1]
    rfl

/-! ### The canonical vertex of a grid crossing in the transformed world -/

/-- The relabelling `(b, k) ↦ (b, k + Δ_b)` of the grid roads: `A`-roads move by `Δ₂`, `B`-roads by
`Δ₁`.
-/
def labelShift (Δ₁ Δ₂ : ℤ) (ℓ : Bool × ℤ) : Bool × ℤ := (ℓ.1, ℓ.2 + cond ℓ.1 Δ₁ Δ₂)

theorem labelShift_injective (Δ₁ Δ₂ : ℤ) : Function.Injective (labelShift Δ₁ Δ₂) := by
  rintro ⟨b, k⟩ ⟨b', k'⟩ h
  simp only [labelShift, Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  simp only [Prod.mk.injEq, true_and]
  omega

theorem toPlane_zsmul (k : ℤ) (w : ℤ × ℤ) : toPlane (k • w) = (k : ℝ) • toPlane w := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem copyNominal_gridRoad_false {b : ℤ × ℤ} (hb : toPlane b = (n : ℝ) • directionB g) (j : ℤ) (t
: ℝ) :
    copyNominal g n (gridRoad g n 0 (false, j)) t = t • directionA g + (j : ℝ) • directionB g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [gridRoad_false hb]
  simp only [copyNominal, copyDirection, Bool.cond_false, toPlane_zsmul, hb, smul_smul]
  rw [add_comm]
  congr 2
  field_simp

theorem copyNominal_gridRoad_true {a : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g) (i : ℤ) (t :
ℝ) :
    copyNominal g n (gridRoad g n 0 (true, i)) t = (i : ℝ) • directionA g + t • directionB g := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [gridRoad_true ha]
  simp only [copyNominal, copyDirection, Bool.cond_true, toPlane_zsmul, ha, smul_smul]
  congr 2
  field_simp

theorem copyParameterAt_gridRoad_false {b : ℤ × ℤ} (hb : toPlane b = (n : ℝ) • directionB g) (i j :
ℤ) :
    copyParameterAt g n (gridRoad g n 0 (false, j))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) = i := by
  have := CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) (gridRoad g n 0 (false, j)) (i :
  ℝ)
  rwa [copyNominal_gridRoad_false hb] at this

theorem copyParameterAt_gridRoad_true {a : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g) (i j :
ℤ) :
    copyParameterAt g n (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) = j := by
  have := CrossingVertexSpecAux.parameter_nominal (g := g) (n := n) (gridRoad g n 0 (true, i)) (j :
  ℝ)
  rwa [copyNominal_gridRoad_true ha] at this

/-- Almost surely the canonical vertex of the grid crossing `(i, j)` is the translate by
`z = (i - i') nA + (j - j') nB` of the canonical vertex of the crossing `(i',
  j')` in the transformed world. -/
theorem gridCrossingVertex_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (i j i' j' : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      gridCrossingVertex π i j x =
        (gridCrossingVertex π i' j'
          (worldTransform π.U (labelShift (i - i') (j - j')) ((i - i') • a + (j - j') • b) x)).map
          (· + ((i - i') • a + (j - j') • b)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hA := ae_comparison F hPF p hp hMoment hAtom hμ π (labelShift (i - i') (j - j'))
    (gridRoad g n 0 (false, j)) (gridRoad g n 0 (false, j')) ((i - i') • a + (j - j') • b)
    ((i - i') • a) (i - i') (by simp [gridRoad]) (by simp [labelShift, gridRoad])
    (by
      rw [gridRoad_false hb, gridRoad_false hb]
      ext <;> simp <;> ring)
    (by
      rw [gridRoad_false hb, toPlane_zsmul, ha, smul_comm]
      rfl)
  have hB := ae_comparison F hPF p hp hMoment hAtom hμ π (labelShift (i - i') (j - j'))
    (gridRoad g n 0 (true, i)) (gridRoad g n 0 (true, i')) ((i - i') • a + (j - j') • b)
    ((j - j') • b) (j - j') (by simp [gridRoad]) (by simp [labelShift, gridRoad])
    (by
      rw [gridRoad_true ha, gridRoad_true ha]
      ext <;> simp <;> ring)
    (by
      rw [gridRoad_true ha, toPlane_zsmul, hb, smul_comm]
      rfl)
  filter_upwards [hA, hB] with x hxA hxB
  obtain ⟨kA, hAv, hAt⟩ := hxA
  obtain ⟨kB, hBv, hBt⟩ := hxB
  unfold gridCrossingVertex
  refine crossing_vertex_transfer π _ _ _ _ _ _ x _ _ kA kB (i - i') (j - j') hAv hAt hBv hBt ?_ ?_
  · rw [copyParameterAt_gridRoad_false hb, copyParameterAt_gridRoad_false hb]
    push_cast
    ring
  · rw [copyParameterAt_gridRoad_true ha, copyParameterAt_gridRoad_true ha]
    push_cast
    ring

/-! ### The potential at a grid corner -/

/-- The real potential at the canonical vertex of the grid crossing `(i, j)` (`0` if there is none).
-/
noncomputable def cornerPotential (π : RoadPair P g n) (i j : ℤ) (x : World π.U (Bool × ℤ)) : ℝ :=
  ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0

/-- The potential at the canonical vertex of a grid crossing is covariant under the transformation
of the world.
-/
theorem cornerPotential_transform
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (hshift : ∀ (ω : Config) (v x : ℤ × ℤ),
      potential f.h n (ω ∘ ⇑(Bridge.edgeShift v)) x = potential f.h n ω (x + v))
    (π : RoadPair P g n) {a b : ℤ × ℤ}
    (ha : toPlane a = (n : ℝ) • directionA g) (hb : toPlane b = (n : ℝ) • directionB g)
    (i j i' j' : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      cornerPotential π i j x =
        cornerPotential π i' j'
          (worldTransform π.U (labelShift (i - i') (j - j')) ((i - i') • a + (j - j') • b) x) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  filter_upwards [gridCrossingVertex_transform F hPF p hp hMoment hAtom hμ π ha hb i j i' j']
    with x hx
  unfold cornerPotential
  rw [hx]
  generalize gridCrossingVertex π i' j'
    (worldTransform π.U (labelShift (i - i') (j - j')) ((i - i') • a + (j - j') • b) x) = w
  cases w with
  | none => simp only [Option.map_none, Option.getD_none]
  | some v =>
    simp only [Option.map_some, Option.getD_some]
    have : (worldTransform π.U (labelShift (i - i') (j - j')) ((i - i') • a + (j - j') • b) x).1 =
        x.1 ∘ ⇑(Bridge.edgeShift ((i - i') • a + (j - j') • b)) := rfl
    rw [this, hshift]

/-- The potential at the canonical vertex of a grid crossing is a measurable function of the world.
-/
theorem measurable_cornerPotential (π : RoadPair P g n) (i j : ℤ) :
    letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (cornerPotential π i j) := by
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hV : Measurable (fun x : World π.U (Bool × ℤ) =>
      crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
        ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x) :=
    measurable_to_countable' fun v => measurableSet_crossingVertex_eq π _ _ _ v
  have hsel := copyMeasurable_select hV
    (F := fun v x => ((v.map fun k => (potential f.h n x.1
        ((copyWalk π (gridRoad g n 0 (false, j)) x).val.1 k.1)).toReal).getD 0)) (fun v => by
      rcases v with _ | ⟨a, c⟩
      · exact measurable_const
      · simp only [Option.map_some, Option.getD_some]
        exact (copyMeasurable_potential f.h n measurable_fst
          (Roads.measurable_walkVertex (copyMeasurable_walk π _) measurable_const)).ennreal_toReal)
  have heq : cornerPotential π i j = fun x : World π.U (Bool × ℤ) =>
      (((crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
        ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x).map fun k => (potential f.h n x.1
          ((copyWalk π (gridRoad g n 0 (false, j)) x).val.1 k.1)).toReal).getD 0) := by
    funext x
    unfold cornerPotential gridCrossingVertex
    rw [Option.map_map]
    rfl
  rw [heq]
  exact hsel

/-! ### Integrability: the corner lies in a deterministic finite box -/

theorem walkPoint_intCast (p : ParametrizedWalk) (k : ℤ) : walkPoint p (k : ℝ) = toPlane (p.val.1 k)
:= by
  simp [walkPoint]

theorem norm_frame_copyDirection_le (g : RoadGeometry f) (c : RoadCopy Λ) :
    ‖g.frame (copyDirection g c)‖ ≤ 1 := by
  have hs0 := CommonPointExistsAux.s_pos' g
  have hs1 := CommonPointExistsAux.s_lt' g
  have key : ∀ y : Fin 2 → ℝ, |y 0| ≤ 1 → |y 1| ≤ 1 → ‖y‖ ≤ 1 := by
    intro y h0 h1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    fin_cases i
    · simpa using h0
    · simpa using h1
  unfold copyDirection
  cases c.isB
  · rw [Bool.cond_false, CommonPointExistsAux.frame_directionA]
    exact key _ (by simp) (by simp [abs_of_pos hs0]; linarith)
  · rw [Bool.cond_true, CommonPointExistsAux.frame_directionB]
    exact key _ (by simp [abs_of_pos hs0]; linarith) (by simp)

/-- A vertex of a tracked walk with clock near the nominal parameter is near the nominal point. -/
theorem vertex_near_nominal (c : RoadCopy Λ) (p : ParametrizedWalk) (o : Plane) (tA : ℝ)
    (ho : o = copyNominal g n c tA) (k : ℤ) (hclk : |p.val.2 k - tA| ≤ 6 * ((g.s : ℝ) / 1000))
    (htr : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - (1 / (n : ℝ)) • toPlane c.shift -
        p.val.2 u • copyDirection g c)‖ ≤ (g.s : ℝ) / 1000) :
    ‖g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 k) - o)‖ ≤ 7 * ((g.s : ℝ) / 1000) := by
  have hs0 := CommonPointExistsAux.s_pos' g
  have h1 := htr (k : ℝ)
  rw [walkPoint_intCast] at h1
  have hvec : (1 / (n : ℝ)) • toPlane (p.val.1 k) - o =
      ((1 / (n : ℝ)) • toPlane (p.val.1 k) - (1 / (n : ℝ)) • toPlane c.shift -
        p.val.2 k • copyDirection g c) + (p.val.2 k - tA) • copyDirection g c := by
    rw [ho]
    simp only [copyNominal]
    module
  rw [hvec, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(p.val.2 k - tA) • g.frame (copyDirection g c)‖ ≤ 6 * ((g.s : ℝ) / 1000) := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |p.val.2 k - tA| * ‖g.frame (copyDirection g c)‖ ≤ (6 * ((g.s : ℝ) / 1000)) * 1 :=
          mul_le_mul hclk (norm_frame_copyDirection_le g c) (norm_nonneg _) (by positivity)
      _ = 6 * ((g.s : ℝ) / 1000) := mul_one _
  linarith

theorem integrable_potential_toReal {P : Measure Config} [IsProbabilityMeasure P]
    (hpot : ∀ x : ℤ × ℤ, ∫⁻ ω, potential f.h n ω x ∂P < ∞) (U : PrivateField) (v : ℤ × ℤ) :
    letI := worldMeasurableSpace U Λ
    Integrable (fun x : World U Λ => (potential f.h n x.1 v).toReal) (worldLaw P U Λ) := by
  let := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  have : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have h1 : Integrable (fun ω : Config => (potential f.h n ω v).toReal) P :=
    integrable_toReal_of_lintegral_ne_top
      (copyMeasurable_potential f.h n (w := id) measurable_id (v := fun _ => v)
        measurable_const).aemeasurable (hpot v).ne
  have hfst : MeasurePreserving (Prod.fst : World U Λ → Config) (worldLaw P U Λ) P := by
    unfold worldLaw
    exact measurePreserving_fst
  exact hfst.integrable_comp_of_integrable h1

/-- The potential at a grid corner is integrable. -/
theorem integrable_cornerPotential {P : Measure Config} [IsProbabilityMeasure P]
    (hpot : ∀ x : ℤ × ℤ, ∫⁻ ω, potential f.h n ω x ∂P < ∞) (π : RoadPair P g n) (i j : ℤ)
    (hspec : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ kA kB : ℤ,
        crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
          ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x = some (kA, kB) ∧
        |(copyWalk π (gridRoad g n 0 (false, j)) x).val.2 kA -
          copyParameterAt g n (gridRoad g n 0 (false, j))
            ((i : ℝ) • directionA g + (j : ℝ) • directionB g)| ≤ 6 * ((g.s : ℝ) / 1000))
    (htrack : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ u : ℝ,
        ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n 0 (false, j)) x) u -
          (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, j)).shift -
          (copyWalk π (gridRoad g n 0 (false, j)) x).val.2 u •
            copyDirection g (gridRoad g n 0 (false, j)))‖ ≤ (g.s : ℝ) / 1000)
    (ho : ∃ t : ℝ, copyNominal g n (gridRoad g n 0 (false, j)) t =
      (i : ℝ) • directionA g + (j : ℝ) • directionB g) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Integrable (cornerPotential π i j) (worldLaw P π.U (Bool × ℤ)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  obtain ⟨t₀, ht₀⟩ := ho
  set o : Plane := (i : ℝ) • directionA g + (j : ℝ) • directionB g with ho_def
  have hfin := finite_ball g n o (7 * ((g.s : ℝ) / 1000))
  have hBint : Integrable (fun x : World π.U (Bool × ℤ) =>
      ∑ v ∈ hfin.toFinset, (potential f.h n x.1 v).toReal) (worldLaw P π.U (Bool × ℤ)) :=
    integrable_finsetSum _ fun v _ => integrable_potential_toReal hpot π.U v
  refine hBint.mono' (measurable_cornerPotential π i j).aestronglyMeasurable ?_
  filter_upwards [hspec, htrack] with x hx htr
  obtain ⟨kA, kB, hcv, hclk⟩ := hx
  have hP : cornerPotential π i j x =
      (potential f.h n x.1 ((copyWalk π (gridRoad g n 0 (false, j)) x).val.1 kA)).toReal := by
    unfold cornerPotential gridCrossingVertex
    rw [hcv]
    rfl
  have hpar : copyParameterAt g n (gridRoad g n 0 (false, j)) o = t₀ := by
    rw [← ht₀]
    exact CrossingVertexSpecAux.parameter_nominal _ t₀
  rw [hpar] at hclk
  have hmem : (copyWalk π (gridRoad g n 0 (false, j)) x).val.1 kA ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact vertex_near_nominal _ _ o t₀ ht₀.symm kA hclk htr
  rw [Real.norm_eq_abs, hP, abs_of_nonneg ENNReal.toReal_nonneg]
  exact Finset.single_le_sum (f := fun v => (potential f.h n x.1 v).toReal)
    (fun v _ => ENNReal.toReal_nonneg) hmem

/-! ### Assembly -/

/-- The mean potential at a grid crossing is finite and independent of the crossing. -/
theorem gridCorner_potential_mean_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      (∀ i j : ℤ, Integrable
        (fun x => ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0)
        (worldLaw P π.U (Bool × ℤ))) ∧
      ∀ i j i' j' : ℤ,
        ∫ x, ((gridCrossingVertex π i' j' x).map fun v => (potential f.h n x.1 v).toReal).getD 0
            ∂(worldLaw P π.U (Bool × ℤ)) =
          ∫ x, ((gridCrossingVertex π i j x).map fun v => (potential f.h n x.1 v).toReal).getD 0
            ∂(worldLaw P π.U (Bool × ℤ)) := by
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hq⟩ := exists_lattice_period g
  refine ⟨q, N, fun n hqn hNn π => ?_⟩
  obtain ⟨a, b, ha, hb⟩ := hq n hqn
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  obtain ⟨hpot, hshift, -⟩ := potential_integrable P F hPF p hp hMoment hAtom μ hμ f n
  have hint : ∀ i j : ℤ, Integrable (cornerPotential π i j) (worldLaw P π.U (Bool × ℤ)) := by
    intro i j
    have hspec := hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
      ((i : ℝ) • directionA g + (j : ℝ) • directionB g) (by simp [gridRoad]) (by simp [gridRoad])
      ⟨i, by rw [copyNominal_gridRoad_false hb]⟩ ⟨j, by rw [copyNominal_gridRoad_true ha]⟩
    refine integrable_cornerPotential hpot π i j ?_
      (copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 (false, j)))
      ⟨i, by rw [copyNominal_gridRoad_false hb]⟩
    filter_upwards [hspec] with x hx
    obtain ⟨kA, kB, hcv, -, hA, -⟩ := hx
    exact ⟨kA, kB, hcv, hA⟩
  refine ⟨hint, fun i j i' j' => ?_⟩
  have hΦ := measurePreserving_worldTransform P F hPF π.U
    (labelShift_injective (i - i') (j - j')) ((i - i') • a + (j - j') • b)
  have hae := cornerPotential_transform F hPF p hp hMoment hAtom hμ hshift π ha hb i j i' j'
  have hmap := integral_map (μ := worldLaw P π.U (Bool × ℤ)) hΦ.measurable.aemeasurable
    (φ := worldTransform π.U (labelShift (i - i') (j - j')) ((i - i') • a + (j - j') • b))
    (f := cornerPotential π i' j') (measurable_cornerPotential π i' j').aestronglyMeasurable
  rw [hΦ.map_eq] at hmap
  change ∫ x, cornerPotential π i' j' x ∂(worldLaw P π.U (Bool × ℤ)) =
    ∫ x, cornerPotential π i j x ∂(worldLaw P π.U (Bool × ℤ))
  rw [hmap]
  exact (integral_congr_ae hae).symm

end AhlbergHoffman.Strict.Improvement.GridCornerPotentialMeanAux
