/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessIntegrableAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWalkTracking
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec

/-!
# Helpers for `boxExcess_integrable`: the corners lie in the box

Source: Part V, Section 7.1. The two corners of the box are canonical crossings of the roads along
the bottom and the
right side of the box; these roads track their nominal lines, so both corners are vertices of the
box
(`BoxExcessGePotentialAux.A_road_in_box`, `B_road_in_box`). Only finitely many lattice points lie in
the box, so the
tilted displacement `tilt n * h (q - p)` of the corners is bounded by a constant. The restricted
passage time between
any two vertices is integrable (`integrable_restrictedPassage_toReal`). Hence the box excess is
dominated, almost
surely, by the finite sum over pairs of vertices of the box of the integrable functions
`T(a, b) + |tilt n * h (b - a)|`.

* `corners_mem_box`: pathwise, from the existence of the two canonical crossings and the tracking of
two roads.
* `boxExcess_integrable_aux`: the statement of `boxExcess_integrable`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (CrossingData boxVertices
  A_road_in_box B_road_in_box
  copyParameterAt_A_eq copyParameterAt_B_eq abs_corner_sub abs_corner_add exists_den
    toPlane_shift_A toPlane_shift_B
  exists_nominal_A exists_nominal_B measurePreserving_fst_worldLaw)

namespace AhlbergHoffman.Strict.Improvement.BoxExcessIntegrableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- Pathwise, both corners of the box exist and are vertices of the box, if the two canonical
crossings exist and the
two roads along the bottom and the right of the box track their lines. -/
theorem corners_mem_box
    (hexA : ∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB g))
    (hexB : ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g))
    (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (x : World π.U (Bool × ℤ))
    (htA : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
        walkPoint (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))).shift -
        (copyWalk π (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))) x).val.2 u •
          copyDirection g (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))))‖ ≤ (g.s : ℝ) / 1000)
    (htB : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) •
        walkPoint (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))).shift -
        (copyWalk π (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))) x).val.2 u •
          copyDirection g (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ))))‖ ≤ (g.s : ℝ) / 1000)
    {a₁ b₁ a₃ b₃ : ℤ}
    (h00 : CrossingData π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)) x a₁ b₁)
    (h11 : CrossingData π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)) x a₃ b₃) :
    ∃ pv qv : ℤ × ℤ, southWestCorner π S z x = some pv ∧ northEastCorner π S z x = some qv ∧
      pv ∈ boxVertices g n S z ∧ qv ∈ boxVertices g n S z := by
  obtain ⟨c00, -, k00, -⟩ := h00
  obtain ⟨c11, e11, -, l11⟩ := h11
  set m : ℕ := S / 2 with hm
  have hpar0 := copyParameterAt_A_eq g n (z.1 - (m : ℤ)) (z.2 - (m : ℤ)) (hexA _)
  have hpar3 := copyParameterAt_B_eq g n (z.1 + (m : ℤ)) (z.2 + (m : ℤ)) (hexB _)
  rw [hpar0] at k00
  rw [hpar3] at l11
  refine ⟨(copyWalk π (gridRoad g n 0 (false, z.2 - (m : ℤ))) x).val.1 a₁,
    (copyWalk π (gridRoad g n 0 (false, z.2 + (m : ℤ))) x).val.1 a₃, ?_, ?_, ?_, ?_⟩
  · simp only [southWestCorner, gridCrossingVertex, ← hm, c00, Option.map_some]
  · simp only [northEastCorner, gridCrossingVertex, ← hm, c11, Option.map_some]
  · exact A_road_in_box π x S z (z.1 - (m : ℤ)) (z.1 - (m : ℤ)) (z.2 - (m : ℤ)) (hexA _) htA le_rfl
      (abs_corner_sub _ _) (abs_corner_sub _ _) (abs_corner_sub _ _) k00 k00 a₁ (Or.inl ⟨le_rfl,
      le_rfl⟩)
  · rw [← e11]
    exact B_road_in_box π x S z (z.1 + (m : ℤ)) (z.2 + (m : ℤ)) (z.2 + (m : ℤ)) (hexB _) htB le_rfl
      (abs_corner_add _ _) (abs_corner_add _ _) (abs_corner_add _ _) l11 l11 b₃ (Or.inl ⟨le_rfl,
      le_rfl⟩)

/-- The statement of `boxExcess_integrable`. -/
theorem boxExcess_integrable_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n, ∀ (S : ℕ) (z : ℤ × ℤ),
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      Measurable (boxExcess π S z) ∧ Integrable (boxExcess π S z) (worldLaw P π.U (Bool × ℤ)) := by
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  obtain ⟨q, hq⟩ := exists_den g
  refine ⟨q, N, fun n hqn hNn π S z => ?_⟩
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  refine ⟨measurable_boxExcess π S z, ?_⟩
  have hexA : ∀ j : ℤ, toPlane (gridRoad g n 0 (false, j)).shift = (n : ℝ) • ((j : ℝ) • directionB
  g) :=
    fun j => toPlane_shift_A g n j fun k => (hq n hqn j k).2
  have hexB : ∀ i : ℤ, toPlane (gridRoad g n 0 (true, i)).shift = (n : ℝ) • ((i : ℝ) • directionA g)
  :=
    fun i => toPlane_shift_B g n i fun k => (hq n hqn i k).1
  have hcross : ∀ i j : ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∃ a b : ℤ, CrossingData π i j x a b :=
  by
    intro i j
    exact hN n hNn π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i)) _ (by simp [gridRoad])
      (by simp [gridRoad]) (exists_nominal_A g n i j (hexA j)) (exists_nominal_B g n i j (hexB i))
  have hprob : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) := by
    let _ := π.U.sampleMeasurable
    have : ∀ i, IsProbabilityMeasure (π.U.law i) := π.U.probability
    unfold worldLaw
    infer_instance
  have hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F := MI.integrable_weight_of_moment hp hMoment
  set E : Set Edge := boxEdges g n S z with hE
  set Vf : Finset (ℤ × ℤ) := (boxVertices_finite g n S z).toFinset with hVf
  let G : World π.U (Bool × ℤ) → ℝ := fun y => ∑ a ∈ Vf, ∑ b ∈ Vf,
    ((restrictedPassage y.1 E a b).toReal + |tilt n * f.h (toPlane b - toPlane a)|)
  have hG : Integrable G (worldLaw P π.U (Bool × ℤ)) := by
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    have h1 := integrable_restrictedPassage_toReal hPF hF E a b
    have h2 : Integrable (fun y : World π.U (Bool × ℤ) => (restrictedPassage y.1 E a b).toReal)
        (worldLaw P π.U (Bool × ℤ)) :=
      (measurePreserving_fst_worldLaw (g := g) (Λ := Bool × ℤ) π).integrable_comp_of_integrable h1
    exact h2.add (integrable_const _)
  refine hG.mono' (measurable_boxExcess π S z).aestronglyMeasurable ?_
  filter_upwards [hcross (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) : ℤ)),
    hcross (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (gridRoad g n 0 (false, z.2 - ((S / 2 : ℕ) : ℤ))),
    copyWalk_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
      (gridRoad g n 0 (true, z.1 + ((S / 2 : ℕ) : ℤ)))] with x h00 h11 htA htB
  obtain ⟨a₁, b₁, h00⟩ := h00
  obtain ⟨a₃, b₃, h11⟩ := h11
  obtain ⟨pv, qv, hSW, hNE, hpv, hqv⟩ := corners_mem_box hexA hexB π S z x htA htB h00 h11
  have hbox : boxExcess π S z x =
      (restrictedPassage x.1 E pv qv).toReal - tilt n * f.h (toPlane qv - toPlane pv) := by
    simp only [boxExcess, hSW, hNE, hE]
  rw [hbox, Real.norm_eq_abs]
  have hle : |(restrictedPassage x.1 E pv qv).toReal - tilt n * f.h (toPlane qv - toPlane pv)| ≤
      (restrictedPassage x.1 E pv qv).toReal + |tilt n * f.h (toPlane qv - toPlane pv)| :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg ENNReal.toReal_nonneg])
  refine hle.trans ?_
  have hnn : ∀ a b : ℤ × ℤ, 0 ≤ (restrictedPassage x.1 E a b).toReal +
      |tilt n * f.h (toPlane b - toPlane a)| := fun a b =>
    add_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  have hpv' : pv ∈ Vf := (boxVertices_finite g n S z).mem_toFinset.2 hpv
  have hqv' : qv ∈ Vf := (boxVertices_finite g n S z).mem_toFinset.2 hqv
  calc (restrictedPassage x.1 E pv qv).toReal + |tilt n * f.h (toPlane qv - toPlane pv)|
      ≤ ∑ b ∈ Vf, ((restrictedPassage x.1 E pv b).toReal + |tilt n * f.h (toPlane b - toPlane pv)|)
      :=
        Finset.single_le_sum (f := fun b => (restrictedPassage x.1 E pv b).toReal +
          |tilt n * f.h (toPlane b - toPlane pv)|) (fun b _ => hnn pv b) hqv'
    _ ≤ G x := Finset.single_le_sum (f := fun a => ∑ b ∈ Vf,
          ((restrictedPassage x.1 E a b).toReal + |tilt n * f.h (toPlane b - toPlane a)|))
        (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) hpv'

end AhlbergHoffman.Strict.Improvement.BoxExcessIntegrableAux
