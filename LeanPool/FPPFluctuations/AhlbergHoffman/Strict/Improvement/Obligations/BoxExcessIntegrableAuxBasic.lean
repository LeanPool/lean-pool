/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessGePotentialAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridJourneyMeasurableAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMeanAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.MI.Shape.Means

/-!
# Measurability and integrability helpers for `boxExcess_integrable`

Source: Part V, Section 7.1 ("The boundary walk has integrable cost ... The box minimum is attained
by a simple path ...
These bounds and the finite word list give integrability and measurability").

* `measurable_restrictedPassage`: the restricted passage time between two fixed vertices is a
measurable function of the
  configuration (a countable infimum of measurable walk costs).
* `integrable_restrictedPassage_toReal`: it is integrable for i.i.d. weights with a finite mean,
since it is at most the
  cost of one fixed walk, which is a finite sum of weights, or it is infinite for every
  configuration and its real value
  is `0`.
* `boxVertices_finite`: only finitely many lattice points lie in the box.
* `measurable_boxExcess`: the box excess is a measurable function of the world, with no hypothesis
on the pair.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B
  s_lt' s_pos'
  frame_apply_zero frame_apply_one)

namespace AhlbergHoffman.Strict.Improvement.BoxExcessIntegrableAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Restricted passage times -/

private instance countableGridWalk (a b : ℤ × ℤ) : Countable (grid.Walk a b) :=
  SimpleGraph.Walk.support_injective.countable

/-- The restricted passage time between two fixed vertices is a measurable function of the
configuration.
-/
theorem measurable_restrictedPassage (E : Set Edge) (a b : ℤ × ℤ) :
    Measurable (fun ω : Config => restrictedPassage ω E a b) := by
  unfold restrictedPassage
  refine Measurable.iInf fun γ => ?_
  exact Measurable.iInf_Prop _ (Shape.measurable_walkCost γ).coe_nnreal_ennreal

omit [IsProbabilityMeasure P] in
/-- Edge weights are integrable if the one-edge law has a finite mean. -/
theorem integrable_weight {F : Measure ℝ≥0} (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (e : Edge) :
    Integrable (fun ω : Config => ((ω e : ℝ≥0) : ℝ)) P :=
  (hPF.2 e).integrable_comp hF

omit [IsProbabilityMeasure P] in
/-- The cost of a fixed walk is integrable if the weights are. -/
theorem integrable_walkCost (hw : ∀ e : Edge, Integrable (fun ω : Config => ((ω e : ℝ≥0) : ℝ)) P)
    {u v : ℤ × ℤ} (γ : grid.Walk u v) : Integrable (fun ω : Config => (walkCost ω γ : ℝ)) P := by
  induction γ with
  | nil =>
    simp only [Shape.walkCost_nil, NNReal.coe_zero]
    exact integrable_zero _ _ _
  | cons h p ih =>
    simp only [Shape.walkCost_cons, NNReal.coe_add]
    exact (hw _).add ih

omit [IsProbabilityMeasure P] in
/-- The real value of the restricted passage time between two fixed vertices is integrable. -/
theorem integrable_restrictedPassage_toReal {F : Measure ℝ≥0} (hPF : IsIIDWeights P F)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (E : Set Edge) (a b : ℤ × ℤ) :
    Integrable (fun ω : Config => (restrictedPassage ω E a b).toReal) P := by
  by_cases hex : ∃ γ : grid.Walk a b, ∀ d ∈ γ.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E
  · obtain ⟨γ, hγ⟩ := hex
    refine Integrable.mono' (integrable_walkCost (integrable_weight hPF hF) γ)
      (measurable_restrictedPassage E a b).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top (restrictedPassage_le_walkCost (ω := ω) γ hγ)
    simpa using h
  · have htop : ∀ ω : Config, restrictedPassage ω E a b = ⊤ := fun ω => by
      unfold restrictedPassage
      exact iInf_eq_top.2 fun γ => iInf_eq_top.2 fun h => (hex ⟨γ, h⟩).elim
    simp only [htop, ENNReal.toReal_top]
    exact integrable_zero _ _ _

/-! ### The box -/

/-- Only finitely many lattice points lie in the box. -/
theorem boxVertices_finite (g : RoadGeometry f) (n : ℕ+) (S : ℕ) (z : ℤ × ℤ) :
    (BoxExcessGePotentialAux.boxVertices g n S z).Finite := by
  set R : ℝ := ((S / 2 : ℕ) : ℝ) + 2 with hR
  have hR0 : 0 ≤ R := by positivity
  set o : Plane := (z.1 : ℝ) • directionA g + (z.2 : ℝ) • directionB g with ho
  refine (GridCornerPotentialMeanAux.finite_ball g n o (2 * R)).subset ?_
  intro v hv
  change ‖g.frame ((1 / (n : ℝ)) • toPlane v - o)‖ ≤ 2 * R
  have hab : ∀ i : Fin 2, |abCoord g ((1 / (n : ℝ)) • toPlane v - o) i| ≤ R := by
    intro i
    have h2 : abCoord g o i = cellCoord z i := by
      rw [ho, BoxExcessGePotentialAux.coord_add, coord_smul, coord_smul, coord_A, coord_B]
      fin_cases i <;> simp [cellCoord]
    rw [coord_sub, h2]
    exact hv i
  have hs0 := s_pos' g
  have hs1 := s_lt' g
  have h0 := abs_le.1 (hab 0)
  have h1 := abs_le.1 (hab 1)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [frame_apply_zero]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hs0.le, mul_le_mul_of_nonneg_left
      h1.2 hs0.le]
  · simp only [Fin.mk_one]
    rw [frame_apply_one]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h0.1 hs0.le, mul_le_mul_of_nonneg_left
      h0.2 hs0.le]

/-! ### Measurability of the box excess -/

/-- The value of the box excess once the two corners are fixed (`0` if one is missing). -/
noncomputable def boxValue (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) :
    Option (ℤ × ℤ) × Option (ℤ × ℤ) → World π.U (Bool × ℤ) → ℝ
  | (some p, some q), x =>
      (restrictedPassage x.1 (boxEdges g n S z) p q).toReal - tilt n * f.h (toPlane q - toPlane p)
  | _, _ => 0

theorem boxExcess_eq_boxValue (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) (x : World π.U (Bool × ℤ)) :
    boxExcess π S z x = boxValue π S z (southWestCorner π S z x, northEastCorner π S z x) x := by
  unfold boxExcess
  rcases southWestCorner π S z x with _ | p <;> rcases northEastCorner π S z x with _ | q <;> rfl

/-- The corner of a grid crossing is a measurable function of the world. -/
theorem measurable_gridCrossingVertex (π : RoadPair P g n) (i j : ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    letI : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
    Measurable (gridCrossingVertex π i j) := by
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hV : Measurable (fun x : World π.U (Bool × ℤ) =>
      crossingVertex π (gridRoad g n 0 (false, j)) (gridRoad g n 0 (true, i))
        ((i : ℝ) • directionA g + (j : ℝ) • directionB g) x) :=
    measurable_to_countable' fun v => measurableSet_crossingVertex_eq π _ _ _ v
  have hRA := copyMeasurable_walk π (gridRoad g n 0 (false, j))
  have hsel := copyMeasurable_select hV
    (F := fun (b : Option (ℤ × ℤ)) (x : World π.U (Bool × ℤ)) =>
      b.map fun k => (copyWalk π (gridRoad g n 0 (false, j)) x).val.1 k.1) (fun b => by
      rcases b with _ | k
      · exact measurable_const
      · exact (measurable_of_countable (Option.some : ℤ × ℤ → Option (ℤ × ℤ))).comp
          (Roads.measurable_walkVertex hRA (measurable_const (a := k.1))))
  exact hsel

/-- The box excess is a measurable function of the world, with no hypothesis on the pair. -/
theorem measurable_boxExcess (π : RoadPair P g n) (S : ℕ) (z : ℤ × ℤ) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    Measurable (boxExcess π S z) := by
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  let _ : MeasurableSpace (Option (ℤ × ℤ)) := ⊤
  have _ : MeasurableSingletonClass (Option (ℤ × ℤ)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hk := (measurable_gridCrossingVertex π (z.1 - ((S / 2 : ℕ) : ℤ)) (z.2 - ((S / 2 : ℕ) :
    ℤ))).prodMk
    (measurable_gridCrossingVertex π (z.1 + ((S / 2 : ℕ) : ℤ)) (z.2 + ((S / 2 : ℕ) : ℤ)))
  have hsel := copyMeasurable_select hk (F := fun b x => boxValue π S z b x) (fun b => by
    rcases b with ⟨_ | p, _ | q⟩ <;> simp only [boxValue] <;>
      first
      | exact measurable_const
      | exact ((measurable_restrictedPassage (boxEdges g n S z) p q).comp
          measurable_fst).ennreal_toReal.sub measurable_const)
  have heq : boxExcess π S z = fun x => boxValue π S z (southWestCorner π S z x, northEastCorner π
    S z x) x :=
    funext fun x => boxExcess_eq_boxValue π S z x
  rw [heq]
  exact hsel

end AhlbergHoffman.Strict.Improvement.BoxExcessIntegrableAux
