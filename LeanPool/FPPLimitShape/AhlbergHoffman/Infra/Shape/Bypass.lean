/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Cylinder
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.AssumptionA1
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Four edge-disjoint walks between neighbours

Between `0` and `(1, 0)` there are four edge-disjoint walks: the edge itself, two walks of three
edges (above and below) and one walk of nine edges around the others (`hBypass`); similarly
between `0` and `(0, 1)` (`vBypass`). All their vertices lie in the rows `-1, …, 2`.

The cheapest of the four costs, `minCost4`, bounds the passage time between the neighbours. For
i.i.d. weights it exceeds `s` only if each of the four independent walk costs does, so
`P(minCost4 > s) ≤ 9⁴ P(Y > s / 9)` with `Y` the minimum of the four weights at a vertex, and
`E (minCost4)² ≤ 9⁶ E Y²` (`lintegral_sq_minCost4_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### Explicit walks -/

/-- Adjacency in the grid, as a decidable condition on the coordinates. -/
def IsStep (x y : ℤ × ℤ) : Prop :=
  (y.1 - x.1 = 1 ∧ y.2 = x.2) ∨ (y.1 - x.1 = -1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 - x.2 = 1) ∨
    (y.1 = x.1 ∧ y.2 - x.2 = -1)

instance (x y : ℤ × ℤ) : Decidable (IsStep x y) := by
  unfold IsStep
  infer_instance

theorem grid_adj_iff {x y : ℤ × ℤ} : grid.Adj x y ↔ IsStep x y := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  simp only [grid, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, Prod.mk_add_mk, IsStep]
  omega

theorem adj {x y : ℤ × ℤ} (h : IsStep x y := by decide) : grid.Adj x y :=
  grid_adj_iff.2 h

/-- Four edge-disjoint walks from `0` to `(1, 0)`. -/
def hBypass : Fin 4 → grid.Walk (0 : ℤ × ℤ) (1, 0) :=
  ![.cons (adj (x := (0, 0)) (y := (1, 0))) .nil,
    .cons (adj (x := (0, 0)) (y := (0, 1))) <| .cons (adj (y := (1, 1))) <|
      .cons (adj (y := (1, 0))) .nil,
    .cons (adj (x := (0, 0)) (y := (0, -1))) <| .cons (adj (y := (1, -1))) <|
      .cons (adj (y := (1, 0))) .nil,
    .cons (adj (x := (0, 0)) (y := (-1, 0))) <| .cons (adj (y := (-1, 1))) <|
      .cons (adj (y := (-1, 2))) <| .cons (adj (y := (0, 2))) <| .cons (adj (y := (1, 2))) <|
      .cons (adj (y := (2, 2))) <| .cons (adj (y := (2, 1))) <| .cons (adj (y := (2, 0))) <|
      .cons (adj (y := (1, 0))) .nil]

/-- Four edge-disjoint walks from `0` to `(0, 1)`. -/
def vBypass : Fin 4 → grid.Walk (0 : ℤ × ℤ) (0, 1) :=
  ![.cons (adj (x := (0, 0)) (y := (0, 1))) .nil,
    .cons (adj (x := (0, 0)) (y := (1, 0))) <| .cons (adj (y := (1, 1))) <|
      .cons (adj (y := (0, 1))) .nil,
    .cons (adj (x := (0, 0)) (y := (-1, 0))) <| .cons (adj (y := (-1, 1))) <|
      .cons (adj (y := (0, 1))) .nil,
    .cons (adj (x := (0, 0)) (y := (0, -1))) <| .cons (adj (y := (1, -1))) <|
      .cons (adj (y := (2, -1))) <| .cons (adj (y := (2, 0))) <| .cons (adj (y := (2, 1))) <|
      .cons (adj (y := (2, 2))) <| .cons (adj (y := (1, 2))) <| .cons (adj (y := (0, 2))) <|
      .cons (adj (y := (0, 1))) .nil]

theorem length_hBypass_le (i : Fin 4) : (hBypass i).length ≤ 9 := by
  revert i
  decide

theorem length_vBypass_le (i : Fin 4) : (vBypass i).length ≤ 9 := by
  revert i
  decide

theorem disjoint_walkEdgeSet_of_edges {u v u' v' : ℤ × ℤ} {p : grid.Walk u v}
    {q : grid.Walk u' v'} (h : ∀ s ∈ p.edges, s ∉ q.edges) :
    Disjoint (walkEdgeSet p) (walkEdgeSet q) :=
  Set.disjoint_left.2 fun e hp hq ↦ h e.val hp hq

theorem disjoint_hBypass {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (walkEdgeSet (hBypass i)) (walkEdgeSet (hBypass j)) := by
  refine disjoint_walkEdgeSet_of_edges ?_
  revert i j
  decide

theorem disjoint_vBypass {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (walkEdgeSet (vBypass i)) (walkEdgeSet (vBypass j)) := by
  refine disjoint_walkEdgeSet_of_edges ?_
  revert i j
  decide

theorem walkEdgeSet_hBypass_subset (i : Fin 4) : walkEdgeSet (hBypass i) ⊆ rowStrip 0 :=
  walkEdgeSet_subset_rowStrip _ (by revert i; decide)

theorem walkEdgeSet_vBypass_subset (i : Fin 4) : walkEdgeSet (vBypass i) ⊆ rowStrip 0 :=
  walkEdgeSet_subset_rowStrip _ (by revert i; decide)

/-! ### The cheapest of four walks -/

section MinCost

variable {u v : ℤ × ℤ}

/-- The cost of the cheapest of four walks. -/
def minCost4 (p : Fin 4 → grid.Walk u v) (ω : Config) : ℝ≥0 :=
  min (min (walkCost ω (p 0)) (walkCost ω (p 1))) (min (walkCost ω (p 2)) (walkCost ω (p 3)))

theorem lt_minCost4_iff (p : Fin 4 → grid.Walk u v) (ω : Config) (s : ℝ≥0) :
    s < minCost4 p ω ↔ ∀ i, s < walkCost ω (p i) := by
  simp only [minCost4, lt_min_iff]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2, h3⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2, h 3⟩

theorem passageTime_le_minCost4 (p : Fin 4 → grid.Walk u v) (ω : Config) :
    passageTime ω u v ≤ minCost4 p ω :=
  le_min (le_min (passageTime_le_walkCost ω _) (passageTime_le_walkCost ω _))
    (le_min (passageTime_le_walkCost ω _) (passageTime_le_walkCost ω _))

theorem measurable_minCost4 (p : Fin 4 → grid.Walk u v) : Measurable (minCost4 p) :=
  ((measurable_walkCost _).min (measurable_walkCost _)).min
    ((measurable_walkCost _).min (measurable_walkCost _))

theorem dependsOn_minCost4 (p : Fin 4 → grid.Walk u v) :
    DependsOn (minCost4 p) (⋃ i, walkEdgeSet (p i)) := by
  intro ω ω' h
  have h' : ∀ i, walkCost ω (p i) = walkCost ω' (p i) := fun i ↦
    dependsOn_walkCost (p i) fun e he ↦ h e (Set.mem_iUnion.2 ⟨i, he⟩)
  simp only [minCost4, h']

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- **Tail of the cheapest of four edge-disjoint walks.** -/
theorem measure_lt_minCost4_le [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (p : Fin 4 → grid.Walk u v)
    (hdisj : ∀ i j, i ≠ j → Disjoint (walkEdgeSet (p i)) (walkEdgeSet (p j))) {L : ℕ}
    (hL : 0 < L) (hlen : ∀ i, (p i).length ≤ L) (s : ℝ≥0) :
    P {ω | s < minCost4 p ω} ≤ ((L : ℝ≥0∞) * F (Ioi (s / L))) ^ 4 := by
  have hset : {ω | s < minCost4 p ω} = ⋂ i ∈ (Finset.univ : Finset (Fin 4)),
      {ω | s < walkCost ω (p i)} := by
    ext ω
    simp [lt_minCost4_iff]
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      MeasurableSet[cylinderEvents (walkEdgeSet (p i))] {ω | s < walkCost ω (p i)} :=
    fun i _ ↦ measurableSet_cylinderEvents_of_dependsOn
      (measurableSet_lt measurable_const (measurable_walkCost _))
      fun ω ω' h ↦ by simp only [Set.mem_ofPred_eq, dependsOn_walkCost (p i) h]
  rw [hset, measure_biInter_eq_prod hP _ (fun i _ j _ hij ↦ hdisj i j hij) hmeas]
  have hL' : (0 : ℝ≥0) < L := by exact_mod_cast hL
  calc ∏ i ∈ (Finset.univ : Finset (Fin 4)), P {ω | s < walkCost ω (p i)}
      ≤ ∏ _i ∈ (Finset.univ : Finset (Fin 4)), (L : ℝ≥0∞) * F (Ioi (s / L)) := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        have hsub : {ω | s < walkCost ω (p i)} ⊆
            {ω | ((p i).length : ℝ≥0) * (s / L) < walkCost ω (p i)} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq] at hω ⊢
          refine lt_of_le_of_lt ?_ hω
          rw [mul_div_assoc', div_le_iff₀ hL', mul_comm s]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen i) (by positivity)
        refine (measure_mono hsub).trans ((measure_lt_walkCost_le hP _ _).trans ?_)
        gcongr
        exact_mod_cast hlen i
    _ = ((L : ℝ≥0∞) * F (Ioi (s / L))) ^ 4 := by simp

end MinCost

/-! ### The minimum of the four weights at the origin -/

/-- The minimum of the weights of the four edges at the origin (the variable of A1). -/
def minEdge (ω : Config) : ℝ≥0 :=
  min (min (ω (hEdge 0)) (ω (vEdge 0))) (min (ω (hEdge (-1, 0))) (ω (vEdge (0, -1))))

/-- The four edges at the origin. -/
def originEdges : Fin 4 → Edge := ![hEdge 0, vEdge 0, hEdge (-1, 0), vEdge (0, -1)]

theorem originEdges_injective : Function.Injective originEdges := by
  intro i j
  revert i j
  decide

theorem measurable_minEdge : Measurable minEdge := by
  unfold minEdge
  fun_prop

variable {P : Measure Config} {F : Measure ℝ≥0}

theorem measure_lt_minEdge [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (t : ℝ≥0) :
    P {ω | t < minEdge ω} = F (Ioi t) ^ 4 := by
  have hset : {ω | t < minEdge ω} = ⋂ i ∈ (Finset.univ : Finset (Fin 4)),
      {ω : Config | t < ω (originEdges i)} := by
    ext ω
    simp only [minEdge, Set.mem_ofPred_eq, lt_min_iff, Finset.mem_univ, Set.iInter_true,
      Set.mem_iInter, originEdges]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩ i
      fin_cases i <;> assumption
    · intro h
      exact ⟨⟨h 0, h 1⟩, h 2, h 3⟩
  have hdisj : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint
      fun i ↦ ({originEdges i} : Set Edge) := by
    intro i _ j _ hij
    exact Set.disjoint_singleton.2 fun h ↦ hij (originEdges_injective h)
  rw [hset, measure_biInter_eq_prod hP _ hdisj fun i _ ↦
    measurableSet_cylinderEvents_of_dependsOn (measurableSet_lt measurable_const
      (measurable_pi_apply _)) fun ω ω' h ↦ by
        simp only [Set.mem_ofPred_eq, h _ (Set.mem_singleton _)]]
  simp [measure_lt_apply hP]

/-- `P(minCost4 > s) ≤ 9⁴ P(9 Y > s)` for four edge-disjoint walks of at most nine edges. -/
theorem measure_lt_minCost4_le_minEdge [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {u v : ℤ × ℤ} (p : Fin 4 → grid.Walk u v)
    (hdisj : ∀ i j, i ≠ j → Disjoint (walkEdgeSet (p i)) (walkEdgeSet (p j)))
    (hlen : ∀ i, (p i).length ≤ 9) (s : ℝ≥0) :
    P {ω | s < minCost4 p ω} ≤ 9 ^ 4 * P {ω | s < 9 * minEdge ω} := by
  refine (measure_lt_minCost4_le hP p hdisj (by norm_num) hlen s).trans_eq ?_
  have h9 : {ω : Config | s < 9 * minEdge ω} = {ω | s / 9 < minEdge ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ (by norm_num), mul_comm]
  rw [h9, measure_lt_minEdge hP, mul_pow]
  norm_num

/-- **Layer cake comparison**: a tail bound `P(f > s) ≤ C P(g > s)` gives
`E f² ≤ C E g²`. -/
theorem lintegral_sq_le_of_measure_lt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ s : ℝ≥0, μ {ω | s < f ω} ≤ C * μ {ω | s < g ω}) :
    ∫⁻ ω, (f ω : ℝ≥0∞) ^ 2 ∂μ ≤ C * ∫⁻ ω, (g ω : ℝ≥0∞) ^ 2 ∂μ := by
  have key : ∀ k : Ω → ℝ≥0, Measurable k → ∫⁻ ω, (k ω : ℝ≥0∞) ^ 2 ∂μ =
      ∫⁻ t in Ioi 0, μ {ω | Real.toNNReal (√t) < k ω} := by
    intro k hk
    have hlc := lintegral_eq_lintegral_meas_lt μ (f := fun ω ↦ (k ω : ℝ) ^ 2)
      (ae_of_all _ fun _ ↦ by positivity) (hk.coe_nnreal_real.pow_const 2).aemeasurable
    have hfun : (fun ω ↦ (k ω : ℝ≥0∞) ^ 2) = fun ω ↦ ENNReal.ofReal ((k ω : ℝ) ^ 2) := by
      funext ω
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hfun, hlc]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (Real.sqrt_nonneg t),
      Real.sqrt_lt (le_of_lt ht) (NNReal.coe_nonneg _)]
  rw [key f hf, key g hg, ← lintegral_const_mul' _ _ hC]
  exact lintegral_mono fun t ↦ h _

/-- **Second moment of the cheapest of four edge-disjoint walks**: `E (minCost4)² ≤ 9⁶ E Y²`. -/
theorem lintegral_sq_minCost4_le [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {u v : ℤ × ℤ} (p : Fin 4 → grid.Walk u v)
    (hdisj : ∀ i j, i ≠ j → Disjoint (walkEdgeSet (p i)) (walkEdgeSet (p j)))
    (hlen : ∀ i, (p i).length ≤ 9) :
    ∫⁻ ω, (minCost4 p ω : ℝ≥0∞) ^ 2 ∂P ≤ 9 ^ 6 * ∫⁻ ω, (minEdge ω : ℝ≥0∞) ^ 2 ∂P := by
  refine (lintegral_sq_le_of_measure_lt_le (measurable_minCost4 p)
    (measurable_minEdge.const_mul 9) (by norm_num)
    (measure_lt_minCost4_le_minEdge hP p hdisj hlen)).trans_eq ?_
  have h81 : ∀ ω, ((9 * minEdge ω : ℝ≥0) : ℝ≥0∞) ^ 2 = 81 * (minEdge ω : ℝ≥0∞) ^ 2 := by
    intro ω
    push_cast
    ring
  simp_rw [h81]
  rw [lintegral_const_mul' _ _ (by norm_num)]
  ring

end AhlbergHoffman.Shape
