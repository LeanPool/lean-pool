/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Infra.Shape.Radial
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.Probability.Independence.Integration

/-!
# Events on sets of edges, and independence

For a set `S` of edges, `cylinderEvents S` is the σ-algebra of events determined by the weights of
the edges of `S`. A measurable function which only depends on the weights in `S` is measurable for
it, and for i.i.d. weights the σ-algebras of disjoint sets of edges are independent:

* `measurable_cylinderEvents_of_dependsOn`, `measurableSet_cylinderEvents_of_dependsOn`;
* `indep_cylinderEvents`, `measure_biInter_eq_prod`, `lintegral_mul_indicator_eq`.

We also record the cost of a walk edge by edge (`walkCost_cons`), its measurability and its
dependence on the edges of the walk only, its tail (`measure_lt_walkCost_le`), and the shifted
configurations `shift y ω = ω ∘ edgeShift y`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Shape

/-! ### Cylinder events -/

/-- A measurable function of the configuration that only depends on the weights in `S` is
measurable for the cylinder events on `S`. -/
theorem measurable_cylinderEvents_of_dependsOn {β : Type*} [MeasurableSpace β] {f : Config → β}
    (hf : Measurable f) {S : Set Edge} (hS : DependsOn f S) :
    Measurable[cylinderEvents S] f := by
  classical
  let π : Config → Config := fun ω e ↦ if e ∈ S then ω e else 0
  have hπ : Measurable[cylinderEvents S] π := by
    rw [@measurable_pi_iff]
    intro e
    by_cases he : e ∈ S
    · simp only [π, he, ite_true]
      exact measurable_cylinderEvent_apply he
    · simp only [π, he, ite_false]
      exact measurable_const
  have h : f = f ∘ π := funext fun ω ↦ hS fun e he ↦ by simp [π, he]
  rw [h]
  exact hf.comp hπ

/-- A measurable event that only depends on the weights in `S` is a cylinder event on `S`. -/
theorem measurableSet_cylinderEvents_of_dependsOn {A : Set Config} (hA : MeasurableSet A)
    {S : Set Edge} (hS : DependsOn (· ∈ A) S) : MeasurableSet[cylinderEvents S] A := by
  have h := measurable_cylinderEvents_of_dependsOn (measurable_one.indicator hA :
    Measurable (A.indicator (1 : Config → ℝ≥0∞))) (S := S) fun ω ω' h ↦ by
      have h' : (ω ∈ A) = (ω' ∈ A) := hS h
      by_cases hω : ω ∈ A
      · have hω' : ω' ∈ A := cast h' hω
        simp [Set.indicator, hω, hω']
      · have hω' : ω' ∉ A := fun h'' ↦ hω (cast h'.symm h'')
        simp [Set.indicator, hω, hω']
  have : A = A.indicator (1 : Config → ℝ≥0∞) ⁻¹' {1} := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [this]
  exact h (measurableSet_singleton 1)

variable {P : Measure Config} {F : Measure ℝ≥0}

/-- For i.i.d. weights, events on disjoint sets of edges are independent. -/
theorem indep_cylinderEvents (hP : IsIIDWeights P F) {S T : Set Edge} (hST : Disjoint S T) :
    Indep (cylinderEvents S) (cylinderEvents T) P := by
  have hind : iIndep (fun e ↦ (inferInstance : MeasurableSpace ℝ≥0).comap
      (fun ω : Config ↦ ω e)) P := (iIndepFun_iff_iIndep _ _ _).1 hP.1
  exact indep_iSup_of_disjoint (fun e ↦ (measurable_pi_apply e).comap_le) hind hST

/-- For i.i.d. weights, the probability of an intersection of events on pairwise disjoint sets of
edges is the product of the probabilities. -/
theorem measure_biInter_eq_prod [IsProbabilityMeasure P] (hP : IsIIDWeights P F) {ι : Type*}
    (s : Finset ι) {S : ι → Set Edge} (hS : (s : Set ι).PairwiseDisjoint S) {A : ι → Set Config}
    (hA : ∀ i ∈ s, MeasurableSet[cylinderEvents (S i)] (A i)) :
    P (⋂ i ∈ s, A i) = ∏ i ∈ s, P (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.set_biInter_insert]
    have hS' : (s : Set ι).PairwiseDisjoint S :=
      hS.subset (by simp)
    have hdisj : Disjoint (S a) (⋃ i ∈ s, S i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hS (by simp) (by simp [hi]) (by rintro rfl; exact ha hi)
    have hB : MeasurableSet[cylinderEvents (⋃ i ∈ s, S i)] (⋂ i ∈ s, A i) :=
      Finset.measurableSet_biInter s fun i hi ↦
        cylinderEvents_mono (Set.subset_biUnion_of_mem (u := S) hi) _
          (hA i (Finset.mem_insert_of_mem hi))
    rw [(Indep_iff _ _ P).1 (indep_cylinderEvents hP hdisj) _ _ (hA a (by simp)) hB,
      ih hS' fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)]

/-- For i.i.d. weights, a function of the weights in `S` and an event on the weights in a disjoint
set `T` are independent. -/
theorem lintegral_mul_indicator_eq (hP : IsIIDWeights P F) {S T : Set Edge} (hST : Disjoint S T)
    {f : Config → ℝ≥0∞} (hf : Measurable[cylinderEvents S] f) {A : Set Config}
    (hA : MeasurableSet[cylinderEvents T] A) :
    ∫⁻ ω, f ω * A.indicator 1 ω ∂P = (∫⁻ ω, f ω ∂P) * P A := by
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace cylinderEvents_le_pi
    cylinderEvents_le_pi (indep_cylinderEvents hP hST) hf
      (Measurable.indicator (f := (1 : Config → ℝ≥0∞)) measurable_const hA),
    lintegral_indicator_one (cylinderEvents_le_pi _ hA)]

/-- The law of a single weight. -/
theorem measure_lt_apply (hP : IsIIDWeights P F) (e : Edge) (t : ℝ≥0) :
    P {ω | t < ω e} = F (Ioi t) := by
  rw [← (hP.2 e).map_eq, Measure.map_apply (measurable_pi_apply e) measurableSet_Ioi]
  rfl

/-! ### Walk costs -/

theorem walkCost_nil (ω : Config) (u : ℤ × ℤ) : walkCost ω (SimpleGraph.Walk.nil : grid.Walk u
  u) = 0 :=
  rfl

theorem walkCost_cons (ω : Config) {u v w : ℤ × ℤ} (h : grid.Adj u v) (p : grid.Walk v w) :
    walkCost ω (SimpleGraph.Walk.cons h p) = ω ⟨s(u, v), h⟩ + walkCost ω p :=
  rfl

theorem measurable_walkCost {u v : ℤ × ℤ} (p : grid.Walk u v) :
    Measurable fun ω : Config ↦ walkCost ω p := by
  induction p with
  | nil => exact measurable_const
  | cons h p ih =>
    simp only [walkCost_cons]
    exact (measurable_pi_apply _).add ih

/-- The edges of a walk. -/
def walkEdgeSet {u v : ℤ × ℤ} (p : grid.Walk u v) : Set Edge := {e | e.val ∈ p.edges}

theorem dependsOn_walkCost {u v : ℤ × ℤ} (p : grid.Walk u v) :
    DependsOn (fun ω : Config ↦ walkCost ω p) (walkEdgeSet p) := by
  intro ω ω' h
  induction p with
  | nil => rfl
  | cons hadj p ih =>
    simp only [walkCost_cons]
    have h1 := h ⟨s(_, _), hadj⟩ (by simp [walkEdgeSet])
    have h2 : walkCost ω p = walkCost ω' p := ih fun e he ↦ h e (by simp_all [walkEdgeSet])
    rw [h1, h2]

theorem passageTime_le_walkCost (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    passageTime ω u v ≤ walkCost ω p :=
  ciInf_le (OrderBot.bddBelow _) p

theorem passageTime_self (ω : Config) (u : ℤ × ℤ) : passageTime ω u u = 0 :=
  le_antisymm ((passageTime_le_walkCost ω SimpleGraph.Walk.nil).trans_eq (walkCost_nil ω u))
    (by positivity)

/-- **Tail of the cost of a walk**: if the cost exceeds `ℓ t`, with `ℓ` the length, then some
weight on the walk exceeds `t`. -/
theorem measure_lt_walkCost_le (hP : IsIIDWeights P F) {u v : ℤ × ℤ} (p : grid.Walk u v)
    (t : ℝ≥0) :
    P {ω | (p.length : ℝ≥0) * t < walkCost ω p} ≤ p.length * F (Ioi t) := by
  induction p with
  | nil => simp [walkCost_nil]
  | cons h p ih =>
    have hsub : {ω : Config | ((SimpleGraph.Walk.cons h p).length : ℝ≥0) * t <
        walkCost ω (SimpleGraph.Walk.cons h p)} ⊆
        {ω | t < ω ⟨s(_, _), h⟩} ∪ {ω | (p.length : ℝ≥0) * t < walkCost ω p} := by
      intro ω hω
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, walkCost_cons,
        Set.mem_ofPred_eq] at hω
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
      have : ω ⟨s(_, _), h⟩ + walkCost ω p ≤ ((p.length : ℝ≥0) + 1) * t := by
        rw [add_mul, one_mul, add_comm (_ * t) t]
        exact add_le_add hc.1 hc.2
      exact absurd hω (not_lt.2 this)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [measure_lt_apply hP, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]
    exact add_le_add_left ih _

/-! ### Shifted configurations -/

theorem shift_apply (y : ℤ × ℤ) (ω : Config) : shift y ω = ω ∘ Bridge.edgeShift y :=
  Bridge.compEquiv_edgeShift_apply y ω

theorem shift_apply_apply (y : ℤ × ℤ) (ω : Config) (e : Edge) :
    shift y ω e = ω (Bridge.edgeShift y e) := by
  rw [shift_apply]
  rfl

theorem shift_shift (a b : ℤ × ℤ) (ω : Config) : shift b (shift a ω) = shift (a + b) ω := by
  funext e
  rw [shift_apply_apply, shift_apply_apply, shift_apply_apply, Bridge.edgeShift_add,
    Equiv.Perm.mul_apply]

theorem shift_zero (ω : Config) : shift 0 ω = ω := by
  funext e
  rw [shift_apply_apply, Bridge.edgeShift_zero]
  rfl

theorem passageTime_shift (y : ℤ × ℤ) (ω : Config) (u v : ℤ × ℤ) :
    passageTime (shift y ω) u v = passageTime ω (u + y) (v + y) := by
  rw [shift_apply, Bridge.passageTime_comp_edgeShift]

theorem measurePreserving_shift (hP : IsIIDWeights P F) [IsProbabilityMeasure F] (y : ℤ × ℤ) :
    MeasurePreserving (shift y) P P :=
  Bridge.measurePreserving_edgeShift y hP

/-- A function depending on the weights in `S`, composed with `shift y`, depends on the weights in
the translate of `S` by `y`. -/
theorem DependsOn.comp_shift {β : Type*} {f : Config → β} {S : Set Edge} (hf : DependsOn f S)
    (y : ℤ × ℤ) : DependsOn (fun ω ↦ f (shift y ω)) (Bridge.edgeShift y '' S) := by
  intro ω ω' h
  refine hf fun e he ↦ ?_
  rw [shift_apply_apply, shift_apply_apply]
  exact h _ (Set.mem_image_of_mem _ he)

/-! ### Horizontal strips -/

/-- The edges with both endpoints in the rows `j - 1, …, j + 2`. -/
def rowStrip (j : ℤ) : Set Edge := {e | ∀ u ∈ (e.val : Sym2 (ℤ × ℤ)), j - 1 ≤ u.2 ∧ u.2 ≤ j + 2}

theorem edgeShift_mem_rowStrip {j : ℤ} {e : Edge} (he : e ∈ rowStrip j) (y : ℤ × ℤ) :
    Bridge.edgeShift y e ∈ rowStrip (j + y.2) := by
  intro u hu
  rw [Bridge.coe_edgeShift, Sym2.mem_map] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  have := he u' hu'
  simp only [Prod.snd_add]
  omega

theorem image_edgeShift_rowStrip_subset (j : ℤ) (y : ℤ × ℤ) :
    Bridge.edgeShift y '' rowStrip j ⊆ rowStrip (j + y.2) := by
  rintro _ ⟨e, he, rfl⟩
  exact edgeShift_mem_rowStrip he y

theorem disjoint_rowStrip {j k : ℤ} (h : j + 4 ≤ k) : Disjoint (rowStrip j) (rowStrip k) := by
  rw [Set.disjoint_left]
  intro e hj hk
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | _ a b =>
    have h1 := hj a (Sym2.mem_mk_left a b)
    have h2 := hk a (Sym2.mem_mk_left a b)
    omega

/-- The edges of a walk whose vertices lie in the rows `j - 1, …, j + 2` lie in the strip. -/
theorem walkEdgeSet_subset_rowStrip {u v : ℤ × ℤ} (p : grid.Walk u v) {j : ℤ}
    (h : ∀ w ∈ p.support, j - 1 ≤ w.2 ∧ w.2 ≤ j + 2) : walkEdgeSet p ⊆ rowStrip j := by
  intro e he w hw
  obtain ⟨z, hz⟩ := e
  simp only [walkEdgeSet, Set.mem_ofPred_eq] at he hw
  induction z using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact h _ (p.fst_mem_support_of_mem_edges he)
    · exact h _ (p.snd_mem_support_of_mem_edges he)

end AhlbergHoffman.Shape
