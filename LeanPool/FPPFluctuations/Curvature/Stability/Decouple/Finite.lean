/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Api

/-! The finite-family comparison of pl:2952–2954, by splitting one edge at a time. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice
open CurvatureVariance.Infra.FPP (IsIIDWeights.eq_infinitePi walkCost_congr measurable_walkCost)

namespace FPPCurvature

private theorem decouple_measurePreserving_update (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (e : Edge 1) :
    let P := Measure.infinitePi fun _ : Edge 1 => F
    MeasurePreserving (fun q : Config 1 × ℝ≥0 => Function.update q.1 e q.2)
      (P.prod F) P := by
  classical
  dsimp only
  have hm : Measurable (fun q : Config 1 × ℝ≥0 => Function.update q.1 e q.2) :=
    measurable_update'
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have hpre :
      (fun q : Config 1 × ℝ≥0 => Function.update q.1 e q.2) ⁻¹' ((s : Set (Edge 1)).pi t) =
        ((s.erase e : Finset (Edge 1)) : Set (Edge 1)).pi t ×ˢ
          (if e ∈ s then t e else univ) := by
    ext ⟨ω, x⟩
    change (∀ i ∈ s, Function.update ω e x i ∈ t i) ↔
      (∀ i ∈ s.erase e, ω i ∈ t i) ∧ x ∈ (if e ∈ s then t e else univ)
    constructor
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨hne, his⟩ := Finset.mem_erase.mp hi
        simpa only [Function.update_of_ne hne] using h i his
      · by_cases he : e ∈ s
        · simpa only [ite_eq_left he, Function.update_self] using h e he
        · simp only [ite_eq_right he, mem_univ]
    · rintro ⟨hout, he⟩ i his
      by_cases hi : i = e
      · subst i
        simpa only [ite_eq_left his, Function.update_self] using he
      · rw [Function.update_of_ne hi]
        exact hout i (Finset.mem_erase.mpr ⟨hi, his⟩)
  rw [Measure.map_apply hm (.pi s.countable_toSet ht), hpre,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i hi => ht i (Finset.mem_of_mem_erase hi))]
  by_cases he : e ∈ s
  · rw [ite_eq_left he, Finset.prod_erase_mul _ _ he]
  · rw [ite_eq_right he, measure_univ, mul_one, Finset.erase_eq_of_notMem he]

private theorem decouple_measurePreserving_update_pair (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (e : Edge 1) :
    let P := Measure.infinitePi fun _ : Edge 1 => F
    MeasurePreserving
      (fun q : (Config 1 × Config 1) × (ℝ≥0 × ℝ≥0) =>
        (Function.update q.1.1 e q.2.1, Function.update q.1.2 e q.2.2))
      ((P.prod P).prod (F.prod F)) (P.prod P) := by
  let P := Measure.infinitePi fun _ : Edge 1 => F
  have h₁ := measurePreserving_prodAssoc P P (F.prod F)
  have h₂ := (MeasurePreserving.id P).prod
    ((measurePreserving_prodAssoc P F F).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id P).prod
    ((Measure.measurePreserving_swap (μ := P) (ν := F)).prod (MeasurePreserving.id F))
  have h₄ := (MeasurePreserving.id P).prod (measurePreserving_prodAssoc F P F)
  have h₅ := (measurePreserving_prodAssoc P F (P.prod F)).symm MeasurableEquiv.prodAssoc
  have hup := decouple_measurePreserving_update F e
  exact (hup.prod hup).comp (h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁))))

/-- For a union of lower cylinders in two variables, the common-variable probability
is bounded by the independent-variable probability. -/
private theorem decouple_measure_lower_cylinders (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {A B : Set ℝ≥0} (hA : IsLowerSet A) (hB : IsLowerSet B) :
    F (A ∪ B) ≤ (F.prod F) ((A ×ˢ univ) ∪ (univ ×ˢ B)) := by
  by_cases h : A ⊆ B
  · rw [union_eq_right.mpr h, ← show (F.prod F) (univ ×ˢ B) = F B by simp]
    exact measure_mono subset_union_right
  · replace h := not_subset.mp h
    obtain ⟨x, hxA, hxB⟩ := h
    have h' : B ⊆ A := fun y hy => hA (le_of_not_ge fun hxy => hxB (hB hxy hy)) hxA
    rw [union_eq_left.mpr h', ← show (F.prod F) (A ×ˢ univ) = F A by simp]
    exact measure_mono subset_union_left

private theorem decouple_walkCost_update_eq (e : Edge 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (he : e.val ∉ p.edges) (ω : Config 1) (x y : ℝ≥0) :
    walkCost (Function.update ω e x) p = walkCost (Function.update ω e y) p := by
  classical
  apply walkCost_congr
  intro i hi
  have hne : i ≠ e := fun h => he (h ▸ hi)
  simp only [Function.update_of_ne hne]

private theorem decouple_walkCost_update_mono (e : Edge 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (ω : Config 1) :
    Monotone (fun x : ℝ≥0 => (walkCost (Function.update ω e x) p : ℝ)) := by
  classical
  intro x y hxy
  apply NNReal.coe_le_coe.mpr
  apply walkCost_mono _ p
  intro i
  by_cases hi : i = e
  · subst i
    simpa only [Function.update_self] using hxy
  · simp only [Function.update_of_ne hi, le_refl]

section WalkEvents

variable {ι : Type} (x₁ y₁ x₂ y₂ : ι → Vertex 1)
variable (π₁ : (k : ι) → (latticeGraph 1).Walk (x₁ k) (y₁ k))
variable (π₂ : (k : ι) → (latticeGraph 1).Walk (x₂ k) (y₂ k))
variable (I₁ I₂ : ι → Set ℝ)

private def decouplePairEvent : Set (Config 1 × Config 1) :=
  {z | ∃ k, (walkCost z.1 (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost z.2 (π₂ k) : ℝ) ∈ I₂ k}

private theorem decouple_measurableSet_pairEvent [Countable ι]
    (hI₁ : ∀ k, IsLowerSet (I₁ k)) (hI₂ : ∀ k, IsLowerSet (I₂ k)) :
    MeasurableSet (decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂) := by
  rw [decouplePairEvent, ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  let f₁ (z : Config 1 × Config 1) : ℝ := walkCost z.1 (π₁ k)
  let f₂ (z : Config 1 × Config 1) : ℝ := walkCost z.2 (π₂ k)
  have hm₁ : Measurable f₁ :=
    ((measurable_walkCost (π₁ k)).comp measurable_fst).coe_nnreal_real
  have hm₂ : Measurable f₂ :=
    ((measurable_walkCost (π₂ k)).comp measurable_snd).coe_nnreal_real
  change MeasurableSet (f₁ ⁻¹' I₁ k ∩ f₂ ⁻¹' I₂ k)
  exact ((hI₁ k).ordConnected.measurableSet.preimage hm₁).inter
    ((hI₂ k).ordConnected.measurableSet.preimage hm₂)


private theorem decouple_measure_section (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (e : Edge 1) (ω η : Config 1)
    (hdisj : ∀ k, ∀ i ∈ (π₁ k).edges, i ∉ (π₂ k).edges)
    (hI₁ : ∀ k, IsLowerSet (I₁ k)) (hI₂ : ∀ k, IsLowerSet (I₂ k)) :
    F {x | (Function.update ω e x, Function.update η e x) ∈
        decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂} ≤
      (F.prod F) {q | (Function.update ω e q.1, Function.update η e q.2) ∈
        decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂} := by
  classical
  let L (k : ι) : Set ℝ≥0 :=
    {x | (walkCost (Function.update ω e x) (π₁ k) : ℝ) ∈ I₁ k}
  let R (k : ι) : Set ℝ≥0 :=
    {y | (walkCost (Function.update η e y) (π₂ k) : ℝ) ∈ I₂ k}
  let A : Set ℝ≥0 := {x | ∃ k, e.val ∉ (π₂ k).edges ∧ x ∈ L k ∧ 0 ∈ R k}
  let B : Set ℝ≥0 := {y | ∃ k, e.val ∈ (π₂ k).edges ∧ 0 ∈ L k ∧ y ∈ R k}
  have hA : IsLowerSet A := by
    rintro x y hxy ⟨k, hk, hL, hR⟩
    exact ⟨k, hk, hI₁ k (decouple_walkCost_update_mono e (π₁ k) ω hxy) hL, hR⟩
  have hB : IsLowerSet B := by
    rintro x y hxy ⟨k, hk, hL, hR⟩
    exact ⟨k, hk, hL, hI₂ k (decouple_walkCost_update_mono e (π₂ k) η hxy) hR⟩
  have hL0 (k : ι) (hk : e.val ∈ (π₂ k).edges) (x : ℝ≥0) :
      x ∈ L k ↔ 0 ∈ L k := by
    change (walkCost (Function.update ω e x) (π₁ k) : ℝ) ∈ I₁ k ↔
      (walkCost (Function.update ω e 0) (π₁ k) : ℝ) ∈ I₁ k
    rw [decouple_walkCost_update_eq e (π₁ k) (fun hi => hdisj k e.val hi hk) ω x 0]
  have hR0 (k : ι) (hk : e.val ∉ (π₂ k).edges) (y : ℝ≥0) : y ∈ R k ↔ 0 ∈ R k := by
    change (walkCost (Function.update η e y) (π₂ k) : ℝ) ∈ I₂ k ↔
      (walkCost (Function.update η e 0) (π₂ k) : ℝ) ∈ I₂ k
    rw [decouple_walkCost_update_eq e (π₂ k) hk η y 0]
  have hsection (x y : ℝ≥0) : (∃ k, x ∈ L k ∧ y ∈ R k) ↔ x ∈ A ∨ y ∈ B := by
    constructor
    · rintro ⟨k, hx, hy⟩
      by_cases hk : e.val ∈ (π₂ k).edges
      · exact Or.inr ⟨k, hk, (hL0 k hk x).mp hx, hy⟩
      · exact Or.inl ⟨k, hk, hx, (hR0 k hk y).mp hy⟩
    · rintro (⟨k, hk, hx, hy⟩ | ⟨k, hk, hx, hy⟩)
      · exact ⟨k, hx, (hR0 k hk y).mpr hy⟩
      · exact ⟨k, (hL0 k hk x).mpr hx, hy⟩
  have hdiag : {x | (Function.update ω e x, Function.update η e x) ∈
      decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂} = A ∪ B :=
    Set.ext fun x => hsection x x
  have hindep : {q | (Function.update ω e q.1, Function.update η e q.2) ∈
      decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂} =
      (A ×ˢ univ) ∪ (univ ×ˢ B) := by
    ext ⟨x, y⟩
    change (∃ k, x ∈ L k ∧ y ∈ R k) ↔ _
    simpa only [mem_union, prodMk_mem_set_prod_eq, mem_univ, and_true, true_and] using hsection x y
  rw [hdiag, hindep]
  exact decouple_measure_lower_cylinders F hA hB

end WalkEvents

private noncomputable def decoupleHybrid (S : Finset (Edge 1)) (z : Config 1 × Config 1) :
    Config 1 × Config 1 :=
  (z.1, refill (S : Set (Edge 1)) z.1 z.2)

private theorem decouple_measurable_hybrid (S : Finset (Edge 1)) :
    Measurable (decoupleHybrid S) :=
  measurable_fst.prodMk (measurable_refill _)

private theorem decouple_refill_update (S : Finset (Edge 1)) (e : Edge 1)
    (ω η : Config 1) (x y : ℝ≥0) :
    refill (S : Set (Edge 1)) (Function.update ω e x) (Function.update η e y) =
      Function.update (refill (S : Set (Edge 1)) ω η) e (if e ∈ S then y else x) := by
  classical
  funext i
  by_cases hi : i = e
  · subst i
    by_cases he : e ∈ S
    · simp only [refill_apply_of_mem _ _ he, Function.update_self, ite_eq_left he]
    · simp only [refill_apply_of_notMem _ _ he, Function.update_self, ite_eq_right he]
  · by_cases his : i ∈ S
    · simp only [refill_apply_of_mem _ _ his, Function.update_of_ne hi]
    · simp only [refill_apply_of_notMem _ _ his, Function.update_of_ne hi]

private theorem decouple_refill_insert_eq (S : Finset (Edge 1)) (e : Edge 1)
    (ω η : Config 1) :
    refill ((↑(insert e S : Finset (Edge 1))) : Set (Edge 1)) ω η =
      Function.update (refill (S : Set (Edge 1)) ω η) e (η e) := by
  classical
  funext i
  by_cases hi : i = e
  · subst i
    rw [refill_apply_of_mem _ _ (Finset.mem_insert_self _ _), Function.update_self]
  · rw [Function.update_of_ne hi]
    by_cases his : i ∈ S
    · rw [refill_apply_of_mem _ _ (Finset.mem_insert_of_mem his), refill_apply_of_mem _ _ his]
    · have hnot : i ∉ insert e S := fun h => (Finset.mem_insert.mp h).elim hi his
      rw [refill_apply_of_notMem _ _ hnot, refill_apply_of_notMem _ _ his]

section Step

variable {ι : Type} [Countable ι] {x₁ y₁ x₂ y₂ : ι → Vertex 1}
variable (π₁ : (k : ι) → (latticeGraph 1).Walk (x₁ k) (y₁ k))
variable (π₂ : (k : ι) → (latticeGraph 1).Walk (x₂ k) (y₂ k))
variable {I₁ I₂ : ι → Set ℝ}

private theorem decouple_measure_insert (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (S : Finset (Edge 1)) (e : Edge 1) (he : e ∉ S)
    (hdisj : ∀ k, ∀ i ∈ (π₁ k).edges, i ∉ (π₂ k).edges)
    (hI₁ : ∀ k, IsLowerSet (I₁ k)) (hI₂ : ∀ k, IsLowerSet (I₂ k)) :
    let P := Measure.infinitePi fun _ : Edge 1 => F
    (P.prod P) (decoupleHybrid S ⁻¹' decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂) ≤
      (P.prod P) (decoupleHybrid (insert e S) ⁻¹' decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂) := by
  classical
  let P := Measure.infinitePi fun _ : Edge 1 => F
  let E := decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂
  let U (q : (Config 1 × Config 1) × (ℝ≥0 × ℝ≥0)) : Config 1 × Config 1 :=
    (Function.update q.1.1 e q.2.1, Function.update q.1.2 e q.2.2)
  have hU : MeasurePreserving U ((P.prod P).prod (F.prod F)) (P.prod P) :=
    decouple_measurePreserving_update_pair F e
  have hE : MeasurableSet E := decouple_measurableSet_pairEvent _ _ _ _ _ _ _ _ hI₁ hI₂
  have hpre (T : Finset (Edge 1)) : MeasurableSet (decoupleHybrid T ⁻¹' E) :=
    decouple_measurable_hybrid T hE
  have hcalc (T : Finset (Edge 1)) :
      (P.prod P) (decoupleHybrid T ⁻¹' E) =
        ∫⁻ z, (F.prod F) {q | U (z, q) ∈ decoupleHybrid T ⁻¹' E} ∂(P.prod P) := by
    rw [← hU.measure_preimage (hpre T).nullMeasurableSet, Measure.prod_apply (hU.measurable (hpre
    T))]
    rfl
  change (P.prod P) (decoupleHybrid S ⁻¹' E) ≤ (P.prod P) (decoupleHybrid (insert e S) ⁻¹' E)
  rw [hcalc S, hcalc (insert e S)]
  apply lintegral_mono
  intro z
  let η := refill (S : Set (Edge 1)) z.1 z.2
  have hbefore : {q | U (z, q) ∈ decoupleHybrid S ⁻¹' E} =
      {x | (Function.update z.1 e x, Function.update η e x) ∈ E} ×ˢ univ := by
    ext ⟨x, y⟩
    change (Function.update z.1 e x,
        refill (S : Set (Edge 1)) (Function.update z.1 e x) (Function.update z.2 e y)) ∈ E ↔ _
    rw [decouple_refill_update, ite_eq_right he]
    simp only [η, prodMk_mem_set_prod_eq, mem_ofPred_eq, mem_univ, and_true]
  have hafter : {q | U (z, q) ∈ decoupleHybrid (insert e S) ⁻¹' E} =
      {q | (Function.update z.1 e q.1, Function.update η e q.2) ∈ E} := by
    ext ⟨x, y⟩
    change (Function.update z.1 e x,
        refill (↑(insert e S : Finset (Edge 1)) : Set (Edge 1))
          (Function.update z.1 e x) (Function.update z.2 e y)) ∈ E ↔ _
    rw [decouple_refill_update, ite_eq_left (Finset.mem_insert_self e S),
      decouple_refill_insert_eq, Function.update_idem]
    rfl
  dsimp only
  rw [hbefore, hafter, Measure.prod_prod, measure_univ, mul_one]
  exact decouple_measure_section x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂ F e z.1 η hdisj hI₁ hI₂

end Step

/-- Finite-family form of the comparison in pl:2948–2954. -/
theorem decouple_measure_exists_pair_le_prod_finite (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {ι : Type} [Finite ι] (x₁ y₁ x₂ y₂ : ι → Vertex 1)
    (π₁ : (k : ι) → (latticeGraph 1).Walk (x₁ k) (y₁ k))
    (π₂ : (k : ι) → (latticeGraph 1).Walk (x₂ k) (y₂ k))
    (hdisj : ∀ k, ∀ e ∈ (π₁ k).edges, e ∉ (π₂ k).edges)
    (I₁ I₂ : ι → Set ℝ) (hI₁ : ∀ k, IsLowerSet (I₁ k)) (hI₂ : ∀ k, IsLowerSet (I₂ k)) :
    P {ω | ∃ k, (walkCost ω (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost ω (π₂ k) : ℝ) ∈ I₂ k} ≤
      (P.prod P) {z | ∃ k, (walkCost z.1 (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost z.2 (π₂ k) : ℝ) ∈ I₂ k} :=
      by
  classical
  let := Fintype.ofFinite ι
  let E := decouplePairEvent x₁ y₁ x₂ y₂ π₁ π₂ I₁ I₂
  let edges : Finset (Edge 1) := Finset.univ.biUnion fun k : ι =>
    ((π₂ k).edges.toFinset).subtype (· ∈ (latticeGraph 1).edgeSet)
  have hedges (k : ι) (e : Edge 1) (he : e.val ∈ (π₂ k).edges) : e ∈ edges :=
    Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_subtype.mpr (List.mem_toFinset.mpr he)⟩
  have hiter (S : Finset (Edge 1)) :
      (P.prod P) (decoupleHybrid ∅ ⁻¹' E) ≤ (P.prod P) (decoupleHybrid S ⁻¹' E) := by
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert e S he ih =>
      apply ih.trans
      rw [IsIIDWeights.eq_infinitePi hP]
      exact decouple_measure_insert π₁ π₂ F S e he hdisj hI₁ hI₂
  have hstart : decoupleHybrid ∅ ⁻¹' E =
      {ω | ∃ k, (walkCost ω (π₁ k) : ℝ) ∈ I₁ k ∧ (walkCost ω (π₂ k) : ℝ) ∈ I₂ k} ×ˢ univ := by
    have h_empty (ω η : Config 1) : refill (↑(∅ : Finset (Edge 1)) : Set (Edge 1)) ω η = ω := by
      funext i
      exact refill_apply_of_notMem _ _ (Finset.notMem_empty i)
    ext ⟨ω, η⟩
    simp only [mem_preimage, decoupleHybrid, h_empty, E, decouplePairEvent, mem_ofPred_eq,
      prodMk_mem_set_prod_eq, mem_univ, and_true]
  have hend : decoupleHybrid edges ⁻¹' E = E := by
    ext ⟨ω, η⟩
    have hcost (k : ι) : walkCost (refill (edges : Set (Edge 1)) ω η) (π₂ k) =
        walkCost η (π₂ k) :=
      walkCost_congr _ _ fun e he => refill_apply_of_mem _ _ (hedges k e he)
    simp only [mem_preimage, decoupleHybrid, E, decouplePairEvent, mem_ofPred_eq, hcost]
  calc
    _ = (P.prod P) (decoupleHybrid ∅ ⁻¹' E) := by rw [hstart, Measure.prod_prod, measure_univ,
    mul_one]
    _ ≤ (P.prod P) (decoupleHybrid edges ⁻¹' E) := hiter edges
    _ = _ := by rw [hend]; rfl

end FPPCurvature
