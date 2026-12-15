/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
import LeanPool.FPPFluctuations.Curvature.Profile.PosLem.FiniteBK

/-! Disjoint occurrence for countable families of continuous cost witnesses. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

private theorem posLem_bk_finite_marginal {ι τ : Type*} [Finite τ]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {q : ℕ}
    (A : Fin q → Set τ) (S : τ → Finset ι) (cost : τ → (ι → ℝ≥0) → ℝ)
    (hc : ∀ p, Continuous (cost p)) (hm : ∀ p, Monotone (cost p))
    (hS : ∀ p ω ω', (∀ e ∈ S p, ω e = ω' e) → cost p ω = cost p ω')
    (β : Fin q → τ → ℝ) :
    (Measure.infinitePi fun _ : ι => F)
        {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
          Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧
          ∀ i, cost (p i) ω ≤ β i (p i)} ≤
      ∏ i, (Measure.infinitePi fun _ : ι => F) {ω | ∃ p ∈ A i, cost p ω ≤ β i p} := by
  classical
  let : Fintype τ := Fintype.ofFinite τ
  let P := Measure.infinitePi fun _ : ι => F
  let T : Finset ι := Finset.univ.biUnion S
  have hT p : S p ⊆ T := fun e he => Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, he⟩
  let ext (w : T → ℝ≥0) (e : ι) := if he : e ∈ T then w ⟨e, he⟩ else 0
  let S' p : Finset T := Finset.univ.filter fun e => e.val ∈ S p
  let c p (w : T → ℝ≥0) := cost p (ext w)
  have hc' p : Continuous (c p) := by
    refine (hc p).comp (continuous_pi fun e => ?_)
    by_cases he : e ∈ T
    · simpa only [ext, dite_eq_left he] using (continuous_apply (⟨e, he⟩ : T))
    · simpa only [ext, dite_eq_right he] using (continuous_const : Continuous fun _ : T → ℝ≥0 =>
      (0 : ℝ≥0))
  have hm' p : Monotone (c p) := by
    intro w w' hw
    apply hm p
    intro e
    by_cases he : e ∈ T
    · simpa only [ext, dite_eq_left he] using hw ⟨e, he⟩
    · simp only [ext, dite_eq_right he, le_refl]
  have hS' p w w' (hw : ∀ e ∈ S' p, w e = w' e) : c p w = c p w' := by
    apply hS
    intro e he
    have heT := hT p he
    simpa only [ext, dite_eq_left heT] using
      hw ⟨e, heT⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
  have hrestrict p (ω : ι → ℝ≥0) : c p (T.restrict ω) = cost p ω :=
    hS _ _ _ fun e he => dite_eq_left (hT p he)
  let D : Set (T → ℝ≥0) := {w | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
    Pairwise (fun i j => Disjoint (S' (p i)) (S' (p j))) ∧ ∀ i, c (p i) w ≤ β i (p i)}
  let E (i : Fin q) : Set (T → ℝ≥0) := {w | ∃ p ∈ A i, c p w ≤ β i p}
  have hE i : MeasurableSet (E i) := by
    have heq : E i = ⋃ p, ⋃ (_ : p ∈ A i), {w | c p w ≤ β i p} := by
      ext w
      simp only [E, mem_ofPred_eq, mem_iUnion]
      exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
      measurableSet_le (hc' p).measurable measurable_const
  have hmap : P.map T.restrict = Measure.pi fun _ : T => F :=
    Measure.infinitePi_map_restrict _
  calc P _ ≤ P (T.restrict ⁻¹' D) := by
        apply measure_mono
        rintro ω ⟨p, hp, hd, hcost⟩
        refine ⟨p, hp, fun i j hij => Finset.disjoint_left.2 fun e hi hj => ?_, fun i => ?_⟩
        · exact Finset.disjoint_left.1 (hd hij) (Finset.mem_filter.1 hi).2
            (Finset.mem_filter.1 hj).2
        · rw [hrestrict]
          exact hcost i
    _ ≤ P.map T.restrict D := Measure.le_map_apply (Finset.measurable_restrict T).aemeasurable _
    _ ≤ ∏ i, Measure.pi (fun _ : T => F) (E i) := by
      rw [hmap]
      exact posLem_bk_finite_closed F A S' c hc' hm' hS' β
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← hmap, Measure.map_apply (Finset.measurable_restrict T) (hE i)]
      congr 1
      ext ω
      simp only [E, mem_preimage, mem_ofPred_eq, hrestrict]

/-- Countable disjoint occurrence under a product law for continuous monotone costs. -/
theorem posLem_bk_countable_closed {ι τ : Type*} [Countable τ]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {q : ℕ}
    (A : Fin q → Set τ) (S : τ → Finset ι) (cost : τ → (ι → ℝ≥0) → ℝ)
    (hc : ∀ p, Continuous (cost p)) (hm : ∀ p, Monotone (cost p))
    (hS : ∀ p ω ω', (∀ e ∈ S p, ω e = ω' e) → cost p ω = cost p ω')
    (β : Fin q → τ → ℝ) :
    (Measure.infinitePi fun _ : ι => F)
        {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
          Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧
          ∀ i, cost (p i) ω ≤ β i (p i)} ≤
      ∏ i, (Measure.infinitePi fun _ : ι => F) {ω | ∃ p ∈ A i, cost p ω ≤ β i p} := by
  classical
  let : Encodable τ := Encodable.ofCountable τ
  let P := Measure.infinitePi fun _ : ι => F
  let K (n : ℕ) := {p : τ | Encodable.encode p < n}
  have hK n : (K n).Finite := by
    change (Encodable.encode ⁻¹' Iio n : Set τ).Finite
    rw [← Finset.coe_range]
    exact (Finset.range n).finite_toSet.preimage Encodable.encode_injective.injOn
  let D n : Set (ι → ℝ≥0) := {ω | ∃ p : Fin q → τ,
    (∀ i, p i ∈ A i ∧ p i ∈ K n) ∧
    Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧ ∀ i, cost (p i) ω ≤ β i (p i)}
  have hD : Monotone D := fun _ _ hnm _ ⟨p, hp, hd, hc'⟩ =>
    ⟨p, fun i => ⟨(hp i).1, (hp i).2.trans_le hnm⟩, hd, hc'⟩
  have heq : {ω | ∃ p : Fin q → τ, (∀ i, p i ∈ A i) ∧
        Pairwise (fun i j => Disjoint (S (p i)) (S (p j))) ∧
        ∀ i, cost (p i) ω ≤ β i (p i)} = ⋃ n, D n := by
    ext ω
    constructor
    · rintro ⟨p, hp, hd, hc'⟩
      refine mem_iUnion.2 ⟨Finset.univ.sup (fun i => Encodable.encode (p i)) + 1,
        p, fun i => ⟨hp i, Nat.lt_succ_of_le ?_⟩, hd, hc'⟩
      exact Finset.le_sup (f := fun i => Encodable.encode (p i)) (Finset.mem_univ i)
    · intro h
      obtain ⟨n, p, hp, hd, hc'⟩ := mem_iUnion.1 h
      exact ⟨p, fun i => (hp i).1, hd, hc'⟩
  change P _ ≤ _
  rw [heq, hD.measure_iUnion]
  apply iSup_le
  intro n
  let : Finite (K n) := (hK n).to_subtype
  have hsub : D n ⊆ {ω | ∃ p : Fin q → K n, (∀ i, (p i).val ∈ A i) ∧
      Pairwise (fun i j => Disjoint (S (p i).val) (S (p j).val)) ∧
      ∀ i, cost (p i).val ω ≤ β i (p i).val} := by
    rintro ω ⟨p, hp, hd, hc'⟩
    exact ⟨fun i => ⟨p i, (hp i).2⟩, fun i => (hp i).1, hd, hc'⟩
  refine (measure_mono hsub).trans ((posLem_bk_finite_marginal F
    (fun i => Subtype.val ⁻¹' A i) (fun p : K n => S p.val) (fun p => cost p.val)
    (fun p => hc p.val) (fun p => hm p.val) (fun p => hS p.val) (fun i p => β i p.val)).trans ?_)
  exact Finset.prod_le_prod fun i _ =>
    measure_mono fun _ ⟨p, hp, hc'⟩ => ⟨p.val, hp, hc'⟩

end FPPCurvature
