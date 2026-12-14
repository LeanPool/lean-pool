/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.PatternMeasure
public import LeanPool.IrregularRegular.DegreeLaw
import Mathlib.Tactic

/-! Independent events on disjoint blocks of coordinates. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IrregularRegular

/-- An event determined by its label coordinates in a given finite set. -/
def UsesLabels {V : Type*} (S : Finset V) (E : Set (V → ℝ)) : Prop :=
  ∀ z w : V → ℝ, (∀ i ∈ S, z i = w i) → (z ∈ E ↔ w ∈ E)

theorem UsesLabels.mono {V : Type*} {S T : Finset V} {E : Set (V → ℝ)}
    (h : UsesLabels S E) (hST : S ⊆ T) : UsesLabels T E :=
  fun z w he => h z w (fun i hi => he i (hST hi))

theorem UsesLabels.inter {V : Type*} [DecidableEq V] {S T : Finset V} {E F : Set (V → ℝ)}
    (h : UsesLabels S E) (h' : UsesLabels T F) : UsesLabels (S ∪ T) (E ∩ F) := by
  intro z w he
  exact and_congr (h z w fun i hi => he i (mem_union_left _ hi))
    (h' z w fun i hi => he i (mem_union_right _ hi))

theorem block_inter_prob {V : Type*} [Fintype V] {S T : Finset V}
    {E F : Set (V → ℝ)} (hST : Disjoint S T) (hEm : MeasurableSet E) (hFm : MeasurableSet F)
    (hE : UsesLabels S E) (hF : UsesLabels T F) :
    labelMeasure V (E ∩ F) = labelMeasure V E * labelMeasure V F := by
  classical
  let f (S : Finset V) (z : V → ℝ) (i : S) := z i
  let ext (S : Finset V) (z : S → ℝ) (i : V) := if hi : i ∈ S then z ⟨i, hi⟩ else 0
  have hm (S : Finset V) : Measurable (ext S) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ S
    · simpa [ext, hi] using measurable_pi_apply (⟨i, hi⟩ : S)
    · simp [ext, hi]
  have he : E = f S ⁻¹' (ext S ⁻¹' E) := by
    ext z
    exact hE z (ext S (f S z)) (fun i hi => by simp [ext, f, hi])
  have hf : F = f T ⁻¹' (ext T ⁻¹' F) := by
    ext z
    exact hF z (ext T (f T z)) (fun i hi => by simp [ext, f, hi])
  have h := (label_indep V).indepFun_finset S T hST (fun i => measurable_pi_apply i)
  rw [he, hf]
  exact h.measure_inter_preimage_eq_mul _ _ (hEm.preimage (hm S)) (hFm.preimage (hm T))

/-- An individual prescribed pattern on a block. -/
def blockPattern {V : Type*} [DecidableEq V] (S U : Finset V) (A B : Set ℝ) : Set (V → ℝ) :=
  {z | ∀ i ∈ S, z i ∈ if i ∈ U then A else B}

theorem measurableSet_blockPattern {V : Type*} [DecidableEq V]
    (S U : Finset V) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    MeasurableSet (blockPattern S U A B) := by
  have he : blockPattern S U A B = ⋂ i : S,
      {z : V → ℝ | z i ∈ if (i : V) ∈ U then A else B} := by
    ext z
    simp [blockPattern]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact (show MeasurableSet (if (i : V) ∈ U then A else B) by split <;> assumption).preimage
    (measurable_pi_apply (i : V))

theorem uses_blockPattern {V : Type*} [DecidableEq V] (S U : Finset V) (A B : Set ℝ) :
    UsesLabels S (blockPattern S U A B) := by
  intro z w h
  change (∀ i ∈ S, z i ∈ _) ↔ (∀ i ∈ S, w i ∈ _)
  constructor <;> intro hz i hi
  · simpa only [h i hi] using hz i hi
  · simpa only [h i hi] using hz i hi

/-- A prescribed number of successes, with all other labels in the failure set. -/
def blockCount {V : Type*} [DecidableEq V] (S : Finset V) (A B : Set ℝ) (k : ℕ) : Set (V → ℝ) :=
  ⋃ U ∈ S.powersetCard k, blockPattern S U A B

theorem measurableSet_blockCount {V : Type*} [DecidableEq V]
    (S : Finset V) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (k : ℕ) :
    MeasurableSet (blockCount S A B k) := by
  rw [blockCount]
  exact (finite_toSet _).measurableSet_biUnion fun U _ => measurableSet_blockPattern S U hA hB

theorem uses_blockCount {V : Type*} [DecidableEq V] (S : Finset V) (A B : Set ℝ) (k : ℕ) :
    UsesLabels S (blockCount S A B k) := by
  intro z w h
  simp only [blockCount, Set.mem_iUnion]
  exact exists_congr fun U => exists_congr fun _ => uses_blockPattern S U A B z w h

theorem prob_blockPattern {V : Type*} [Fintype V] [DecidableEq V] {S U : Finset V}
    (hU : U ⊆ S) (A B : Set ℝ) :
    labelMeasure V (blockPattern S U A B) = uniformUnit A ^ U.card * uniformUnit B ^ (S.card -
      U.card) := by
  rw [blockPattern, label_cylinder]
  simp only [apply_ite, prod_ite, filter_mem_eq_inter, filter_notMem_eq_sdiff,
    prod_const, inter_eq_right.mpr hU, card_sdiff_of_subset hU]

theorem disjoint_blockPattern {V : Type*} [DecidableEq V] {S U W : Finset V} {A B : Set ℝ}
    (hU : U ⊆ S) (hW : W ⊆ S) (hAB : Disjoint A B) (hUW : U ≠ W) :
    Disjoint (blockPattern S U A B) (blockPattern S W A B) := by
  rw [Set.disjoint_left]
  intro z hu hw
  apply hUW
  ext i
  change (∀ j ∈ S, z j ∈ if j ∈ U then A else B) at hu
  change (∀ j ∈ S, z j ∈ if j ∈ W then A else B) at hw
  constructor
  · intro hi
    by_contra hn
    exact Set.disjoint_left.mp hAB (by simpa only [ite_eq_left hi] using hu i (hU hi))
      (by simpa only [ite_eq_right hn] using hw i (hU hi))
  · intro hi
    by_contra hn
    exact Set.disjoint_left.mp hAB (by simpa only [ite_eq_left hi] using hw i (hW hi))
      (by simpa only [ite_eq_right hn] using hu i (hW hi))

end IrregularRegular
