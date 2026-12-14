/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BlockEvents
import Mathlib.Tactic

/-! Exact measure of a convolution of two restricted label counts. -/

@[expose] public section
open Finset MeasureTheory
open scoped ENNReal
namespace IrregularRegular

/-- The labelled hits in a block with prescribed disjoint success and failure sets. -/
noncomputable def blockHits {V : Type*} (S : Finset V) (A : Set ℝ) (z : V → ℝ) : Finset V := by
  classical
  exact S.filter (fun i => z i ∈ A)

theorem hits_of_blockPattern {V : Type*} [DecidableEq V] {S U : Finset V} {A B : Set ℝ}
    (hU : U ⊆ S) (hAB : Disjoint A B) {z : V → ℝ}
    (hz : z ∈ blockPattern S U A B) : blockHits S A z = U := by
  classical
  ext v
  simp only [blockHits, mem_filter]
  change ∀ i ∈ S, z i ∈ if i ∈ U then A else B at hz
  by_cases h : v ∈ U
  · have hh := hz v (hU h)
    simp only [ite_eq_left h] at hh
    exact iff_of_true ⟨hU h, hh⟩ h
  · refine iff_of_false (fun hv => ?_) h
    have hh := hz v hv.1
    simp only [ite_eq_right h] at hh
    exact Set.disjoint_left.mp hAB hv.2 hh

theorem hits_card_of_blockCount {V : Type*} [DecidableEq V] {S : Finset V} {A B : Set ℝ}
    (hAB : Disjoint A B) {z : V → ℝ} {k : ℕ} (hz : z ∈ blockCount S A B k) :
    (blockHits S A z).card = k := by
  rw [blockCount, Set.mem_iUnion₂] at hz
  obtain ⟨U, hU, hz⟩ := hz
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hU
  rw [hits_of_blockPattern hsub hAB hz, hcard]

/-- The sum-of-counts event, retaining the restrictions on each block. -/
def blockSum {V : Type*} [DecidableEq V] (S T : Finset V) (A B C D : Set ℝ) (k : ℕ) :
    Set (V → ℝ) :=
  ⋃ i ∈ range (T.card + 1), ⋃ j ∈ (range (S.card + 1)).filter (fun j => j + i = k),
    blockCount S A B j ∩ blockCount T C D i

theorem measurableSet_blockSum {V : Type*} [DecidableEq V]
    (S T : Finset V) {A B C D : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D) (k : ℕ) :
    MeasurableSet (blockSum S T A B C D k) := by
  unfold blockSum
  exact (finite_toSet (range (T.card + 1))).measurableSet_biUnion fun i _ =>
    (finite_toSet ((range (S.card + 1)).filter (fun j => j + i = k))).measurableSet_biUnion
      fun j _ =>
      (measurableSet_blockCount S hA hB j).inter (measurableSet_blockCount T hC hD i)

theorem uses_blockSum {V : Type*} [DecidableEq V]
    (S T : Finset V) (A B C D : Set ℝ) (k : ℕ) : UsesLabels (S∪T) (blockSum S T A B C D k) := by
  intro z w h
  unfold blockSum
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => exists_congr fun _ => exists_congr fun j => exists_congr fun _ =>
    (UsesLabels.inter (uses_blockCount S A B j) (uses_blockCount T C D i)) z w h

private theorem blockSum_prob_raw {V : Type*} [Fintype V] [DecidableEq V]
    (S T : Finset V) (hST : Disjoint S T) {A B C D : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hAB : Disjoint A B) (hCD : Disjoint C D) (k : ℕ) :
    labelMeasure V (blockSum S T A B C D k) =
      ∑ i ∈ range (T.card + 1), ∑ j ∈ (range (S.card + 1)).filter (fun j => j + i = k),
        labelMeasure V (blockCount S A B j) * labelMeasure V (blockCount T C D i) := by
  let E (i j : ℕ) := blockCount S A B j ∩ blockCount T C D i
  let F (i : ℕ) := ⋃ j ∈ (range (S.card + 1)).filter (fun j => j + i = k), E i j
  have hEm (i j : ℕ) : MeasurableSet (E i j) :=
    (measurableSet_blockCount S hA hB j).inter (measurableSet_blockCount T hC hD i)
  have hFm (i : ℕ) : MeasurableSet (F i) :=
    (finite_toSet ((range (S.card + 1)).filter (fun j => j + i = k))).measurableSet_biUnion
      fun j _ => hEm i j
  have hFdis : (↑(range (T.card + 1)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ l _ hil
    change Disjoint (F i) (F l)
    rw [Set.disjoint_left]
    intro z hi hl
    obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hi
    obtain ⟨v, _, hv⟩ := Set.mem_iUnion₂.mp hl
    exact hil ((hits_card_of_blockCount hCD hj.2).symm.trans (hits_card_of_blockCount hCD hv.2))
  have hEdis (i : ℕ) :
      (↑((range (S.card + 1)).filter (fun j => j + i = k)) : Set ℕ).PairwiseDisjoint (E i) := by
    intro j _ l _ hjl
    change Disjoint (E i j) (E i l)
    rw [Set.disjoint_left]
    intro z hj hl
    exact hjl ((hits_card_of_blockCount hAB hj.1).symm.trans (hits_card_of_blockCount hAB hl.1))
  change labelMeasure V (⋃ i ∈ range (T.card + 1), F i) = _
  rw [measure_biUnion_finset hFdis (fun i _ => hFm i)]
  apply sum_congr rfl
  intro i _
  change labelMeasure V (⋃ j ∈ (range (S.card + 1)).filter (fun j => j + i = k), E i j) = _
  rw [measure_biUnion_finset (hEdis i) (fun j _ => hEm i j)]
  exact sum_congr rfl fun j _ => block_inter_prob hST
    (measurableSet_blockCount S hA hB j) (measurableSet_blockCount T hC hD i)
    (uses_blockCount S A B j) (uses_blockCount T C D i)

/-- With masses `ρ p, ρ(1-p)` in the first block and `q,1-q` in the second,
the event has mass `ρ^|S|` times the ordinary signed-free convolution. -/
theorem blockSum_prob {V : Type*} [Fintype V] [DecidableEq V]
    (S T : Finset V) (hST : Disjoint S T) {A B C D : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (hAB : Disjoint A B) (hCD : Disjoint C D) (k : ℕ) (ρ p q : ℝ)
    (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ha : uniformUnit A = ENNReal.ofReal (ρ * p)) (hb : uniformUnit B = ENNReal.ofReal (ρ * (1 -
      p)))
    (hc : uniformUnit C = ENNReal.ofReal q) (hd : uniformUnit D = ENNReal.ofReal (1 - q)) :
    labelMeasure V (blockSum S T A B C D k) =
      ENNReal.ofReal (ρ ^ S.card * convolutionMass S.card T.card k p q) := by
  rw [blockSum_prob_raw S T hST hA hB hC hD hAB hCD]
  have hBt (i : ℕ) : labelMeasure V (blockCount T C D i) = ENNReal.ofReal (binMass T.card i q) := by
    rw [show labelMeasure V (blockCount T C D i) = _ from label_pattern_count T C D hC hD hCD i,
      hc, hd, binMass, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow hq, ENNReal.ofReal_pow (sub_nonneg.mpr hq'), ENNReal.ofReal_natCast]
  have hBs (j : ℕ) (hj : j ≤ S.card) :
      labelMeasure V (blockCount S A B j) = ENNReal.ofReal (ρ ^ S.card * binMass S.card j p) := by
    rw [show labelMeasure V (blockCount S A B j) = _ from label_pattern_count S A B hA hB hAB j,
      ha, hb, binMass]
    have he : ρ ^ S.card * ((S.card.choose j : ℝ) * p ^ j * (1 - p) ^ (S.card - j)) =
        (S.card.choose j : ℝ) * (ρ * p) ^ j * (ρ * (1 - p)) ^ (S.card - j) := by
      have hh : ρ ^ S.card = ρ ^ j * ρ ^ (S.card - j) := by rw [← pow_add, Nat.add_sub_of_le hj]
      rw [hh, mul_pow, mul_pow]
      ring
    rw [he]
    conv_rhs =>
      rw [ENNReal.ofReal_mul (show 0 ≤ (S.card.choose j : ℝ) * (ρ * p) ^ j by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (mul_nonneg hρ hp),
        ENNReal.ofReal_pow (mul_nonneg hρ (sub_nonneg.mpr hp')), ENNReal.ofReal_natCast]
  unfold convolutionMass
  simp only [← sum_filter, mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply sum_congr rfl
    intro i hi
    rw [ENNReal.ofReal_sum_of_nonneg]
    · apply sum_congr rfl
      intro j hj
      rw [hBt, hBs j (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)),
        ENNReal.ofReal_mul (pow_nonneg hρ _), mul_assoc]
      conv_rhs => rw [ENNReal.ofReal_mul (pow_nonneg hρ _), ENNReal.ofReal_mul (binMass_nonneg _ _
        hp hp')]
    · intro j _
      exact mul_nonneg (pow_nonneg hρ _) (mul_nonneg (binMass_nonneg _ _ hp hp') (binMass_nonneg _ _
        hq hq'))
  · intro i _
    exact sum_nonneg fun j _ => mul_nonneg (pow_nonneg hρ _)
      (mul_nonneg (binMass_nonneg _ _ hp hp') (binMass_nonneg _ _ hq hq'))

end IrregularRegular
