/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartDrop

/-!
# Splitting labelled graphs by their high coefficients

An edge touching any high coefficient can be counted in one layer.
The remaining induced graph admits charts of lower degree.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {α ι : Type*} [Fintype α] {J d : ℕ} {V : Finset ι} {E : Edges ι}
  {X : ι → ℝ} {P : ι → Polynomial ℝ} {W L : α → ℝ} {K F R Y Q : ℝ}

open scoped Classical in
/-- Edges with at least one endpoint failing a vertex predicate. -/
def touching (E : Edges ι) (f : ι → Prop) (i j : ι) : Finset (ℕ × ℕ) :=
  if f i ∧ f j then ∅ else E i j

theorem mem_touching {f : ι → Prop} {i j : ι} {p q : ℕ} :
    (p, q) ∈ touching E f i j ↔ (p, q) ∈ E i j ∧ ¬ (f i ∧ f j) := by
  classical
  unfold touching
  split <;> simp_all

theorem touching_positions (hp : Positions E X (dyadicPrimes Q) Y Q) (f : ι → Prop) :
    Positions (touching E f) X (dyadicPrimes Q) Y Q :=
  { hp with
    labels := fun {_ _ _ _} he => hp.labels (mem_touching.mp he).1
    loc := fun {_ _ _ _} he => hp.loc (mem_touching.mp he).1 }

/-- Number of labelled edges including all prime multiplicities. -/
def edgeMass (Q : ℝ) (E : Edges ι) (V : Finset ι) : ℝ :=
  ((∑ i ∈ V, ∑ j ∈ V, (E i j).card : ℕ) : ℝ) / ((dyadicPrimes Q).card : ℝ) ^ 2

open scoped Classical in
theorem edgeMass_split (Q : ℝ) (E : Edges ι) (V : Finset ι) (f : ι → Prop) :
    edgeMass Q E V = edgeMass Q (touching E f) V + edgeMass Q E (V.filter f) := by
  have h : ∑ i ∈ V, ∑ j ∈ V, (E i j).card =
      (∑ i ∈ V, ∑ j ∈ V, (touching E f i j).card) +
        ∑ i ∈ V.filter f, ∑ j ∈ V.filter f, (E i j).card := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i
    · rw [ite_eq_left hi, sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : f j <;> simp [touching, hi, hj]
    · simp [touching, hi]
  rw [edgeMass, edgeMass, edgeMass, h, Nat.cast_add, add_div]

/-- Degree bounds at vertices and polynomial comparison identities along graph edges. -/
structure ChartGraph (d : ℕ) (W L : α → ℝ) (K F Y : ℝ) (X : ι → ℝ)
    (P : ι → Polynomial ℝ) (E : Edges ι) (V : Finset ι) : Prop where
  degree : ∀ i ∈ V, (P i).natDegree ≤ d
  edge : ∀ i ∈ V, ∀ j ∈ V, ∀ ⦃p q⦄, (p, q) ∈ E i j →
    ChartEdge d W L K F (delta Y X i j p q) (P i) (P j)

/-- The vertex has a scaled top coefficient below the chart threshold. -/
def lowVertex (d : ℕ) (R F : ℝ) (P : ι → Polynomial ℝ) (i : ι) : Prop :=
  |upperCoeff d (P i)| ≤ chartCutoff d R F

open scoped Classical in
theorem ChartGraph.lower (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hd : 1 ≤ d) (R : ℝ) :
    ChartGraph (d - 1) W L K (nextError d R F) Y X (fun i => withoutTop d (P i))
      E (V.filter (lowVertex d R F P)) := by
  refine ⟨fun i hi => degree_withoutTop (h.degree i (mem_filter.mp hi).1), ?_⟩
  intro i hi j hj p q he
  obtain ⟨hi', hxi⟩ := mem_filter.mp hi
  obtain ⟨hj', hxj⟩ := mem_filter.mp hj
  exact (h.edge i hi' j hj' he).lower hd ((delta_small hp he).trans (by norm_num)) hxi hxj

theorem ChartGraph.high (h : ChartGraph d W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hd : 2 ≤ d) (hF : 0 < F) :
    edgeMass Q (touching E (lowVertex d R F P)) V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hR := hs.R_nonneg
  have hD := mul_pos (coefficientLoss_pos d) hF
  refine hs.layer_sum (U := fun i => lowerCoeff d (P i)) (A := fun i => upperCoeff d (P i))
    (L := rowAt d L) (touching_positions hp _) hD ?_
  intro i hi j hj p q he
  obtain ⟨hpq, hhigh⟩ := mem_touching.mp he
  have he' := h.edge _ hi _ hj hpq
  have hi' := h.degree i hi
  have hj' := h.degree j hj
  refine he'.layer hd hi' hj' hF (Or.inl ?_)
  have ht := he'.upper hd hi' hj' hF
  by_contra! hh
  apply hhigh
  have hc : 128 * (R + 1) * (coefficientLoss d * F) + coefficientLoss d * F ≤
    chartCutoff d R F := by
    unfold chartCutoff
    nlinarith [mul_nonneg hR hD.le]
  have hm : |upperCoeff d (P j)| ≤
      |upperCoeff d (P i)| + |upperCoeff d (P i) - upperCoeff d (P j)| := by
    simpa using abs_sub (upperCoeff d (P i)) (upperCoeff d (P i) - upperCoeff d (P j))
  exact ⟨by unfold lowVertex; linarith, by unfold lowVertex; linarith⟩

theorem ChartGraph.base (h : ChartGraph 2 W L K F Y X P E V)
    (hp : Positions E X (dyadicPrimes Q) Y Q) (hs : StripBudget W Y Q K R J)
    (hF : 0 < F) (hl : ∃ t, chartCutoff 2 R F ≤ |L t|) :
    edgeMass Q E V ≤ 6 * stripCost Q J * (V.card : ℝ) := by
  have hD := mul_pos (coefficientLoss_pos 2) hF
  refine hs.layer_sum (U := fun i => lowerCoeff 2 (P i)) (A := fun i => upperCoeff 2 (P i))
    (L := rowAt 2 L) hp hD ?_
  intro i hi j hj p q he
  obtain ⟨t, ht⟩ := hl
  refine (h.edge i hi j hj he).layer le_rfl (h.degree i hi) (h.degree j hj) hF
    (Or.inr ⟨t, ?_⟩)
  simp only [rowAt, ite_true]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num : (128 : ℝ) ≤ 130)
      (by linarith [hs.R_nonneg])) hD.le).trans ht

end Chowla.PrimeTwist.Spectrum
