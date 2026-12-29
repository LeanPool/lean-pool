/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorTube.Counting
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorTube.Cuts
public import LeanPool.FPPFluctuations.Lattice.CorTube.Ray
public import LeanPool.FPPFluctuations.Lattice.CorTube.Regional
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeletonGood
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fintype.Sigma

/-! Probability extraction from the union over finite segment records. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private def corTubeRecordEvent {k : ℤ} {m T q : ℕ} (a : CorTubeRecord k m T q)
    (y : Vertex 1) : Set (Config 1) :=
  let u (i : Fin q) := (a.1 i).val
  let x (i : Fin q) := skelVert u i.val
  {ω | (∑ i, u i) = y ∧
    ∃ γ : (i : Fin q) → (latticeGraph 1).Walk (x i) (x i + u i),
      Pairwise (fun i j => List.Disjoint (γ i).edges (γ j).edges) ∧
      ∀ i, (γ i).IsPath ∧ corWalkIn (corInternalEdges (corBox k (x i) m)) (γ i) ∧
        (walkCost ω (γ i) : ℝ) ≤ a.2.val i}

private theorem corTube_short_subset_records {k : ℤ} (hk : |k| ≤ 1) {m Q L T : ℕ}
    (hm : 0 < m) (hL : L / m + 1 ≤ Q) (y : Vertex 1) (b : ℝ)
    (hT : b + Q ≤ T) :
    corTubeShortEvent y L b ⊆
      ⋃ a : (q : Fin (Q + 1)) × CorTubeRecord k m T q.val, corTubeRecordEvent a.2 y := by
  rintro ω ⟨γ, hγ, hlen, hcost⟩
  obtain ⟨q, x, p, hq, hqm, hx₀, hxq, hp, hdis, hsum⟩ :=
    corTube_exists_segments hk hm ω γ hγ
  have hql : q ≤ Q := by
    have := (Nat.le_div_iff_mul_le hm).mpr (hqm.trans hlen)
    omega
  let u (i : Fin q) := x (i.val + 1) - x i.val
  let t (i : Fin q) := ⌈(walkCost ω (p i) : ℝ)⌉₊
  have hu (i : Fin q) : u i ∈ corBox k 0 m := by
    simpa only [corBox, u, sub_zero, Set.mem_ofPred_eq] using
      (hp i).2 _ (p i).end_mem_support
  have hbudget : (∑ i, t i) ≤ T := by
    have hh : (∑ i, (t i : ℝ)) ≤ ∑ i, ((walkCost ω (p i) : ℝ) + 1) :=
      Finset.sum_le_sum fun i _ => (Nat.ceil_lt_add_one (NNReal.coe_nonneg _)).le
    rw [Finset.sum_add_distrib, hsum] at hh
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hh
    have hcast : ((∑ i, t i : ℕ) : ℝ) ≤ T := by
      push_cast
      exact hh.trans ((add_le_add hcost (by exact_mod_cast hql)).trans hT)
    exact_mod_cast hcast
  let a : CorTubeRecord k m T q := (fun i => ⟨u i, hu i⟩, ⟨t, hbudget⟩)
  have hc : ∀ i, i ≤ q → skelVert u i = x i :=
    skelVert_eq_of_le x hx₀ u (fun _ => rfl)
  have hstart (i : Fin q) : x i.val = skelVert u i.val := (hc i.val i.isLt.le).symm
  have hend (i : Fin q) : x (i.val + 1) = skelVert u i.val + u i := by
    rw [← hstart]
    dsimp [u]
    abel
  refine mem_iUnion.mpr ⟨⟨⟨q, Nat.lt_succ_of_le hql⟩, a⟩, ?_⟩
  change (∑ i, u i) = y ∧ _
  refine ⟨by rw [← skelVert_self, hc q le_rfl, hxq],
    fun i => (p i).copy (hstart i) (hend i), ?_, fun i => ?_⟩
  · intro i j hij
    simpa only [Walk.edges_copy] using hdis hij
  · change ((p i).copy (hstart i) (hend i)).IsPath ∧
      corWalkIn (corInternalEdges (corBox k (skelVert u i.val) m))
        ((p i).copy (hstart i) (hend i)) ∧
      (walkCost ω ((p i).copy (hstart i) (hend i)) : ℝ) ≤ t i
    refine ⟨((p i).isPath_copy _ _).mpr (hp i).1, ?_, ?_⟩
    · apply corTube_walkIn_of_support_subset
      simpa only [Walk.support_copy, ← hstart] using (hp i).2
    · rw [Infra.Geodesics.walkCost_copy]
      exact Nat.le_ceil _

private theorem corTube_card_records_le (k : ℤ) {m T Q : ℕ} (hm : 0 < m) :
    Fintype.card ((q : Fin (Q + 1)) × CorTubeRecord k m T q.val) ≤
      (4 * (2 * m + 1) ^ 2 * m) ^ Q * 2 ^ (T / m) := by
  let B := 2 * (2 * m + 1) ^ 2 * m
  have hB : 0 < B := by positivity
  rw [Fintype.card_sigma]
  calc
    ∑ q : Fin (Q + 1), Fintype.card (CorTubeRecord k m T q.val) ≤
        ∑ _q : Fin (Q + 1), B ^ Q * 2 ^ (T / m) := by
      refine Finset.sum_le_sum fun q _ => (corTube_card_record_le k hm).trans ?_
      gcongr
      exact Nat.le_of_lt_succ q.isLt
    _ = (Q + 1) * (B ^ Q * 2 ^ (T / m)) := by simp
    _ ≤ 2 ^ Q * (B ^ Q * 2 ^ (T / m)) := by
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [← mul_assoc, ← mul_pow]; congr 2; dsimp [B]; ring

/-- A positive short-path probability, divided by the explicit list count, is achieved by the
product of the translated probabilities of a single compatible list. -/
theorem corTube_exists_record {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {k : ℤ} (hk : |k| ≤ 1) {m Q L T : ℕ} (hm : 0 < m) (hL : L / m + 1 ≤ Q)
    (y : Vertex 1) (b : ℝ) (hT : b + Q ≤ T) {p : ℝ≥0∞}
    (hp : 0 < p) (hprob : p ≤ P (corTubeShortEvent y L b)) :
    ∃ (q : ℕ) (u : Fin q → corBox k 0 m) (t : Fin q → ℕ),
      q ≤ Q ∧ (∑ i, (u i).val) = y ∧ (∑ i, t i) ≤ T ∧
      p ≤ ((4 * (2 * m + 1) ^ 2 * m) ^ Q * 2 ^ (T / m) : ℕ) *
        ∏ i, P (corTubeSegment k m 0 (u i).val (t i)) := by
  classical
  let I := (q : Fin (Q + 1)) × CorTubeRecord k m T q.val
  let S : Finset I := Finset.univ.filter fun a => (∑ i, (a.2.1 i).val) = y
  let prod (a : I) := ∏ i, P (corTubeSegment k m 0 (a.2.1 i).val (a.2.2.val i))
  have hsub : corTubeShortEvent y L b ⊆ ⋃ a ∈ S, corTubeRecordEvent a.2 y := by
    intro ω hω
    obtain ⟨a, ha⟩ := mem_iUnion.mp (corTube_short_subset_records hk hm hL y b hT hω)
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.1⟩, ha⟩⟩
  have hmeasure : p ≤ ∑ a ∈ S, P (corTubeRecordEvent a.2 y) :=
    hprob.trans ((measure_mono hsub).trans (measure_biUnion_finset_le _ _))
  have hS : S.Nonempty := by
    by_contra! h
    simp [h, hp.not_ge] at hmeasure
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image prod hS
  have hcard : S.card ≤ (4 * (2 * m + 1) ^ 2 * m) ^ Q * 2 ^ (T / m) :=
    (Finset.card_le_univ _).trans (corTube_card_records_le k hm)
  refine ⟨a.1.val, a.2.1, a.2.2.val, Nat.le_of_lt_succ a.1.isLt,
    (Finset.mem_filter.mp ha).2, a.2.2.property, hmeasure.trans ?_⟩
  calc
    ∑ a' ∈ S, P (corTubeRecordEvent a'.2 y) ≤ ∑ _a' ∈ S, prod a := by
      refine Finset.sum_le_sum fun a' ha' => le_trans ?_ (hmax _ ha')
      exact (measure_mono (s := corTubeRecordEvent a'.2 y) (fun _ hω => hω.2)).trans
        (measure_corTube_segment_disjoint_le hP k m _ _ _)
    _ = S.card * prod a := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

end FPPLattice
