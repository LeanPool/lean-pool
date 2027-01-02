/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.VertexCutNorm

/-!
# Which patterns the vertex cut norm counts

The vertex cut norm has no counting lemma in general (`not_exists_counting_vertexCutNorm`). It has
one for the linear patterns, where two edges share at most one vertex: the coordinates of pairs and
more are then private to an edge. These are the only ones: the `k`-cliques of `G(n, p)` and
independent `k`-sets are at distance `0`, and their densities differ as soon as two edges share a
pair.

## Main results

* `Hypergraphon.abs_homDensity_sub_le_vertexCutNorm`: counting lemma for the linear patterns.
* `exists_counting_vertexCutNorm_iff`: the vertex cut norm counts `F` if and only if `F` is linear.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Section 3, which states,
  for finite 3-uniform hypergraphs, the counting lemma for linear patterns and the failure for
  `K₄⁽³⁾`. The characterization here is for hypergraphons of every uniformity `k`. This extension
  and the converse for every pattern that is not linear are not stated there.
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped Finset

namespace HypergraphLimits

variable {V : Type*} {k : ℕ}

/-- A pattern is **linear** when two distinct edges share at most one vertex. -/
def IsLinear (F : TauCeti.UniformHypergraph k V) : Prop :=
  ∀ e ∈ F.edges, ∀ e' ∈ F.edges, e ≠ e' → ∀ s : Finset V, s ⊆ e → s ⊆ e' → s.card ≤ 1

namespace Hypergraphon

variable [Fintype V]

/-- **Counting lemma for linear patterns**, with the vertex cut norm. -/
theorem abs_homDensity_sub_le_vertexCutNorm {F : TauCeti.UniformHypergraph k V} (hF : IsLinear F)
    (U W : Hypergraphon k) :
    |homDensity F U - homDensity F W| ≤
      F.edges.card * vertexCutNorm fun y => (U y : ℝ) - W y := by
  classical
  refine abs_homDensity_sub_le_of_forall_edge F U W fun e c => ?_
  have hUW : ∀ y, |(U y : ℝ) - W y| ≤ 1 := fun y =>
    abs_sub_le_iff.2 ⟨by linarith [(U y).property.2, (W y).property.1],
      by linarith [(U y).property.1, (W y).property.2]⟩
  set φ := edgeEmb e.val (F.edge_card e.val e.property) with hφ
  rcases isEmpty_or_nonempty (Fin k) with hk | hk
  · -- for `k = 0` there is one edge at most
    have hk0 : k = 0 := by simpa using hk
    have hE : Finset.univ.erase e = ∅ := Finset.eq_empty_of_forall_notMem fun e' he' => by
      refine Finset.ne_of_mem_erase he' (Subtype.ext ?_)
      rw [Finset.card_eq_zero.1 ((F.edge_card _ e'.property).trans hk0),
        Finset.card_eq_zero.1 ((F.edge_card _ e.property).trans hk0)]
    rw [hE]
    refine abs_integral_le_of_forall_pullback φ (C := 1) ?_ (fun x => ?_) fun G _ hG _ => ?_
    · simp only [Finset.prod_empty, mul_one]
      exact (U.measurable_edgeFactor F e).sub (W.measurable_edgeFactor F e)
    · simp only [Finset.prod_empty, mul_one]
      exact hUW _
    · have h := abs_integral_mul_prod_le_vertexCutNorm hUW (u := fun _ _ => 1)
        ⟨fun _ => measurable_const, fun _ _ => by simp, fun _ _ _ _ => rfl⟩
      simpa [edgeFactor, ← hφ, hG] using h
  -- the vertex that `e'` shares with `e`
  let j : F.edges → Fin k := fun e' =>
    if h : ∃ i, φ i ∈ e'.val then h.choose else Classical.arbitrary _
  have hj : ∀ e' ≠ e, ∀ i, φ i ∈ e'.val → j e' = i := by
    intro e' hne i hi
    have hex : ∃ i, φ i ∈ e'.val := ⟨i, hi⟩
    have hj' : φ (j e') ∈ e'.val := by
      simpa only [j, dite_eq_left hex] using hex.choose_spec
    have hcard := hF e.val e.property e'.val e'.property (fun h => hne (Subtype.ext h.symm))
      {φ (j e'), φ i} (by simp [Finset.insert_subset_iff, hφ, edgeEmb_mem])
      (by simp [Finset.insert_subset_iff, hj', hi])
    exact φ.injective (Finset.card_le_one.1 hcard _ (by simp) _ (by simp))
  refine abs_integral_le_of_forall_pullback φ (C := 1) ?_ (fun x => ?_) fun G hGm hG hGdep => ?_
  · exact ((U.measurable_edgeFactor F e).sub (W.measurable_edgeFactor F e)).mul
      (Finset.measurable_fun_prod _ fun e' _ => (c e').measurable_edgeFactor F e')
  · have h0 := Finset.prod_nonneg (s := Finset.univ.erase e)
      fun e' _ => ((c e').edgeFactor_mem F e' x).1
    have h1 := Finset.prod_le_one₀ (s := Finset.univ.erase e)
      (fun e' _ => ((c e').edgeFactor_mem F e' x).1) fun e' _ => ((c e').edgeFactor_mem F e' x).2
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (hUW _)
  · -- group the other edges by the vertex that they share with `e`
    have h := abs_integral_mul_prod_le_vertexCutNorm hUW
      (u := fun i y => ∏ e' ∈ Finset.univ.erase e with j e' = i, (c e').edgeFactor F e' (G y))
      { measurable := fun i => Finset.measurable_fun_prod _ fun e' _ =>
          ((c e').measurable_edgeFactor F e').comp hGm
        mem_Icc := fun i y => ⟨Finset.prod_nonneg fun e' _ => ((c e').edgeFactor_mem F e' _).1,
          Finset.prod_le_one₀ (fun e' _ => ((c e').edgeFactor_mem F e' _).1)
            fun e' _ => ((c e').edgeFactor_mem F e' _).2⟩
        dependsOn := fun i y y' hy => Finset.prod_congr rfl fun e' he' => by
          obtain ⟨he₁, rfl⟩ := Finset.mem_filter.1 he'
          refine (c e').edgeFactor_congr F e' fun t ht => hGdep y y' t fun s hs => hy s ?_
          have hs' : ∀ i ∈ s.val, j e' = i := fun i hi =>
            hj e' (Finset.ne_of_mem_erase he₁) i
              (ht (hs ▸ Finset.mem_map_of_mem φ hi))
          exact Finset.eq_singleton_iff_nonempty_unique_mem.2
            ⟨s.property.1, fun i hi => (hs' i hi).symm⟩ }
    simp_rw [Finset.prod_fiberwise] at h
    simpa only [edgeFactor, ← hφ, hG] using h

end Hypergraphon

/-- The pairs contained in a set of at least three vertices are faces. -/
theorem card_filter_pair_subset [Fintype V] [DecidableEq V] (hk : 2 < k) (e : Finset V) :
    (({t | t.val.card = 2 ∧ t.val ⊆ e} : Finset (LowerFace V k))).card = e.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  refine Finset.card_nbij Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn fun s hs => ?_
  · have := (Finset.mem_filter.1 ht).2
    exact Finset.mem_powersetCard.2 ⟨this.2, this.1⟩
  · obtain ⟨hse, hs2⟩ := Finset.mem_powersetCard.1 hs
    exact ⟨⟨s, Finset.card_pos.1 (by omega), by omega⟩, by simp [hs2, hse], rfl⟩

theorem card_pairFaces (hk : 2 < k) : (pairFaces k).card = k.choose 2 := by
  have := card_filter_pair_subset hk (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at this
  rw [← this]
  congr 1
  ext t
  simp [pairFaces]

/-- When two edges share a pair, the edges cover fewer pairs than if they were disjoint. -/
theorem card_coveredPairs_lt [Fintype V] [DecidableEq V] (hk : 2 < k)
    {F : TauCeti.UniformHypergraph k V} {e e' : Finset V} (he : e ∈ F.edges) (he' : e' ∈ F.edges)
    (hne : e ≠ e') {t : LowerFace V k} (ht : t.val.card = 2) (hte : t.val ⊆ e)
    (hte' : t.val ⊆ e') : (coveredPairs F).card < (pairFaces k).card * F.edges.card := by
  have hsum : (pairFaces k).card * F.edges.card =
      ∑ t ∈ coveredPairs F, #{e ∈ F.edges | t.val ⊆ e} := by
    calc (pairFaces k).card * F.edges.card
        = ∑ e ∈ F.edges, #{t : LowerFace V k | t.val.card = 2 ∧ t.val ⊆ e} := by
          rw [Finset.sum_congr rfl fun e he => (card_filter_pair_subset hk e).trans
            (by rw [F.edge_card e he]), Finset.sum_const, card_pairFaces hk, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ F.edges, #{t ∈ coveredPairs F | t.val ⊆ e} := by
          refine Finset.sum_congr rfl fun e he => congrArg _ (Finset.ext fun t => ?_)
          simp only [coveredPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨⟨h.1, e, he, h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      _ = _ := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
  rw [hsum, Finset.card_eq_sum_ones]
  refine Finset.sum_lt_sum (fun t ht => ?_) ⟨t, ?_, ?_⟩
  · obtain ⟨-, -, e, he, hte⟩ := Finset.mem_filter.1 ht
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, e, he, hte⟩
  · exact Finset.one_lt_card.2 ⟨e, Finset.mem_filter.2 ⟨he, hte⟩, e',
      Finset.mem_filter.2 ⟨he', hte'⟩, hne⟩

/-- **The vertex cut norm counts exactly the linear patterns.** -/
theorem exists_counting_vertexCutNorm_iff [Fintype V] (F : TauCeti.UniformHypergraph k V) :
    (∃ C : ℝ, ∀ U W : Hypergraphon k, |Hypergraphon.homDensity F U - Hypergraphon.homDensity F W| ≤
      C * vertexCutNorm fun x => (U x : ℝ) - W x) ↔ IsLinear F := by
  classical
  refine ⟨?_, fun hF => ⟨F.edges.card, Hypergraphon.abs_homDensity_sub_le_vertexCutNorm hF⟩⟩
  rintro ⟨C, hC⟩ e he e' he' hne s hs hs'
  by_contra! h2
  obtain ⟨t, hts, ht2⟩ := Finset.exists_subset_card_eq h2
  have hk : 2 < k := by
    have hle : 2 ≤ k := (ht2 ▸ Finset.card_le_card (hts.trans hs)).trans_eq (F.edge_card e he)
    refine lt_of_le_of_ne hle fun h => hne ?_
    rw [← Finset.eq_of_subset_of_card_le (hts.trans hs) (by rw [F.edge_card e he, ht2]; exact h.ge),
      Finset.eq_of_subset_of_card_le (hts.trans hs') (by rw [F.edge_card e' he', ht2]; exact h.ge)]
  let t' : LowerFace V k := ⟨t, Finset.card_pos.1 (by omega), by omega⟩
  let p : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h := hC (Hypergraphon.clique k p) (Hypergraphon.const k (p ^ (pairFaces k).card))
  rw [vertexCutNorm_clique_sub_const_pow (by omega), mul_zero] at h
  have heq := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))
  rw [Hypergraphon.homDensity_clique, Hypergraphon.homDensity_const] at heq
  push_cast at heq
  rw [← pow_mul] at heq
  exact (pow_lt_pow_right_of_lt_one₀ (by norm_num [p]) (by norm_num [p])
    (card_coveredPairs_lt hk he he' hne (t := t') ht2 (hts.trans hs) (hts.trans hs'))).ne' heq

end HypergraphLimits
