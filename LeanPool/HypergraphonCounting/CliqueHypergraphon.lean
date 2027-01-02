/-
Copyright (c) 2026 C. Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: C. Vuong
-/
module

public import LeanPool.HypergraphonCounting.Hypergraphon

/-!
# Cliques of a random graph against independent hyperedges

The hypergraphon `1{x_s ≤ p for every pair s}` describes the cliques of size `k` of the binomial
random graph `G(n, p)`. Its homomorphism density counts the pairs covered by the pattern:
`t(F, W) = p ^ #{pairs contained in an edge of F}`.

For `k = 3` it has edge density `p ^ 3`, like the constant hypergraphon `p ^ 3` of independent
triples, but `t(K₄⁽³⁾, ·)` is `p ^ 6` for the first and `p ^ 12` for the second. So the two have
different densities as soon as `0 < p < 1`: the vertex coordinates alone do not describe the limit
of the triangles of `G(n, p)`, whose hypergraphon reads the pair coordinates.

That these hypergraphons are the limits of the corresponding random hypergraphs is not proved here.

## Main results

* `Hypergraphon.homDensity_clique`: the density of a pattern in the clique hypergraphon.
* `Hypergraphon.homDensity_edge_clique_eq`, `Hypergraphon.homDensity_tetrahedron_clique_ne`: same
  edge density, different density of `K₄⁽³⁾`.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, arXiv:1302.1634, Section 3, for the
  comparison of the triangles of `G(n, p)` with independent triples, as finite 3-uniform
  hypergraphs.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {V : Type*} {k : ℕ}

theorem integral_indicator_Iic (p : I) :
    ∫ y : I, (Set.Iic p).indicator (fun _ => (1 : ℝ)) y = p := by
  rw [integral_indicator_const _ measurableSet_Iic]
  simp [measureReal_def, p.property.1]

/-- The pairs of vertices contained in an edge of `F`, as faces. -/
def coveredPairs [Fintype V] [DecidableEq V] (F : TauCeti.UniformHypergraph k V) :
    Finset (LowerFace V k) :=
  {t | t.val.card = 2 ∧ ∃ e ∈ F.edges, t.val ⊆ e}

namespace Hypergraphon

open Classical in
/-- The hypergraphon of the `k`-cliques of `G(n, p)`: the indicator that every pair coordinate is at
most `p`. -/
noncomputable def clique (k : ℕ) (p : I) : Hypergraphon k where
  toFun x := if ∀ s : LowerFace (Fin k) k, s.val.card = 2 → x s ≤ p then 1 else 0
  measurable' := by
    refine Measurable.ite ?_ measurable_const measurable_const
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply s) measurable_const
  symm' τ x := by
    congr 1
    refine propext ⟨fun h s hs => ?_, fun h s hs => h _ (by simpa using hs)⟩
    have h' := h (s.map τ.symm.toEmbedding) (by simpa using hs)
    have hτ : (s.map τ.symm.toEmbedding).map τ.toEmbedding = s := by
      refine Subtype.ext ?_
      ext v
      simp
    rwa [pullback_apply, hτ] at h'

open Classical in
theorem edgeFactor_clique (F : TauCeti.UniformHypergraph k V) (p : I) (e : F.edges)
    (x : LowerFace V k → I) : (clique k p).edgeFactor F e x =
      if ∀ t : LowerFace V k, t.val.card = 2 → t.val ⊆ e.val → x t ≤ p then 1 else 0 := by
  have hiff : (∀ s : LowerFace (Fin k) k, s.val.card = 2 →
      pullback (edgeEmb e.val (F.edge_card e.val e.property)) x s ≤ p) ↔
      ∀ t : LowerFace V k, t.val.card = 2 → t.val ⊆ e.val → x t ≤ p := by
    refine ⟨fun h t ht hte => ?_, fun h s hs => h _ (by simpa using hs) fun v hv => ?_⟩
    · obtain ⟨s, hs⟩ : ∃ s : Finset (Fin k),
          s.map (edgeEmb e.val (F.edge_card e.val e.property)) = t.val := by
        have hsub : (t.val : Set V) ⊆ Set.range (edgeEmb e.val (F.edge_card e.val e.property)) := by
          rw [range_edgeEmb]
          exact_mod_cast hte
        obtain ⟨s, hs⟩ := Finset.subset_map_iff.1
          (show t.val ⊆ Finset.univ.map (edgeEmb e.val (F.edge_card e.val e.property)) from
            fun v hv => by
            obtain ⟨i, rfl⟩ := hsub hv
            exact Finset.mem_map_of_mem _ (Finset.mem_univ i))
        exact ⟨s, hs.2.symm⟩
      have hcard : s.card = t.val.card := by rw [← hs, Finset.card_map]
      let s' : LowerFace (Fin k) k :=
        ⟨s, Finset.card_pos.1 (by rw [hcard]; exact t.property.1.card_pos),
          by rw [hcard]; exact t.property.2⟩
      have hs' : s'.map (edgeEmb e.val (F.edge_card e.val e.property)) = t := Subtype.ext hs
      have := h s' (hcard.trans ht)
      rwa [pullback_apply, hs'] at this
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hv
      exact edgeEmb_mem _ _ i
  unfold edgeFactor clique
  simp only [hiff]
  split_ifs <;> simp

/-- `t(F, W) = p ^ #{pairs contained in an edge of F}` for the clique hypergraphon. -/
theorem homDensity_clique [Fintype V] [DecidableEq V] (F : TauCeti.UniformHypergraph k V) (p : I) :
    homDensity F (clique k p) = (p : ℝ) ^ (coveredPairs F).card := by
  classical
  have hpt : ∀ x : LowerFace V k → I, ∏ e : F.edges, (clique k p).edgeFactor F e x =
      ∏ t, if t ∈ coveredPairs F then (Set.Iic p).indicator (fun _ => (1 : ℝ)) (x t) else 1 := by
    intro x
    have h1 : ∏ e : F.edges, (clique k p).edgeFactor F e x =
        if ∀ t ∈ coveredPairs F, x t ≤ p then 1 else 0 := by
      simp only [edgeFactor_clique]
      by_cases h : ∀ t ∈ coveredPairs F, x t ≤ p
      · rw [ite_eq_left h]
        refine Finset.prod_eq_one fun e _ => ite_eq_left fun t ht hte => h t ?_
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, e.val, e.property, hte⟩
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨t, ht, hlt⟩ := h
        obtain ⟨-, hc, e, he, hte⟩ := Finset.mem_filter.1 ht
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨e, he⟩)
          (ite_eq_right fun h => hlt.not_ge (h t hc hte))
    rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [Set.indicator_apply, Set.mem_Iic, Finset.prod_ite_zero, Finset.prod_const_one]
  unfold homDensity
  simp_rw [hpt]
  rw [integral_fintype_prod_volume_eq_prod (fun t (y : I) =>
    if t ∈ coveredPairs F then (Set.Iic p).indicator (fun _ => (1 : ℝ)) y else 1)]
  have ht : ∀ t, (∫ y : I, if t ∈ coveredPairs F then
      (Set.Iic p).indicator (fun _ => (1 : ℝ)) y else 1) =
      if t ∈ coveredPairs F then (p : ℝ) else 1 := by
    intro t
    split_ifs
    · exact integral_indicator_Iic p
    · simp
  simp_rw [ht]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The triangles of `G(n, p)` and independent triples of probability `p ^ 3` have the same edge
density. -/
theorem homDensity_edge_clique_eq (p : I) :
    homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 3)) (clique 3 p) =
      homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 3)) (const 3 (p ^ 3)) := by
  have h1 : (coveredPairs (TauCeti.UniformHypergraph.complete 3 (Fin 3))).card = 3 := by
    simp only [coveredPairs, TauCeti.UniformHypergraph.mem_edges_complete]
    decide
  have h2 : (TauCeti.UniformHypergraph.complete 3 (Fin 3)).edges.card = 1 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  rw [homDensity_clique, homDensity_const, h1, h2]
  simp

/-- The triangles of `G(n, p)` and independent triples of probability `p ^ 3` have different
densities of `K₄⁽³⁾`: `p ^ 6` against `p ^ 12`. -/
theorem homDensity_tetrahedron_clique_ne {p : I} (h0 : 0 < p) (h1 : p < 1) :
    homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 4)) (clique 3 p) ≠
      homDensity (TauCeti.UniformHypergraph.complete 3 (Fin 4)) (const 3 (p ^ 3)) := by
  have h2 : (coveredPairs (TauCeti.UniformHypergraph.complete 3 (Fin 4))).card = 6 := by
    simp only [coveredPairs, TauCeti.UniformHypergraph.mem_edges_complete]
    decide
  have h3 : (TauCeti.UniformHypergraph.complete 3 (Fin 4)).edges.card = 4 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]
    decide
  rw [homDensity_clique, homDensity_const, h2, h3]
  have h0' : (0 : ℝ) < p := h0
  have h1' : (p : ℝ) < 1 := h1
  push_cast
  rw [← pow_mul]
  exact (pow_lt_pow_right_of_lt_one₀ h0' h1' (by norm_num)).ne'

end Hypergraphon

end HypergraphLimits
