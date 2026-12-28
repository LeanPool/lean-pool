/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.PathMinimum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Edge
public import Mathlib.Data.Finset.Sym
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Helpers for `priceDifference_small`: the edges of a finite vertex set and the high edges of a path

`edgeFinset V` is the finite set of grid edges with both endpoints in `V`; it has at most `2 |V|`
elements.
A simple path with all vertices in `V` and at least `m` darts with a high weight has at least `m`
high edges in
`edgeFinset V` (`card_high_le`).
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

open Classical in
/-- The grid edges with both endpoints in `V`. -/
noncomputable def edgeFinset (V : Finset (ℤ × ℤ)) : Finset Edge :=
  Finset.subtype (· ∈ grid.edgeSet) V.sym2

theorem mem_edgeFinset {V : Finset (ℤ × ℤ)} {e : Edge} : e ∈ edgeFinset V ↔ ∀ v ∈ e.val, v ∈ V := by
  classical
  simp [edgeFinset, Finset.mem_subtype, Finset.mem_sym2_iff]

theorem card_edgeFinset_le (V : Finset (ℤ × ℤ)) : (edgeFinset V).card ≤ 2 * V.card := by
  classical
  let T : Finset (Sym2 (ℤ × ℤ)) :=
    V.image (fun v => s(v, v + (1, 0))) ∪ V.image (fun v => s(v, v + (0, 1)))
  have hT : T.card ≤ 2 * V.card := by
    have h1 := Finset.card_image_le (s := V) (f := fun v : ℤ × ℤ => s(v, v + (1, 0)))
    have h2 := Finset.card_image_le (s := V) (f := fun v : ℤ × ℤ => s(v, v + (0, 1)))
    have h3 : T.card ≤ (V.image (fun v : ℤ × ℤ => s(v, v + (1, 0)))).card +
        (V.image (fun v : ℤ × ℤ => s(v, v + (0, 1)))).card := Finset.card_union_le _ _
    omega
  have hsub : (edgeFinset V).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ T := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hq
    have hV := mem_edgeFinset.mp he
    obtain ⟨e', he'⟩ := e
    induction e' using Sym2.ind with
    | _ a b =>
      have hadj : grid.Adj a b := he'
      have ha : a ∈ V := hV a (by simp)
      have hb : b ∈ V := hV b (by simp)
      change s(a, b) ∈ T
      rcases gridAdj_iff.mp hadj with h | h | h | h
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
        rw [h]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, ?_⟩)
        rw [h]
      · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hb, ?_⟩)
        rw [h, Sym2.eq_swap]
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, ?_⟩)
        rw [h, Sym2.eq_swap]
  calc (edgeFinset V).card = ((edgeFinset V).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        (Finset.card_map _).symm
    _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ 2 * V.card := hT

/-- The high darts of a simple path in `V` give at least as many high edges of `edgeFinset V` that
the path uses.
-/
theorem card_high_le {V : Finset (ℤ × ℤ)} {x y : ℤ × ℤ} (γ : grid.Walk x y) (hγ : γ.IsPath)
    (hV : ∀ v ∈ γ.support, v ∈ V) (ω : Config) (bHi : ℝ≥0) :
    (γ.darts.filter fun d => bHi < ω ⟨d.edge, d.edge_mem⟩).length ≤
      (Finset.univ.filter
        (fun i : {e // e ∈ edgeFinset V} => bHi < ω i.val ∧ i.val.val ∈ γ.edges)).card
        := by
  classical
  set Lh := γ.darts.filter (fun d => bHi < ω ⟨d.edge, d.edge_mem⟩) with hLh
  have hnd : (Lh.map (fun d : grid.Dart => d.edge)).Nodup := by
    have h1 : γ.edges.Nodup := hγ.isTrail.edges_nodup
    have h2 : (Lh.map (fun d : grid.Dart => d.edge)).Sublist (γ.darts.map (fun d : grid.Dart =>
      d.edge)) :=
      (List.filter_sublist).map _
    exact h1.sublist h2
  have hlen : Lh.length = (Lh.map (fun d : grid.Dart => d.edge)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [hlen]
  refine (Finset.card_le_card ?_).trans (Finset.card_image_le
    (s := Finset.univ.filter
      (fun i : {e // e ∈ edgeFinset V} => bHi < ω i.val ∧ i.val.val ∈ γ.edges))
    (f := fun i : {e // e ∈ edgeFinset V} => i.val.val))
  intro q hq
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  rw [hLh, List.mem_filter] at hd
  obtain ⟨hdγ, hdh⟩ := hd
  have hdh' : bHi < ω ⟨d.edge, d.edge_mem⟩ := by simpa using hdh
  have hdE : d.edge ∈ γ.edges := List.mem_map.mpr ⟨d, hdγ, rfl⟩
  have hmem : (⟨d.edge, d.edge_mem⟩ : Edge) ∈ edgeFinset V := by
    refine mem_edgeFinset.mpr fun v hv => ?_
    have hd1 := hV _ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts γ hdγ)
    have hd2 := hV _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts γ hdγ)
    have : d.edge = s(d.fst, d.snd) := rfl
    have hv' : v ∈ s(d.fst, d.snd) := by
      have : v ∈ d.edge := hv
      rwa [‹d.edge = s(d.fst, d.snd)›] at this
    rcases Sym2.mem_iff.mp hv' with rfl | rfl
    · exact hd1
    · exact hd2
  refine Finset.mem_image.mpr ⟨⟨⟨d.edge, d.edge_mem⟩, hmem⟩, ?_, rfl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hdh', hdE⟩

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
