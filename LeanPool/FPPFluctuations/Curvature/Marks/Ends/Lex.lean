/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Marks.Ends.WalkValue
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Lexicographic suffix exchange at a common ordinary edge (pl:3464 and pl:4334). -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

private theorem ends_split_edge_parts {L : ℕ} {i j : ℤ} {a b u v : Vertex 1}
    (q : (latticeGraph 1).Walk a u) (r : (latticeGraph 1).Walk v b)
    (h : (latticeGraph 1).Adj u v)
    (hp : IsLayeredWalk L i j (q.append (h.toWalk.append r))) :
    let l := layerOf L ⟨s(u, v), h⟩
    i ≤ l ∧ l < j ∧ IsLayeredWalk L i (l + 1) q ∧
      IsLayeredWalk L i (l + 1) (q.append h.toWalk) ∧
      IsLayeredWalk L l j r ∧ IsLayeredWalk L l j (h.toWalk.append r) := by
  let d : (latticeGraph 1).Dart := ⟨(u, v), h⟩
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  have hd : d ∈ (h.toWalk.append r).darts := by simp [d, SimpleGraph.Adj.toWalk]
  have hd' : d ∈ (q.append (h.toWalk.append r)).darts := by
    rw [Walk.darts_append]
    exact List.mem_append_right _ hd
  have hil := (hp.1 d hd').2.1
  have hlj := (hp.1 d hd').2.2
  have hfull : IsLayeredWalk L i j ((q.append h.toWalk).append r) := by
    rwa [← Walk.append_assoc]
  have hq : IsLayeredWalk L i (l + 1) q := by
    have hsub : IsLayeredWalk L i j q := approach_layered_sublist hp (by
      rw [Walk.darts_append]
      exact List.sublist_append_left _ _)
    refine ⟨fun e he => ⟨(hsub.1 e he).1, (hsub.1 e he).2.1, ?_⟩, hsub.2⟩
    exact Int.lt_add_one_iff.mpr (approach_dart_layers_ordered hp he hd)
  have hr : IsLayeredWalk L l j r := by
    have hsub : IsLayeredWalk L i j r := approach_layered_sublist hfull (by
      rw [Walk.darts_append]
      exact List.sublist_append_right _ _)
    have hdm : d ∈ (q.append h.toWalk).darts := by simp [d, SimpleGraph.Adj.toWalk]
    refine ⟨fun e he => ⟨(hsub.1 e he).1, approach_dart_layers_ordered hfull hdm he,
      (hsub.1 e he).2.2⟩, hsub.2⟩
  have hm : IsLayeredWalk L l (l + 1) h.toWalk := by
    have hdnon : ¬IsJoiningVertical L ⟨s(u, v), h⟩ := (hp.1 d hd').1
    have hD : h.toWalk.darts = [d] := rfl
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [hD, List.mem_singleton] at ha
      subst a
      exact ⟨hdnon, le_rfl, lt_add_one _⟩
    · rw [hD]
      exact List.pairwise_singleton _ _
  exact ⟨hil, hlj, hq, approach_append_overlapping_layer hil (lt_add_one _) hq hm,
    hr, approach_append_overlapping_layer le_rfl hlj hm hr⟩

private theorem ends_split_at_edge {L : ℕ} {i j : ℤ}
    {a b u v : Vertex 1} {p : (latticeGraph 1).Walk a b}
    (hp : IsLayeredWalk L i j p) (h : (latticeGraph 1).Adj u v) (he : s(u, v) ∈ p.edges) :
    let l := layerOf L ⟨s(u, v), h⟩
    i ≤ l ∧ l < j ∧
      ∃ (q : (latticeGraph 1).Walk a u) (r : (latticeGraph 1).Walk u b),
        p = q.append r ∧ IsLayeredWalk L i (l + 1) q ∧ IsLayeredWalk L l j r := by
  dsimp only
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).mpr he with ⟨q, r, rfl⟩ | ⟨q, r, rfl⟩
  · rw [← Walk.append_assoc] at hp
    obtain ⟨hil, hlj, hq, _, _, hr⟩ := ends_split_edge_parts q r h hp
    exact ⟨hil, hlj, q, h.toWalk.append r, (Walk.append_assoc ..).symm, hq, hr⟩
  · rw [← Walk.append_assoc] at hp
    obtain ⟨hil, hlj, _, hq, hr, _⟩ := ends_split_edge_parts q r h.symm hp
    have hedge : (⟨s(v, u), h.symm⟩ : Edge 1) = ⟨s(u, v), h⟩ := Subtype.ext (Sym2.eq_swap ..)
    rw [hedge] at hil hlj hq hr
    exact ⟨hil, hlj, q.append h.symm.toWalk, r, rfl, hq, hr⟩

private theorem ends_lex_exchange (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (ω : RSample)
    {L : ℕ} (A B : FullWalk L pr.m)
    (hA : IsLexOptimal μ t L pr .A ω A) (hB : IsLexOptimal μ t L pr .B ω B)
    (ha : A.y₀ ∈ pr.grp .A) (hb : B.y₀ ∈ pr.grp .B)
    {z : Vertex 1}
    (pA : (latticeGraph 1).Walk (cutSite L 0 A.y₀) z)
    (pB : (latticeGraph 1).Walk (cutSite L 0 B.y₀) z)
    (qA : (latticeGraph 1).Walk z (cutSite L pr.m A.y₁))
    (qB : (latticeGraph 1).Walk z (cutSite L pr.m B.y₁))
    (heA : A.walk = pA.append qA) (heB : B.walk = pB.append qB)
    (hsA : IsLayeredWalk L 0 pr.m (pA.append qB))
    (hsB : IsLayeredWalk L 0 pr.m (pB.append qA)) :
    IsLexOptimal μ t L pr .A ω ⟨A.y₀, B.y₁, pA.append qB, hsA⟩ ∧
    IsLexOptimal μ t L pr .B ω ⟨B.y₀, A.y₁, pB.append qA, hsB⟩ := by
  classical
  let A' : FullWalk L pr.m := ⟨A.y₀, B.y₁, pA.append qB, hsA⟩
  let B' : FullWalk L pr.m := ⟨B.y₀, A.y₁, pB.append qA, hsB⟩
  have h₁ := (hA.1.le.trans (ends_levelMin_le_fullValue μ t pr .A (primaryField ω) A'))
  have h₂ := (hB.1.le.trans (ends_levelMin_le_fullValue μ t pr .B (primaryField ω) B'))
  have hv₁ : fullValue μ t L pr .A (primaryField ω) A' = levelMin μ t L pr .A (primaryField ω) := by
    rw [← hA.1]
    simp only [ends_fullValue_eq, A', ite_eq_left ha, EReal.coe_eq_coe_iff, walkCost_append,
      NNReal.coe_add, heA]
    simp only [ends_fullValue_eq, A', B', ite_eq_left ha, ite_eq_left hb, EReal.coe_le_coe_iff,
      walkCost_append, NNReal.coe_add, heA, heB] at h₁ h₂
    linarith only [h₁, h₂]
  have hv₂ : fullValue μ t L pr .B (primaryField ω) B' = levelMin μ t L pr .B (primaryField ω) := by
    rw [← hB.1]
    simp only [ends_fullValue_eq, B', ite_eq_left hb, EReal.coe_eq_coe_iff, walkCost_append,
      NNReal.coe_add, heB]
    simp only [ends_fullValue_eq, A', B', ite_eq_left ha, ite_eq_left hb, EReal.coe_le_coe_iff,
      walkCost_append, NNReal.coe_add, heA, heB] at h₁ h₂
    linarith only [h₁, h₂]
  have hsec₁ := hA.2 A' hv₁
  have hsec₂ := hB.2 B' hv₂
  have hcancel₁ : walkCost (secondaryField ω) A'.walk ≤ walkCost (secondaryField ω) A.walk := by
    simp only [A', B', heA, heB, walkCost_append, add_le_add_iff_left] at hsec₁ hsec₂ ⊢
    exact hsec₂
  have hcancel₂ : walkCost (secondaryField ω) B'.walk ≤ walkCost (secondaryField ω) B.walk := by
    simp only [A', B', heA, heB, walkCost_append, add_le_add_iff_left] at hsec₁ hsec₂ ⊢
    exact hsec₁
  exact ⟨⟨hv₁, fun W hW => hcancel₁.trans (hA.2 W hW)⟩,
    ⟨hv₂, fun W hW => hcancel₂.trans (hB.2 W hW)⟩⟩

private theorem ends_walkCutHeight_append_of_lt {L : ℕ} {a b k : ℤ} {u x v : Vertex 1}
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v)
    (hp : IsLayeredWalk L a b p) (hbk : b ≤ k) :
    walkCutHeight L k (p.append q) = walkCutHeight L k q := by
  let f (d : (latticeGraph 1).Dart) := decide (k ≤ layerOf L ⟨d.edge, d.edge_mem⟩)
  have he : p.darts.findIdx f = p.darts.length :=
    List.findIdx_eq_length_of_false fun d hd =>
      decide_eq_false (not_le_of_gt ((hp.1 d hd).2.2.trans_le hbk))
  change ((p.append q).getVert ((p.append q).darts.findIdx f)).2 0 =
    (q.getVert (q.darts.findIdx f)).2 0
  rw [Walk.darts_append, List.findIdx_append, he]
  simp only [lt_irrefl, ite_false, Walk.length_darts, Walk.getVert_append,
    not_lt_of_ge (Nat.le_add_left _ _), Nat.add_sub_cancel, ite_false]

/-- Any ordinary edge shared by the two optimal walks in layers before cut `i` forces
their transition sites at cut `i` to agree. -/
theorem ends_lex_cutHeight_eq_of_common_edge (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (ω :
RSample)
    {L : ℕ} {i : ℕ} (W V : FullWalk L pr.m)
    (hW : IsLexOptimal μ t L pr .A ω W) (hV : IsLexOptimal μ t L pr .B ω V)
    (hw : W.y₀ ∈ pr.grp .A) (hv : V.y₀ ∈ pr.grp .B)
    (huniq : ∃! X : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω X)
    {e : Edge 1} (heW : e.val ∈ W.walk.edges) (heV : e.val ∈ V.walk.edges) (hei : layerOf L e < i) :
    walkCutHeight L i W.walk = walkCutHeight L i V.walk := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    obtain ⟨hlo, hhi, pW, qW, hwe, hpW, hqW⟩ := ends_split_at_edge W.layered he heW
    obtain ⟨_, _, pV, qV, hve, hpV, hqV⟩ := ends_split_at_edge V.layered he heV
    have hWV := approach_append_overlapping_layer hlo hhi hpW hqV
    have hVW := approach_append_overlapping_layer hlo hhi hpV hqW
    obtain ⟨hopt, _⟩ := ends_lex_exchange μ t pr ω W V hW hV hw hv pW pV qW qV hwe hve hWV hVW
    let W' : FullWalk L pr.m := ⟨W.y₀, V.y₁, pW.append qV, hWV⟩
    obtain ⟨Z, _, hZ⟩ := huniq
    have hli : layerOf L ⟨s(u, v), he⟩ + 1 ≤ (i : ℤ) := Int.add_one_le_iff.mpr hei
    have hW' : W = W' := (hZ W hW).trans (hZ W' hopt).symm
    calc
      walkCutHeight L i W.walk = walkCutHeight L i W'.walk :=
        congrArg (fun X : FullWalk L pr.m => walkCutHeight L i X.walk) hW'
      _ = walkCutHeight L i qV := ends_walkCutHeight_append_of_lt pW qV hpW hli
      _ = walkCutHeight L i V.walk := by
        rw [hve, ends_walkCutHeight_append_of_lt pV qV hpV hli]

end FPPCurvature
