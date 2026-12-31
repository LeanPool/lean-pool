/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Continuations
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutSplits
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Continuation exchange for the selected walks (pl:3464 and pl:4348). -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph CurvatureVariance.Infra.FPP

theorem late_fullValue_eq (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {L : ℕ} (W : FullWalk L pr.m) :
    fullValue μ t L pr J ω W =
      if W.y₀ ∈ pr.grp J then
        (((walkCost ω W.walk : ℝ) - pr.q * ((W.y₁ : ℝ) - W.y₀) +
          pr.price J W.y₀ - pr.m * L * dualSlopeCost μ (deriv (slopeCost μ) t) : ℝ) : EReal)
      else ⊤ := by
  classical
  by_cases h : W.y₀ ∈ pr.grp J
  · simp only [fullValue, arrival, kernelCost, ite_eq_left h, ← EReal.coe_add, kernelPrice,
      cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, zero_mul, sub_zero, Int.cast_mul,
      Int.cast_natCast, Int.cast_sub]
    congr 1
    ring
  · simp only [fullValue, arrival, ite_eq_right h, EReal.top_add_coe]

theorem late_levelMin_le_fullValue (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : Config 1) {L : ℕ} (W : FullWalk L pr.m) :
    levelMin μ t L pr J ω ≤ fullValue μ t L pr J ω W := by
  have hc : continuation μ t L pr ω 0 W.y₀ ≤
      ((kernelCost μ t ω W.walk : ℝ) : EReal) +
        ((-((pr.q - deriv (slopeCost μ) t) * W.y₁) : ℝ) : EReal) := by
    rw [continuation_eq_iInf_layeredWalk μ t L pr ω 0 (Nat.zero_le _) W.y₀]
    exact (iInf_le _ W.y₁).trans (iInf₂_le W.walk W.layered)
  exact (iInf_le _ W.y₀).trans (by
    simpa only [fullValue, add_assoc] using add_le_add_right hc (arrival μ t L pr J ω 0 W.y₀))

theorem late_isLexOptimal_start (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls)
    (ω : RSample) {L : ℕ} (W : FullWalk L pr.m) (hW : IsLexOptimal μ t L pr J ω W)
    (htop : levelMin μ t L pr J (primaryField ω) ≠ ⊤) : W.y₀ ∈ pr.grp J := by
  classical
  by_contra hn
  exact htop (hW.1.symm.trans (by rw [late_fullValue_eq, ite_eq_right hn]))

/-- Exchanging two suffixes that give layered walks preserves both optimal values. -/
theorem late_lex_exchange (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (ω : RSample)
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
  have h₁ := (hA.1.le.trans (late_levelMin_le_fullValue μ t pr .A (primaryField ω) A'))
  have h₂ := (hB.1.le.trans (late_levelMin_le_fullValue μ t pr .B (primaryField ω) B'))
  have hv₁ : fullValue μ t L pr .A (primaryField ω) A' = levelMin μ t L pr .A (primaryField ω) := by
    rw [← hA.1]
    simp only [late_fullValue_eq, A', ite_eq_left ha, EReal.coe_eq_coe_iff, walkCost_append,
      NNReal.coe_add, heA]
    simp only [late_fullValue_eq, A', B', ite_eq_left ha, ite_eq_left hb, EReal.coe_le_coe_iff,
      walkCost_append, NNReal.coe_add, heA, heB] at h₁ h₂
    linarith only [h₁, h₂]
  have hv₂ : fullValue μ t L pr .B (primaryField ω) B' = levelMin μ t L pr .B (primaryField ω) := by
    rw [← hB.1]
    simp only [late_fullValue_eq, B', ite_eq_left hb, EReal.coe_eq_coe_iff, walkCost_append,
      NNReal.coe_add, heB]
    simp only [late_fullValue_eq, A', B', ite_eq_left ha, ite_eq_left hb, EReal.coe_le_coe_iff,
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

theorem late_edge_layer {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {e : Edge 1} (he : e ∈ walkEdgeSet p) :
    ¬ IsJoiningVertical L e ∧ i ≤ layerOf L e ∧ layerOf L e < j := by
  change (e : Sym2 (Vertex 1)) ∈ p.edges at he
  rw [Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  simpa only [he'] using hp.1 d hd

theorem late_edgeMidpoint_bounds {L : ℕ} (hL : 1 ≤ L) {e : Edge 1} {i : ℤ}
    (h : InLayer L i e) :
    ((i * L : ℤ) : ℝ) ≤ (edgeMidpoint e).1 ∧
      (edgeMidpoint e).1 ≤ ((((i + 1) * L : ℤ)) : ℝ) := by
  have he := (inLayer_iff_mem_stripEdgeSet hL i e).mp h
  obtain ⟨e, heMem⟩ := e
  induction e using Sym2.ind with
  | mk u v =>
    have hu := he.1 u (Sym2.mem_mk_left _ _)
    have hv := he.1 v (Sym2.mem_mk_right _ _)
    change _ ≤ (((u.1 + v.1 : ℤ) : ℝ) / 2) ∧ (((u.1 + v.1 : ℤ) : ℝ) / 2) ≤ _
    have hu' : ((i * L : ℤ) : ℝ) ≤ (u.1 : ℝ) ∧ (u.1 : ℝ) ≤ (((i + 1) * L : ℤ) : ℝ) :=
      ⟨by exact_mod_cast hu.1, by exact_mod_cast hu.2⟩
    have hv' : ((i * L : ℤ) : ℝ) ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ (((i + 1) * L : ℤ) : ℝ) :=
      ⟨by exact_mod_cast hv.1, by exact_mod_cast hv.2⟩
    push_cast
    push_cast at hu' hv'
    constructor <;> linarith only [hu'.1, hu'.2, hv'.1, hv'.2]

private theorem late_append_same_layer {L : ℕ} {i : ℤ} {u v w : Vertex 1}
    {p : (latticeGraph 1).Walk u v} {q : (latticeGraph 1).Walk v w}
    (hp : IsLayeredWalk L i (i + 1) p) (hq : IsLayeredWalk L i (i + 1) q) :
    IsLayeredWalk L i (i + 1) (p.append q) := by
  have hi (r : (latticeGraph 1).Dart) (h : ¬ IsJoiningVertical L ⟨r.edge, r.edge_mem⟩ ∧
      i ≤ layerOf L ⟨r.edge, r.edge_mem⟩ ∧ layerOf L ⟨r.edge, r.edge_mem⟩ < i + 1) :
      layerOf L ⟨r.edge, r.edge_mem⟩ = i := by omega
  refine ⟨fun d hd => ?_, ?_⟩
  · rw [Walk.darts_append, List.mem_append] at hd
    exact hd.elim (hp.1 d) (hq.1 d)
  · rw [Walk.darts_append, List.map_append, List.pairwise_append]
    refine ⟨hp.2, hq.2, fun l hl r hr => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    rw [hi d (hp.1 d hd), hi e (hq.1 e he)]

private theorem late_mem_middle {L : ℕ} {i j m : ℤ} {u v x y : Vertex 1}
    {e : Edge 1} (hi : i ≤ layerOf L e) (hj : layerOf L e < j)
    (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x y) (r : (latticeGraph 1).Walk y v)
    (hp : IsLayeredWalk L 0 i p) (hr : IsLayeredWalk L j m r)
    (he : e ∈ walkEdgeSet ((p.append q).append r)) : e ∈ walkEdgeSet q := by
  simp only [walkEdgeSet, Set.mem_ofPred_eq, Walk.edges_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact (not_lt_of_ge hi (late_edge_layer hp he).2.2).elim
  · exact he
  · exact (not_le_of_gt hj (late_edge_layer hr he).2.1).elim

/-- A common edge forces equality of the transition heights on its layer's right face. -/
theorem late_cutHeight_eq_of_common_edge (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (ω : RSample) {L : ℕ} (hL : 1 ≤ L) (A B : FullWalk L pr.m)
    (hA : IsLexOptimal μ t L pr .A ω A) (hB : IsLexOptimal μ t L pr .B ω B)
    (ha : A.y₀ ∈ pr.grp .A) (hb : B.y₀ ∈ pr.grp .B)
    (huniq : ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W)
    {e : Edge 1} (heA : e ∈ walkEdgeSet A.walk) (heB : e ∈ walkEdgeSet B.walk) :
    walkCutHeight L (layerOf L e + 1) A.walk = walkCutHeight L (layerOf L e + 1) B.walk := by
  let i := layerOf L e
  have hi : 0 ≤ i := (late_edge_layer A.layered heA).2.1
  have hj : i ≤ i + 1 := by omega
  have hm : i + 1 ≤ (pr.m : ℤ) := (Int.add_one_le_iff).mpr (late_edge_layer A.layered heA).2.2
  obtain ⟨pA, qA, rA, heqA, hpA, hqA, hrA⟩ := compact_two_cut_split hL hi hj hm A.walk A.layered
  obtain ⟨pB, qB, rB, heqB, hpB, hqB, hrB⟩ := compact_two_cut_split hL hi hj hm B.walk B.layered
  have heq₁ := late_mem_middle (i := i) le_rfl (lt_add_one i) pA qA rA hpA hrA (heqA ▸ heA)
  have heq₂ := late_mem_middle (i := i) le_rfl (lt_add_one i) pB qB rB hpB hrB (heqB ▸ heB)
  have hvertex (a : Sym2 (Vertex 1)) : ∃ z, z ∈ a := by
    induction a using Sym2.ind with
    | mk x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  obtain ⟨z, hz⟩ := hvertex e.val
  have hzA : z ∈ qA.support := Walk.mem_support_of_mem_edges heq₁ hz
  have hzB : z ∈ qB.support := Walk.mem_support_of_mem_edges heq₂ hz
  let a := pA.append (qA.takeUntil z hzA)
  let b := pB.append (qB.takeUntil z hzB)
  let a' := (qA.dropUntil z hzA).append rA
  let b' := (qB.dropUntil z hzB).append rB
  have hpa : A.walk = a.append a' := by
    dsimp only [a, a']
    rw [Walk.append_assoc, ← Walk.append_assoc pA (qA.takeUntil z hzA), Walk.take_spec]
    exact heqA
  have hpb : B.walk = b.append b' := by
    dsimp only [b, b']
    rw [Walk.append_assoc, ← Walk.append_assoc pB (qB.takeUntil z hzB), Walk.take_spec]
    exact heqB
  have hmidA := (hqA.takeUntil hzA)
  have hmidB := (hqB.takeUntil hzB)
  have hsA : IsLayeredWalk L 0 pr.m (a.append b') := by
    dsimp only [a, b']
    rw [Walk.append_assoc, ← Walk.append_assoc pA (qA.takeUntil z hzA)]
    exact (hpA.append hi hj (late_append_same_layer hmidA (hqB.dropUntil hzB))).append
      (hi.trans hj) hm hrB
  have hsB : IsLayeredWalk L 0 pr.m (b.append a') := by
    dsimp only [b, a']
    rw [Walk.append_assoc, ← Walk.append_assoc pB (qB.takeUntil z hzB)]
    exact (hpB.append hi hj (late_append_same_layer hmidB (hqA.dropUntil hzA))).append
      (hi.trans hj) hm hrA
  obtain ⟨W, _, hW⟩ := huniq
  have heq := (hW _ (late_lex_exchange μ t pr ω A B hA hB ha hb a b a' b' hpa hpb hsA hsB).1).trans
    (hW A hA).symm
  have heqHeight := congrArg (fun V : FullWalk L pr.m => walkCutHeight L (i + 1) V.walk) heq
  change walkCutHeight L (i + 1) (a.append b') = walkCutHeight L (i + 1) A.walk at heqHeight
  have hc : walkCutHeight L (i + 1) (a.append b') = walkCutHeight L (i + 1) B.walk := by
    dsimp only [a, b']
    rw [Walk.append_assoc, ← Walk.append_assoc pA (qA.takeUntil z hzA)]
    exact walkCutHeight_eq_of_append hL _ _
      (hpA.append hi hj (late_append_same_layer hmidA (hqB.dropUntil hzB))) hrB
  exact heqHeight.symm.trans hc

end FPPCurvature
