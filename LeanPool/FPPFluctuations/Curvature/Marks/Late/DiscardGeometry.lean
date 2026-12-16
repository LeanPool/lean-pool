/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Marks.Late.BadEvent
import LeanPool.FPPFluctuations.Curvature.Marks.Late.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Disjoint prefixes on late layers force the exceptional event (pl:4352). -/

public section

open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem late_mem_prefix_of_midpoint {L : ℕ} (hL : 1 ≤ L) {i m : ℕ}
    {u v w : Vertex 1} (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hq : IsLayeredWalk L i m q) {e : Edge 1} (he : e ∈ walkEdgeSet (p.append q))
    (hmid : (edgeMidpoint e).1 < (i : ℝ) * L) : e ∈ walkEdgeSet p := by
  change (e : Sym2 (Vertex 1)) ∈ (p.append q).edges at he
  rw [Walk.edges_append, List.mem_append] at he
  rcases he with he | he
  · exact he
  · have hs := late_edge_layer hq he
    have hl := (late_edgeMidpoint_bounds hL ⟨hs.1, rfl⟩).1
    have hi : (i : ℝ) ≤ (layerOf L e : ℝ) := by exact_mod_cast hs.2.1
    push_cast at hl
    exact (hmid.not_ge ((mul_le_mul_of_nonneg_right hi (by positivity)).trans hl)).elim

theorem late_bad_of_disjoint_prefixes (μ : PtNorm 1) (tq : ℝ) (pr : LayerProblem)
    {L : ℕ} (hL : 1 ≤ L) (i : ℕ) (hi : (pr.m * L : ℝ) / 3 < (i : ℝ) * L)
    (ω : Config 1) (A B : FullWalk L pr.m) {y z : ℤ}
    (pA : (latticeGraph 1).Walk (cutSite L 0 A.y₀) (cutSite L i y))
    (pB : (latticeGraph 1).Walk (cutSite L 0 B.y₀) (cutSite L i z))
    (qA : (latticeGraph 1).Walk (cutSite L i y) (cutSite L pr.m A.y₁))
    (qB : (latticeGraph 1).Walk (cutSite L i z) (cutSite L pr.m B.y₁))
    (hA : A.walk = pA.append qA) (hB : B.walk = pB.append qB)
    (hqA : IsLayeredWalk L i pr.m qA) (hqB : IsLayeredWalk L i pr.m qB)
    (hdisj : Disjoint (walkEdgeSet pA) (walkEdgeSet pB)) (s : ℝ)
    (hcA : pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω A.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω + (s : EReal))
    (hcB : pricedCost μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω B.walk ≤
      layeredValue μ tq L 0 pr.m (lateCombinedPrice pr) (fun _ => 0) ω + (s : EReal)) :
    ω ∈ lateBad μ tq L pr s := by
  intro hg
  obtain ⟨e, heA, heB, _, hmid⟩ := hg A B hcA hcB
  have hh := hmid.trans_lt hi
  exact Set.disjoint_left.mp hdisj
    (late_mem_prefix_of_midpoint hL pA qA hqA (hA ▸ heA) hh)
    (late_mem_prefix_of_midpoint hL pB qB hqB (hB ▸ heB) hh)

/-- The selected walks have disjoint prefixes before their first common cut. -/
theorem late_lex_disjoint_prefixes (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem)
    (ω : RSample) {L : ℕ} (hL : 1 ≤ L) (A B : FullWalk L pr.m)
    (hA : IsLexOptimal μ t L pr .A ω A) (hB : IsLexOptimal μ t L pr .B ω B)
    (ha : A.y₀ ∈ pr.grp .A) (hb : B.y₀ ∈ pr.grp .B)
    (hu : ∃! W : FullWalk L pr.m, IsLexOptimal μ t L pr .A ω W)
    (i : ℕ) (hcuts : ∀ c : ℕ, c ≤ i → walkCutHeight L c A.walk ≠ walkCutHeight L c B.walk)
    {y z : ℤ} (pA : (latticeGraph 1).Walk (cutSite L 0 A.y₀) (cutSite L i y))
    (pB : (latticeGraph 1).Walk (cutSite L 0 B.y₀) (cutSite L i z))
    (qA : (latticeGraph 1).Walk (cutSite L i y) (cutSite L pr.m A.y₁))
    (qB : (latticeGraph 1).Walk (cutSite L i z) (cutSite L pr.m B.y₁))
    (hpa : IsLayeredWalk L 0 i pA) (hA' : A.walk = pA.append qA)
    (hB' : B.walk = pB.append qB) :
    Disjoint (walkEdgeSet pA) (walkEdgeSet pB) := by
  refine Set.disjoint_left.mpr fun e heA heB => ?_
  have hLayer := late_edge_layer hpa heA
  have heA' : e ∈ walkEdgeSet A.walk := by
    change (e : Sym2 (Vertex 1)) ∈ A.walk.edges
    rw [hA', Walk.edges_append]
    exact List.mem_append_left _ heA
  have heB' : e ∈ walkEdgeSet B.walk := by
    change (e : Sym2 (Vertex 1)) ∈ B.walk.edges
    rw [hB', Walk.edges_append]
    exact List.mem_append_left _ heB
  have h := late_cutHeight_eq_of_common_edge μ t pr ω hL A B hA hB ha hb hu heA' heB'
  let c := (layerOf L e + 1).toNat
  have hc : (c : ℤ) = layerOf L e + 1 := Int.toNat_of_nonneg (by omega)
  exact hcuts c (by omega) (hc.symm ▸ h)

end FPPCurvature
