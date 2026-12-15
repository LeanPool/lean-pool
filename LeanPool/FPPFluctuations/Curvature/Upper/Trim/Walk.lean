/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The retained segment of a walk crossing two adapted faces. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph
open scoped NNReal

private theorem upper_trim_exists_first_hit (f : Vertex 1 → ℤ) (b : ℤ)
    (hstep : ∀ {u v}, (latticeGraph 1).Adj u v → f v ≤ f u + 1)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (hu : f u ≤ b) (hv : b ≤ f v) :
    ∃ (x : Vertex 1) (l : (latticeGraph 1).Walk u x) (r : (latticeGraph 1).Walk x v),
      l.append r = p ∧ f x = b ∧ ∀ y ∈ l.support, y = x ∨ f y < b := by
  induction p with
  | nil =>
    exact ⟨_, .nil, .nil, rfl, le_antisymm hu hv, fun y hy =>
      Or.inl (List.mem_singleton.mp hy)⟩
  | @cons u w v huw p ih =>
    by_cases h : f u = b
    · exact ⟨u, .nil, .cons huw p, rfl, h, fun y hy => Or.inl (List.mem_singleton.mp hy)⟩
    · have hlt : f u < b := lt_of_le_of_ne hu h
      obtain ⟨x, l, r, hr, hx, hl⟩ := ih (by have := hstep huw; omega) hv
      refine ⟨x, .cons huw l, r, ?_, hx, ?_⟩
      · change Walk.cons huw (l.append r) = _
        rw [hr]
      · intro y hy
        rw [Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inr hlt
        · exact hl y hy

private theorem upper_trim_adj_column_bounds {σ : ℤ} (hσ : |σ| ≤ 1) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    corColumn σ y ≤ corColumn σ x + 1 ∧ -corColumn σ y ≤ -corColumn σ x + 1 := by
  have hr := le_max_left (corColumn σ (y - x)).natAbs ((y - x).2 0).natAbs
  rw [← corRadius, corRadius_eq_one_of_adj hσ h, corColumn_sub] at hr
  have hi : |corColumn σ y - corColumn σ x| ≤ 1 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hr
  have hb := abs_le.mp hi
  omega

/-- The first hit of the terminal face and the last hit of the initial face
before that hit delimit a walk using only strip edges. -/
theorem upper_trim_walk_split {σ a b : ℤ} (hσ : |σ| ≤ 1) (hab : a < b) {u v : Vertex 1}
    (hu : corColumn σ u = a) (hv : corColumn σ v = b)
    (p : (latticeGraph 1).Walk u v) (ω : Config 1) :
    ∃ (x y : Vertex 1) (l : (latticeGraph 1).Walk u x) (m : (latticeGraph 1).Walk x y)
      (r : (latticeGraph 1).Walk y v),
      corColumn σ x = a ∧ corColumn σ y = b ∧ x ∈ p.support ∧ y ∈ p.support ∧
        corWalkIn (corStripEdges σ a b) m ∧
        walkCost ω p = walkCost ω l + walkCost ω m + walkCost ω r := by
  obtain ⟨y, q, r, hqr, hy, hq⟩ := upper_trim_exists_first_hit (corColumn σ) b
    (fun h => (upper_trim_adj_column_bounds hσ h).1) p (by omega) hv.ge
  obtain ⟨x, s, t, hst, hx, hs⟩ := upper_trim_exists_first_hit (fun z => -corColumn σ z) (-a)
    (fun h => (upper_trim_adj_column_bounds hσ h).2) q.reverse (by omega) (by omega)
  have hx' : corColumn σ x = a := by omega
  have hm {w : Vertex 1} (hw : w ∈ s.reverse.support) : w ∈ q.support := by
    have hw' : w ∈ s.support := by simpa using hw
    have hw'' : w ∈ q.reverse.support := hst ▸ (s.mem_support_append_iff t).2 (Or.inl hw')
    simpa using hw''
  have hsupport {w : Vertex 1} (hw : w ∈ q.support) : w ∈ p.support :=
    hqr ▸ (q.mem_support_append_iff r).2 (Or.inl hw)
  have hbounds {w : Vertex 1} (hw : w ∈ s.reverse.support) :
      a ≤ corColumn σ w ∧ corColumn σ w ≤ b ∧ (corColumn σ w = a → w = x) ∧ (corColumn σ w = b → w =
      y) := by
    have hw' : w ∈ s.support := by simpa using hw
    rcases hs w hw' with rfl | ha <;> rcases hq w (hm hw) with rfl | hb <;>
      exact ⟨by omega, by omega, fun h => by first | rfl | omega,
        fun h => by first | rfl | omega⟩
  refine ⟨x, y, t.reverse, s.reverse, r, hx', hy,
    hsupport (hm s.reverse.start_mem_support), hsupport q.end_mem_support, ?_, ?_⟩
  · intro d hd
    have hf := hbounds (s.reverse.dart_fst_mem_support_of_mem_darts hd)
    have hg := hbounds (s.reverse.dart_snd_mem_support_of_mem_darts hd)
    change (∀ z ∈ d.edge, corInStrip σ a b z) ∧
      ¬ ∃ k ∈ ({a,b} : Set ℤ), ∀ z ∈ d.edge, corColumn σ z = k
    refine ⟨fun z hz => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact ⟨hf.1, hf.2.1⟩
      · exact ⟨hg.1, hg.2.1⟩
    · rintro ⟨k, hk, hface⟩
      have hd₁ := hface _ (Sym2.mem_mk_left d.fst d.snd)
      have hd₂ := hface _ (Sym2.mem_mk_right d.fst d.snd)
      apply d.adj.ne
      rcases Set.mem_insert_iff.mp hk with rfl | hk
      · exact (hf.2.2.1 hd₁).trans (hg.2.2.1 hd₂).symm
      · obtain rfl := Set.mem_singleton_iff.mp hk
        exact (hf.2.2.2 hd₁).trans (hg.2.2.2 hd₂).symm
  · have hcost : walkCost ω s + walkCost ω t = walkCost ω q := by
      rw [← walkCost_append, hst, walkCost_reverse]
    rw [← hqr, walkCost_append, walkCost_reverse, walkCost_reverse, ← hcost,
      add_comm (walkCost ω s) (walkCost ω t)]

end FPPCurvature
