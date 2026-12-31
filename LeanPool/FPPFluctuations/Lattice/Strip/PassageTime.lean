/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Deterministic bounds, metric inequalities, and locality of strip passage times. -/

public section

open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

/-- The strip is a subgraph: `T ≤ d` (intrinsic.tex l.176, the left inequality of eq. `strip`). -/
theorem passageTime_le_stripTime (a b : ℤ) (ω : Config 1) (u v : Vertex 1) :
    (passageTime ω u v : ℝ≥0∞) ≤ stripTime a b ω u v :=
  le_iInf₂ fun p _ => ENNReal.coe_le_coe.mpr (passageTime_le_walkCost ω p)

theorem stripTime_le_walkCost (a b : ℤ) (ω : Config 1) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk a b p) :
    stripTime a b ω u v ≤ walkCost ω p :=
  iInf₂_le p hp

theorem stripTime_lt_top {a b : ℤ} (hab : a + 2 ≤ b) (ω : Config 1) {u v : Vertex 1}
    (hu : InStrip a b u) (hv : InStrip a b v) : stripTime a b ω u v < ⊤ := by
  obtain ⟨p, hp, _, _⟩ := exists_isStripWalk_isPath_length_le hab hu hv
  exact (stripTime_le_walkCost a b ω p hp).trans_lt ENNReal.coe_lt_top

/-- The empty walk is admitted at every vertex, including vertices outside the strip. -/
theorem stripTime_self (a b : ℤ) (ω : Config 1) (u : Vertex 1) :
    stripTime a b ω u u = 0 := by
  refine le_antisymm ?_ bot_le
  exact stripTime_le_walkCost a b ω .nil (by simp [IsStripWalk])

/-- Between distinct vertices, an endpoint outside the strip rules out all strip walks. -/
theorem stripTime_eq_top_of_not_inStrip (a b : ℤ) (ω : Config 1) {u v : Vertex 1} (huv : u ≠ v)
    (h : ¬ (InStrip a b u ∧ InStrip a b v)) : stripTime a b ω u v = ⊤ := by
  have start_inStrip {x y : Vertex 1} (hxy : x ≠ y) (p : (latticeGraph 1).Walk x y)
      (hp : IsStripWalk a b p) : InStrip a b x := by
    cases p with
    | nil => exact (hxy rfl).elim
    | cons hxy' q =>
      have hfirst := hp ⟨_, hxy'⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)
      exact hfirst.1 _ (Sym2.mem_mk_left _ _)
  refine le_antisymm le_top (le_iInf₂ fun p hp => ?_)
  exact (h ⟨start_inStrip huv p hp, start_inStrip huv.symm p.reverse hp.reverse⟩).elim

private theorem stripTime_le_reverse (a b : ℤ) (ω : Config 1) (u v : Vertex 1) :
    stripTime a b ω u v ≤ stripTime a b ω v u := by
  refine le_iInf₂ fun p hp => ?_
  simpa only [walkCost_reverse] using stripTime_le_walkCost a b ω p.reverse hp.reverse

theorem stripTime_symm (a b : ℤ) (ω : Config 1) (u v : Vertex 1) :
    stripTime a b ω u v = stripTime a b ω v u :=
  le_antisymm (stripTime_le_reverse a b ω u v) (stripTime_le_reverse a b ω v u)

theorem stripTime_triangle (a b : ℤ) (ω : Config 1) (u v w : Vertex 1) :
    stripTime a b ω u w ≤ stripTime a b ω u v + stripTime a b ω v w := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun p hp q hq => ?_
  simpa only [walkCost_append, ENNReal.coe_add] using
    stripTime_le_walkCost a b ω (p.append q) (hp.append hq)

/-- The edge set grows when either face moves outwards. -/
theorem stripEdgeSet_mono {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    stripEdgeSet a b ⊆ stripEdgeSet a' b' := by
  intro e he
  refine ⟨fun x hx => ⟨ha.trans (he.1 x hx).1, (he.1 x hx).2.trans hb⟩, ?_⟩
  rintro ⟨c, hc, heq⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ (e : Sym2 (Vertex 1)) :=
    Sym2.inductionOn (motive := fun z => ∃ x, x ∈ z) e.val fun x y => ⟨x, Sym2.mem_mk_left x y⟩
  have hbounds := he.1 x hx
  have hcoord := heq x hx
  apply he.2
  refine ⟨c, ?_, heq⟩
  rcases hc with hc | hc
  · change c = a' at hc
    exact Or.inl (show c = a by omega)
  · change c = b' at hc
    exact Or.inr (show c = b by omega)

/-- A wider strip has smaller distances (its strip edges contain those of the narrower one). -/
theorem stripTime_anti {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') (ω : Config 1)
    (u v : Vertex 1) : stripTime a' b' ω u v ≤ stripTime a b ω u v :=
  le_iInf₂ fun p hp =>
    stripTime_le_walkCost a' b' ω p fun d hd => stripEdgeSet_mono ha hb (hp d hd)

/-- The strip passage time depends only on the strip field. -/
theorem stripTime_congr {a b : ℤ} {ω ω' : Config 1} (h : ∀ e ∈ stripEdgeSet a b, ω e = ω' e)
    (u v : Vertex 1) : stripTime a b ω u v = stripTime a b ω' u v := by
  unfold stripTime
  refine iInf_congr fun p => iInf_congr fun hp => ?_
  congr 1
  apply walkCost_congr
  intro e he
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  exact h e (hedge ▸ hp d hd)

end FPPLattice
