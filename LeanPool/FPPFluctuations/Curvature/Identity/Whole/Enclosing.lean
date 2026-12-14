/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Indexed portions inside the canonical cut decomposition. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem whole_nil_of_equal_layers {L : ℕ} {a : ℤ} {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (hp : IsLayeredWalk L a a p) : p.Nil := by
  by_contra hn
  have hd : p.darts ≠ [] := by
    intro he
    apply hn
    rw [← Walk.length_eq_zero_iff, ← Walk.length_darts, he]
    rfl
  obtain ⟨d, h⟩ := List.exists_mem_of_ne_nil p.darts hd
  have hh := (hp.1 _ h).2
  exact (not_lt_of_ge hh.1 hh.2)

/-- An index whose column is strictly past the left cut and strictly before the right cut
belongs to the middle piece. At a boundary of the original walk the strict condition is
  unnecessary. -/
theorem whole_index_in_middle {L : ℕ} (hL : 1 ≤ L) {a b c d x y v w : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L a x) (cutSite L c v))
    (q : (latticeGraph 1).Walk (cutSite L c v) (cutSite L d w))
    (r : (latticeGraph 1).Walk (cutSite L d w) (cutSite L b y))
    (hp : IsLayeredWalk L a c p) (hr : IsLayeredWalk L d b r) (m : ℕ)
    (hm : m ≤ ((p.append q).append r).length)
    (hleft : a = c ∨ c * (L : ℤ) < (((p.append q).append r).getVert m).1)
    (hright : d = b ∨ (((p.append q).append r).getVert m).1 < d * (L : ℤ)) :
    p.length ≤ m ∧ m ≤ p.length + q.length := by
  constructor
  · rcases hleft with rfl | hleft
    · have hnil := whole_nil_of_equal_layers hp
      rw [Walk.length_eq_zero_iff.mpr hnil]
      exact Nat.zero_le _
    · by_contra! h
      rw [Walk.getVert_append, ite_eq_left (by rw [Walk.length_append]; omega),
        Walk.getVert_append, ite_eq_left h] at hleft
      have hnil : ¬p.Nil := fun hp' => by have := Walk.length_eq_zero_iff.mpr hp'; omega
      exact (not_le_of_gt hleft) (compact_walk_columns hL p hp hnil _ (p.getVert_mem_support m)).2
  · rcases hright with rfl | hright
    · have hnil := whole_nil_of_equal_layers hr
      simpa only [Walk.length_append, Walk.length_eq_zero_iff.mpr hnil, add_zero] using hm
    · by_contra! h
      rw [Walk.getVert_append, ite_eq_right (by rw [Walk.length_append]; omega)] at hright
      have hnil : ¬r.Nil := fun hr' => by
        have hzero := Walk.length_eq_zero_iff.mpr hr'
        rw [Walk.length_append, Walk.length_append, hzero, add_zero] at hm
        omega
      exact (not_le_of_gt hright) (compact_walk_columns hL r hr hnil _ (r.getVert_mem_support _)).1

/-- The vertex at an index in the middle piece, using its local index. -/
theorem whole_getVert_middle {x y u v : Vertex 1}
    (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v y) {m : ℕ}
    (hm : p.length ≤ m) (hm' : m ≤ p.length + q.length) :
    ((p.append q).append r).getVert m = q.getVert (m - p.length) := by
  rw [Walk.getVert_append', ite_eq_left (by rwa [Walk.length_append]), Walk.getVert_append,
    ite_eq_right (not_lt.mpr hm)]

/-- Segment costs agree after reindexing inside the middle piece. -/
theorem whole_segmentReduced_middle (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y u v : Vertex 1}
    (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v y) {i j : ℕ}
    (hi : p.length ≤ i) (hij : i ≤ j) (hj : j ≤ p.length + q.length) :
    segmentReduced μ t ω ((p.append q).append r) i j =
      segmentReduced μ t ω q (i - p.length) (j - p.length) := by
  rw [segmentReduced, segmentReduced, whole_getVert_middle p q r (hi.trans hij) hj,
    whole_getVert_middle p q r hi (hij.trans hj)]
  unfold segmentCost
  rw [Walk.darts_append, Walk.darts_append, List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by simpa only [Walk.length_darts] using hi), List.nil_append,
    Walk.length_darts, List.drop_append, List.take_append_of_le_length]
  · rw [show j - p.length - (i - p.length) = j - i by omega]
  · rw [List.length_drop, Walk.length_darts]
    omega

end FPPCurvature
