/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkIndices
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A visiting dart's endpoints need only a single-step enlargement of the box bounds. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem hit_lineOffset_step (t : ℝ) (O x y : Vertex 1) (ht : |t| ≤ 1)
    (hxy : (latticeGraph 1).Adj x y) :
    |lineOffset t 0 (x - O) - lineOffset t 0 (y - O)| ≤ 1 := by
  have hdist : |(x.1 : ℝ) - y.1| + |(x.2 0 : ℝ) - y.2 0| = 1 := by
    exact_mod_cast (FPPLattice.latticeGraph_adj_iff x y).mp hxy
  have he : lineOffset t 0 (x - O) - lineOffset t 0 (y - O) =
      (x.2 0 : ℝ) - y.2 0 - t * ((x.1 : ℝ) - y.1) := by
    simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero]
    ring
  rw [he, sub_eq_add_neg]
  calc
    _ ≤ |(x.2 0 : ℝ) - y.2 0| + |-(t * ((x.1 : ℝ) - y.1))| := abs_add_le _ _
    _ ≤ 1 := by
      rw [abs_neg, abs_mul]
      have h := mul_le_mul_of_nonneg_right ht (abs_nonneg ((x.1 : ℝ) - y.1))
      linarith only [h, hdist]

private theorem hit_lineOffset_from_midpoint (t : ℝ) (O : Vertex 1) (ht : |t| ≤ 1)
    (e : Edge 1) (x : Vertex 1) (hx : x ∈ (e : Sym2 (Vertex 1))) :
    |lineOffset t 0 (x - O) - relHeight t O (edgeMidpoint e)| ≤ 1 / 2 := by
  obtain ⟨pair, hp⟩ := e
  induction pair using Sym2.ind with
  | mk u v =>
    have hadj : (latticeGraph 1).Adj u v := hp
    have hc : relHeight t O (edgeMidpoint (⟨s(u, v), hp⟩ : Edge 1)) =
        (lineOffset t 0 (u - O) + lineOffset t 0 (v - O)) / 2 := by
      change ((↑(u.2 0 + v.2 0 : ℤ) : ℝ) / 2 - (O.2 0 : ℝ)) -
        t * ((↑(u.1 + v.1 : ℤ) : ℝ) / 2 - (O.1 : ℝ)) = _
      simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, Int.cast_add,
        sub_zero]
      ring
    rw [hc]
    rcases Sym2.mem_iff.mp hx with he | he
    · subst x
      have h := hit_lineOffset_step t O u v ht hadj
      rw [show lineOffset t 0 (u - O) -
        (lineOffset t 0 (u - O) + lineOffset t 0 (v - O)) / 2 =
        (lineOffset t 0 (u - O) - lineOffset t 0 (v - O)) / 2 by ring, abs_div]
      norm_num
      linarith only [h]
    · subst x
      have h := hit_lineOffset_step t O v u ht hadj.symm
      rw [show lineOffset t 0 (v - O) -
        (lineOffset t 0 (u - O) + lineOffset t 0 (v - O)) / 2 =
        (lineOffset t 0 (v - O) - lineOffset t 0 (u - O)) / 2 by ring, abs_div]
      norm_num
      linarith only [h]

/-- Row visit marks satisfy the time bound of the union of the row bands and the enlarged height
bound of the boxes. This applies to the endpoint outside the box as well as the visiting vertex. -/
theorem hit_markedDart_bounds (μ : PtNorm 1) (t r D : ℝ) (L d : ℕ) (o : Site) (s : ℤ)
    (hL : 1 ≤ L) (hr : 0 < r) (hs : 2 * r = (s : ℝ) * L) (ht : |t| ≤ 1)
    (hW : 1 ≤ scaleW μ r t) (box : Fin 4 → Set (Vertex 1))
    (hbox : ∀ i, ∀ e ∈ edgesWithin L (box i),
      e ∈ layerBand L ((o.1 : ℤ) - s) ((o.1 : ℤ) + s) ∧
        |relHeight t (siteVertex L d o) (edgeMidpoint e)| < (D - 1) * scaleW μ r t)
    (dart : (latticeGraph 1).Dart) (hmark : hitMarkedDart L box dart)
    (x : Vertex 1) (hx : x ∈ dart.edge) :
    |scaledU (siteVertex L d o) r x| ≤ 2 ∧ |scaledY μ t (siteVertex L d o) r x| ≤ D + 2 := by
  obtain ⟨i, e, he, hj, heq, z, hz, hz', _⟩ := hmark
  let a : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
  let O := siteVertex L d o
  obtain ⟨⟨_, hlo, hhi⟩, hheight⟩ := hbox i e he
  have heq' : layerOf L a = layerOf L e := heq
  have hmem : InLayer L (layerOf L e) a := ⟨hj, heq'⟩
  obtain ⟨hleft, hright⟩ :=
    ((inLayer_iff_mem_stripEdgeSet hL _ a).mp hmem).1 x hx
  have hxl : ((o.1 : ℤ) - s) * L ≤ x.1 :=
    (mul_le_mul_of_nonneg_right hlo (Int.natCast_nonneg L)).trans hleft
  have hxr : x.1 ≤ ((o.1 : ℤ) + s) * L :=
    hright.trans (mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg L))
  have hcol : (O.1 : ℝ) = (o.1 : ℝ) * L := by
    simp only [O, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast]
  constructor
  · have hxl' : ((o.1 : ℝ) - s) * L ≤ (x.1 : ℝ) := by exact_mod_cast hxl
    have hxr' : (x.1 : ℝ) ≤ ((o.1 : ℝ) + s) * L := by exact_mod_cast hxr
    rw [scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr, Int.cast_sub, abs_le, hcol]
    exact ⟨by linarith only [hxl', hs], by linarith only [hxr', hs]⟩
  · have hW' : 0 < scaleW μ r t := by linarith only [hW]
    have hzmid := hit_lineOffset_from_midpoint t O ht e z hz'
    have hzx : |lineOffset t 0 (x - O) - lineOffset t 0 (z - O)| ≤ 1 := by
      change x ∈ s(dart.fst, dart.snd) at hx
      change z ∈ s(dart.fst, dart.snd) at hz
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hz with rfl | rfl
      · simp
      · exact hit_lineOffset_step t O dart.fst dart.snd ht dart.adj
      · exact hit_lineOffset_step t O dart.snd dart.fst ht dart.adj.symm
      · simp
    rw [scaledY, abs_div, abs_of_pos hW', div_le_iff₀ hW']
    have hsum : |lineOffset t 0 (x - O)| ≤ 1 + (1 / 2 + (D - 1) * scaleW μ r t) := by
      calc
        _ ≤ |lineOffset t 0 (x - O) - lineOffset t 0 (z - O)| + |lineOffset t 0 (z - O)| := by
          simpa only [sub_add_cancel] using abs_add_le
            (lineOffset t 0 (x - O) - lineOffset t 0 (z - O)) (lineOffset t 0 (z - O))
        _ ≤ 1 + (|lineOffset t 0 (z - O) - relHeight t O (edgeMidpoint e)| +
            |relHeight t O (edgeMidpoint e)|) := by
          apply add_le_add hzx
          simpa only [sub_add_cancel] using abs_add_le
            (lineOffset t 0 (z - O) - relHeight t O (edgeMidpoint e)) (relHeight t O (edgeMidpoint
            e))
        _ ≤ _ := add_le_add le_rfl (add_le_add hzmid hheight.le)
    linarith only [hsum, hW]

end FPPCurvature
