/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Partition
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Splice
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! The retained portions of the option core and their exact cut and edge data. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem restore_core_edges_append {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) (x : Edge 1) :
    x ∈ walkEdgeSet (p.append q) ↔ x ∈ walkEdgeSet p ∨ x ∈ walkEdgeSet q := by
  change x.val ∈ (p.append q).edges ↔ x.val ∈ p.edges ∨ x.val ∈ q.edges
  rw [Walk.edges_append, List.mem_append]

/-- Cut the incoming core at the witness anchor, the end of the left correction and the near
face of the hole. The middle piece carries the option's edges throughout the left band. -/
theorem restore_incoming_core_pieces {L : ℕ} (hL : 1 ≤ L)
    {i j a b n : ℤ} {u : Vertex 1} {y : ℤ}
    (p : (latticeGraph 1).Walk u (cutSite L j y)) (m : ℕ)
    (hpre : IsLayeredWalk L 0 a (p.take m)) (hpost : IsLayeredWalk L i j (p.drop m))
    (hcol : (p.getVert m).1 ≤ a * L) (hab : a ≤ b) (hbn : b ≤ n) (hnj : n ≤ j) :
    ∃ (ya yb yn : ℤ)
      (trim : (latticeGraph 1).Walk (p.getVert m) (cutSite L a ya))
      (first : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
      (keep : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
      (hole : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L j y)),
      p.drop m = trim.append (first.append (keep.append hole)) ∧
      IsLayeredWalk L i a trim ∧ IsLayeredWalk L a b first ∧
      IsLayeredWalk L b n keep ∧ IsLayeredWalk L n j hole ∧
      (∀ x, b ≤ layerOf L x → layerOf L x < n →
        (x ∈ walkEdgeSet p ↔ x ∈ walkEdgeSet keep)) ∧ walkCutHeight L n p = yn := by
  obtain ⟨ya, yb, yn, trim, first, keep, hole, hd, ht, hf, hk, hh, _, _, hcut⟩ :=
    restore_partition_three_cuts hL (p.drop m) hpost hcol hab hbn
      (mul_le_mul_of_nonneg_right hnj (Int.natCast_nonneg L))
  have he : p = (p.take m).append (trim.append (first.append (keep.append hole))) :=
    (Walk.append_take_drop_eq p m).symm.trans (congrArg ((p.take m).append ·) hd)
  refine ⟨ya, yb, yn, trim, first, keep, hole, hd, ht, hf, hk, hh, ?_, ?_⟩
  · intro x hb hn
    have h₁ := restore_not_mem_walkEdgeSet_of_layer hpre (Or.inr (hab.trans hb))
    have h₂ := restore_not_mem_walkEdgeSet_of_layer ht (Or.inr (hab.trans hb))
    have h₃ := restore_not_mem_walkEdgeSet_of_layer hf (Or.inr hb)
    have h₄ := restore_not_mem_walkEdgeSet_of_layer hh (Or.inl hn)
    exact (by
      conv_lhs => rw [he]
      simp only [restore_core_edges_append, h₁, h₂, h₃, h₄, false_or, or_false])
  · calc
      walkCutHeight L n p = walkCutHeight L n ((p.take m).append (p.drop m)) :=
        congrArg (fun q => walkCutHeight L n q) (Walk.append_take_drop_eq p m).symm
      _ = walkCutHeight L n (p.drop m) :=
        restore_height_append_suffix _ _ hpre (hab.trans hbn)
      _ = yn := hcut

/-- Cut the outgoing core at the far hole face, around the right band, and at the outgoing
witness anchor. The retained piece carries the option's edges throughout the right band. -/
theorem restore_outgoing_core_pieces {L : ℕ} (hL : 1 ≤ L)
    {i j m a b c d : ℤ} {v : Vertex 1} {y : ℤ}
    (p : (latticeGraph 1).Walk (cutSite L i y) v) (n : ℕ)
    (hpre : IsLayeredWalk L i j (p.take n)) (hpost : IsLayeredWalk L d m (p.drop n))
    (hia : i ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hcol : d * L ≤ (p.getVert n).1) :
    ∃ (ya yb yc yd : ℤ)
      (hole : (latticeGraph 1).Walk (cutSite L i y) (cutSite L a ya))
      (adjust : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
      (keep : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L c yc))
      (last : (latticeGraph 1).Walk (cutSite L c yc) (cutSite L d yd))
      (trim : (latticeGraph 1).Walk (cutSite L d yd) (p.getVert n)),
      p.take n = hole.append (adjust.append (keep.append (last.append trim))) ∧
      IsLayeredWalk L i a hole ∧ IsLayeredWalk L a b adjust ∧ IsLayeredWalk L b c keep ∧
      IsLayeredWalk L c d last ∧ IsLayeredWalk L d j trim ∧
      (∀ x, b ≤ layerOf L x → layerOf L x < c →
        (x ∈ walkEdgeSet p ↔ x ∈ walkEdgeSet keep)) ∧ walkCutHeight L a p = ya := by
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  obtain ⟨hole, tail, hp, hh, ht⟩ :=
    restore_split_at_cut hL (p.take n) hpre
      (mul_le_mul_of_nonneg_right hia hL₀)
      ((mul_le_mul_of_nonneg_right (hab.trans (hbc.trans hcd)) hL₀).trans hcol)
  obtain ⟨yb, yc, yd, adjust, keep, last, trim, he, ha, hk, hl, hr, _, _, _⟩ :=
    restore_partition_three_cuts hL tail ht
      (mul_le_mul_of_nonneg_right hab hL₀) hbc hcd hcol
  have hdecomp : p.take n = hole.append (adjust.append (keep.append (last.append trim))) :=
    hp.trans (congrArg (hole.append ·) he)
  refine ⟨_, yb, yc, yd, hole, adjust, keep, last, trim, hdecomp, hh, ha, hk, hl, hr, ?_, ?_⟩
  · intro x hb hc
    have h₁ := restore_not_mem_walkEdgeSet_of_layer hh (Or.inr (hab.trans hb))
    have h₂ := restore_not_mem_walkEdgeSet_of_layer ha (Or.inr hb)
    have h₃ := restore_not_mem_walkEdgeSet_of_layer hl (Or.inl hc)
    have h₄ := restore_not_mem_walkEdgeSet_of_layer hr (Or.inl (hc.trans_le hcd))
    have h₅ := restore_not_mem_walkEdgeSet_of_layer hpost (Or.inl (hc.trans_le hcd))
    have hs : p = (hole.append (adjust.append (keep.append (last.append trim)))).append (p.drop n)
    :=
      (Walk.append_take_drop_eq p n).symm.trans (congrArg (·.append (p.drop n)) hdecomp)
    conv_lhs => rw [hs]
    simp only [restore_core_edges_append, h₁, h₂, h₃, h₄, h₅, false_or, or_false]
  · calc
      walkCutHeight L a p = walkCutHeight L a ((p.take n).append (p.drop n)) :=
        congrArg (fun q => walkCutHeight L a q) (Walk.append_take_drop_eq p n).symm
      _ = walkCutHeight L a (p.take n) :=
        restore_height_append_prefix _ _ hpost (hab.trans (hbc.trans hcd))

end FPPCurvature
