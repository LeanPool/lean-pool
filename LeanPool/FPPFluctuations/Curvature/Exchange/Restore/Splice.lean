/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Exchange.Outside.Comparison
import Mathlib.Tactic.Ring
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Linarith

/-! Gluing the restored core to the original witnesses and reading its cut and edge data. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

private theorem restore_mem_walkEdgeSet_iff {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (x : Edge 1) : x ∈ walkEdgeSet p ↔ ∃ d ∈ p.darts, d.edge = x.val := by
  change x.val ∈ p.edges ↔ _
  rw [Walk.edges_eq_map_darts, List.mem_map]

private theorem restore_walkEdgeSet_append {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w) (x : Edge 1) :
    x ∈ walkEdgeSet (p.append q) ↔ x ∈ walkEdgeSet p ∨ x ∈ walkEdgeSet q := by
  simp only [restore_mem_walkEdgeSet_iff, Walk.darts_append, List.mem_append]
  aesop

private theorem restore_layer_bounds_of_mem_walkEdgeSet {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p) {x : Edge 1}
    (hx : x ∈ walkEdgeSet p) : a ≤ layerOf L x ∧ layerOf L x < b := by
  obtain ⟨d, hd, he⟩ := (restore_mem_walkEdgeSet_iff p x).mp hx
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = x := Subtype.ext he
  rw [← he']
  exact (hp.1 _ hd).2

/-- A layered walk contains no edge outside its layer interval. -/
theorem restore_not_mem_walkEdgeSet_of_layer {L : ℕ} {a b : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L a b p) {x : Edge 1}
    (hx : layerOf L x < a ∨ b ≤ layerOf L x) : x ∉ walkEdgeSet p := by
  intro hx'
  have hh := restore_layer_bounds_of_mem_walkEdgeSet hp hx'
  omega

/-- Edges whose layer is in the middle interval of a three-piece walk can only occur in its
middle piece. This holds for repeated traversals as well. -/
theorem restore_mem_core_iff {L : ℕ} {a b c d : ℤ} {u v w z : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (s : (latticeGraph 1).Walk w z) (hp : IsLayeredWalk L a b p)
    (hs : IsLayeredWalk L c d s) {x : Edge 1} (hxb : b ≤ layerOf L x) (hxc : layerOf L x < c) :
    x ∈ walkEdgeSet ((p.append q).append s) ↔ x ∈ walkEdgeSet q := by
  rw [restore_walkEdgeSet_append, restore_walkEdgeSet_append]
  have hn₁ : x ∉ walkEdgeSet p :=
    fun hx => (restore_layer_bounds_of_mem_walkEdgeSet hp hx).2.not_ge hxb
  have hn₂ : x ∉ walkEdgeSet s :=
    fun hx => hxc.not_ge (restore_layer_bounds_of_mem_walkEdgeSet hs hx).1
  simp only [hn₁, hn₂, false_or, or_false]

/-- The two bands of an option are read from different pieces. At a band in the prefix
interval the suffix contributes no edge, and at a band in the suffix interval the prefix
contributes no edge. -/
theorem restore_option_edge_membership {L d m i : ℕ} {κ : OptionKind}
    (W : OptionWalk L d m i κ) {a b c f : ℤ} {u v w z : Vertex 1}
    (pre : (latticeGraph 1).Walk (cutSite L 0 W.y₀) u)
    (left : (latticeGraph 1).Walk u v)
    (preTail : (latticeGraph 1).Walk v (cutSite L i W.y₁))
    (postHead : (latticeGraph 1).Walk (cutSite L (i + 1) (W.y₂ - boolShift d κ.dispNext)) w)
    (right : (latticeGraph 1).Walk w z)
    (post : (latticeGraph 1).Walk z (cutSite L m W.y₃))
    (hl : W.pre = (pre.append left).append preTail)
    (hr : W.post = (postHead.append right).append post)
    (hpre : IsLayeredWalk L 0 a pre) (hpreTail : IsLayeredWalk L b i preTail)
    (hpostHead : IsLayeredWalk L (i + 1) c postHead) (hpost : IsLayeredWalk L f m post)
    (hb : b ≤ i) (hc : (i : ℤ) ≤ c) :
    (∀ x, a ≤ layerOf L x → layerOf L x < b →
      ((x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post) ↔ x ∈ walkEdgeSet left)) ∧
    (∀ x, c ≤ layerOf L x → layerOf L x < f →
      ((x ∈ walkEdgeSet W.pre ∨ x ∈ walkEdgeSet W.post) ↔ x ∈ walkEdgeSet right)) := by
  constructor
  · intro x hxa hxb
    have hh : layerOf L x < (i : ℤ) + 1 := by omega
    rw [or_iff_left (restore_not_mem_walkEdgeSet_of_layer W.post_layered (Or.inl hh)), hl]
    exact restore_mem_core_iff _ _ _ hpre hpreTail hxa hxb
  · intro x hxc hxf
    rw [or_iff_right (restore_not_mem_walkEdgeSet_of_layer W.pre_layered (Or.inr (hc.trans hxc))),
    hr]
    exact restore_mem_core_iff _ _ _ hpostHead hpost hxc hxf

/-- If the appended suffix is in layers at or after the requested cut, the transition
site comes from the prefix. -/
theorem restore_cutPoint_append_prefix {L : ℕ} {a b c : ℤ} {u v w : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (q : (latticeGraph 1).Walk v w)
    (hq : IsLayeredWalk L a b q) (hc : c ≤ a) :
    cutPoint L c (p.append q) = cutPoint L c p := by
  have hfind : cutIndex L c p ≤ p.length := sep_cutIndex_le_length _ _
  have hidx : cutIndex L c (p.append q) = cutIndex L c p := by
    unfold cutIndex
    rw [Walk.darts_append, List.findIdx_append]
    split
    · rfl
    · rename_i h
      have hzero : cutIndex L c q = 0 := by
        unfold cutIndex
        cases he : q.darts with
        | nil => rfl
        | cons d ds =>
          rw [List.findIdx_cons]
          have hd : d ∈ q.darts := by rw [he]; exact List.mem_cons_self
          simp only [decide_eq_true (hc.trans (hq.1 d hd).2.1), ite_true]
      change ¬ cutIndex L c p < p.darts.length at h
      rw [← Walk.length_darts] at hfind
      have heq : cutIndex L c p = p.darts.length := le_antisymm hfind (Nat.le_of_not_gt h)
      change cutIndex L c q + p.darts.length = cutIndex L c p
      rw [hzero, zero_add, heq]
  rw [cutPoint, hidx, Walk.getVert_append', ite_eq_left hfind, cutPoint]

/-- Attaching the original witness tails preserves every property stated on the core's support
or its layer interval, and adds just the two priced witness tails to the connector cost. -/
theorem restore_splice_witnesses {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (pr : LayerProblem) (J : Cls) (o : Site)
    (ω : RSample) (π : Cls → FullWalk L pr.m) {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ pr.m)
    (hstart : (π J).y₀ ∈ pr.grp J)
    (hbot : levelMin μ t L pr J (primaryField ω) ≠ ⊥)
    (htop : levelMin μ t L pr J (primaryField ω) ≠ ⊤)
    (q : (latticeGraph 1).Walk (cutSite L a (walkCutHeight L a (π J).walk))
      (cutSite L b (walkCutHeight L b (π .A).walk))) (hq : IsLayeredWalk L a b q) :
    ∃ R : FullWalk L pr.m,
      (∀ x ∈ R.walk.support, x ∈ (π J).walk.support ∨ x ∈ q.support ∨ x ∈ (π .A).walk.support) ∧
      (∀ x, a ≤ layerOf L x → layerOf L x < b → (x ∈ walkEdgeSet R.walk ↔ x ∈ walkEdgeSet q)) ∧
      (∀ c : ℤ, a ≤ c → c ≤ b → cutPoint L c R.walk = cutPoint L c q) ∧
      fullValue μ t L pr J (primaryField ω) R =
        levelMin μ t L pr J (primaryField ω) +
          ((witX μ t L pr o ω π J a + witZ μ t L pr o ω π .A b +
            kernelCost μ t (primaryField ω) q : ℝ) : EReal) := by
  obtain ⟨p, p', hJ, hp, hp'⟩ :=
    exists_append_walkCutHeight hL ha (hab.trans hb) (π J).walk (π J).layered
  obtain ⟨s', s, hA, hs', hs⟩ :=
    exists_append_walkCutHeight hL (ha.trans hab) hb (π .A).walk (π .A).layered
  let R : FullWalk L pr.m := ⟨(π J).y₀, (π .A).y₁, (p.append q).append s,
    (hp.append ha hab hq).append (ha.trans hab) hb hs⟩
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ ((p.append q).append s).support at hx
    simp only [Walk.mem_support_append_iff] at hx
    rcases hx with (h | h) | h
    · exact Or.inl (hJ ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hA ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inr h)))
  · exact fun _ hxa hxb => restore_mem_core_iff p q s hp hs hxa hxb
  · intro c hac hcb
    change cutPoint L c ((p.append q).append s) = cutPoint L c q
    rw [← Walk.append_assoc, sep_cutPoint_append_suffix _ _ hp hac]
    exact restore_cutPoint_append_prefix _ _ hs hcb
  · have hpre := outside_witPrefix_append μ t J (primaryField ω) (π J) p p' hp hp' hJ
    have hsuf := sep_witSuffix_append μ t (primaryField ω) (π .A) s' s hs' hs hA
    have hstartR : R.y₀ ∈ pr.grp J := hstart
    rw [sep_fullValue_coe _ _ _ _ _ _ hstartR, ← EReal.coe_toReal htop hbot,
      ← EReal.coe_add]
    apply congrArg ((↑) : ℝ → EReal)
    simp only [sepRealValue, R, sep_kernelCost_append, witX, witZ, hpre, hsuf]
    ring

/-- Concatenating the three replacements with the two retained portions and the right join
preserves the retained portions in their layers. The two central transition sites can be read
from the short crossing. -/
theorem restore_connector_splice {L : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {a b n p d u v : ℤ} (hab : a ≤ b) (hbn : b ≤ n) (hnp : n ≤ p)
    (hpd : p ≤ d) (hdu : d ≤ u) (huv : u ≤ v)
    {ya yb yn yp yd yu yv : ℤ}
    (start : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
    (left : (latticeGraph 1).Walk (cutSite L b yb) (cutSite L n yn))
    (short : (latticeGraph 1).Walk (cutSite L n yn) (cutSite L p yp))
    (adjust : (latticeGraph 1).Walk (cutSite L p yp) (cutSite L d yd))
    (right : (latticeGraph 1).Walk (cutSite L d yd) (cutSite L u yu))
    (finish : (latticeGraph 1).Walk (cutSite L u yu) (cutSite L v yv))
    (hstart : IsLayeredWalk L a b start) (hleft : IsLayeredWalk L b n left)
    (hshort : IsLayeredWalk L n p short) (hadjust : IsLayeredWalk L p d adjust)
    (hright : IsLayeredWalk L d u right) (hfinish : IsLayeredWalk L u v finish) :
    ∃ core : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L v yv),
      IsLayeredWalk L a v core ∧
      (∀ x ∈ core.support, x ∈ start.support ∨ x ∈ left.support ∨ x ∈ short.support ∨
        x ∈ adjust.support ∨ x ∈ right.support ∨ x ∈ finish.support) ∧
      (∀ x, b ≤ layerOf L x → layerOf L x < n → (x ∈ walkEdgeSet core ↔ x ∈ walkEdgeSet left)) ∧
      (∀ x, d ≤ layerOf L x → layerOf L x < u → (x ∈ walkEdgeSet core ↔ x ∈ walkEdgeSet right)) ∧
      (∀ c : ℤ, n ≤ c → c ≤ p → cutPoint L c core = cutPoint L c short) ∧
      walkCutHeight L n core = yn ∧
      kernelCost μ t ω core =
        kernelCost μ t ω start + kernelCost μ t ω left + kernelCost μ t ω short +
          kernelCost μ t ω adjust + kernelCost μ t ω right + kernelCost μ t ω finish := by
  let pre := start.append left
  let after := (adjust.append right).append finish
  let core := (pre.append short).append after
  have hpre : IsLayeredWalk L a n pre := hstart.append hab hbn hleft
  have hbefore := hpre.append (hab.trans hbn) hnp hshort
  have hafter : IsLayeredWalk L p v after :=
    (hadjust.append hpd hdu hright).append (hpd.trans hdu) huv hfinish
  have hcore := hbefore.append (hab.trans (hbn.trans hnp)) (hpd.trans (hdu.trans huv)) hafter
  refine ⟨core, hcore, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa only [core, pre, after, Walk.mem_support_append_iff, or_assoc] using hx
  · intro x hxb hxn
    have hpost := hshort.append hnp (hpd.trans (hdu.trans huv)) hafter
    have he : core = (start.append left).append (short.append after) := Walk.append_assoc .. |>.symm
    rw [he]
    exact restore_mem_core_iff _ _ _ hstart hpost hxb hxn
  · intro x hxd hxu
    have he : core = (((pre.append short).append adjust).append right).append finish := by
      simp only [core, after, Walk.append_assoc]
    rw [he]
    exact restore_mem_core_iff _ _ _ (hbefore.append (hab.trans (hbn.trans hnp)) hpd hadjust)
      hfinish hxd hxu
  · intro c hnc hcp
    have he : core = pre.append (short.append after) := (Walk.append_assoc ..).symm
    rw [he, sep_cutPoint_append_suffix _ _ hpre hnc]
    exact restore_cutPoint_append_prefix _ _ hafter hcp
  · have he : core = pre.append (short.append after) := (Walk.append_assoc ..).symm
    rw [he]
    exact walkCutHeight_eq_of_append hL _ _ hpre
      (hshort.append hnp (hpd.trans (hdu.trans huv)) hafter)
  · simp only [core, pre, after, sep_kernelCost_append]
    ring

end FPPCurvature
