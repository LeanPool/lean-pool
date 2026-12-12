/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerCurveTraces
public import LeanPool.TopologyByExample.Theorems.MillerVerticalFibres

/-!
# Local graph curves separate the actual Miller continuum

The explicit inside and outside of a graph curve both meet a retained vertical
fibre. Thus these constructed curves separate the actual carrier, not only the
ambient plane. Countable avoidance and the dense graph traces are retained.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerPlane

open MillerGraphs

/-- A graph curve lying across one retained fibre separates the actual continuum. -/
theorem separatingSet_graphCurve_carrier (f g : C(ℝ, ℝ)) (hfg : ∀ x, f x < g x)
    {a b : ℝ} (x : cantorSet) (hx : (x : ℝ) ∈ Ioo a b)
    (hf : -1 < f x) (hg : g x < 1) :
    MillerTheory.SeparatingSet
      ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' graphCurve f g hfg a b) := by
  let e := verticalHomeomorph f g hfg
  let U := e '' (Ioo a b ×ˢ Ioo (0 : ℝ) 1)
  let V := e '' (Icc a b ×ˢ Icc (0 : ℝ) 1)ᶜ
  have hU : IsOpen U := e.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  have hV : IsOpen V := e.isOpenMap _ (isClosed_Icc.prod isClosed_Icc).isOpen_compl
  have hdis : Disjoint U V := by
    apply Disjoint.image _ e.injective.injOn (subset_univ _) (subset_univ _)
    apply disjoint_left.mpr
    intro p hp hpn
    exact hpn ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hcover : U ∪ V = (graphCurve f g hfg a b)ᶜ := by
    rw [← image_union]
    have hset : (Ioo a b ×ˢ Ioo (0 : ℝ) 1) ∪ (Icc a b ×ˢ Icc (0 : ℝ) 1)ᶜ =
        (rectangleFrame a b)ᶜ := by
      ext p
      simp only [rectangleFrame, mem_union, mem_compl_iff, mem_sdiff]
      tauto
    rw [hset]
    exact e.toEquiv.image_compl _
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
    hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val,
    hdis.preimage Subtype.val, ?_, ?_, ?_⟩
  · let y : VerticalHeight := ⟨(f x + g x) / 2, by
      have h := hfg x
      constructor <;> linarith⟩
    refine ⟨verticalPoint x y, ?_⟩
    change ((x : ℝ), (f x + g x) / 2) ∈ U
    refine ⟨((x : ℝ), 1 / 2), ⟨hx, by norm_num⟩, ?_⟩
    apply Prod.ext
    · rfl
    · change f x + (g x - f x) * (1 / 2) = (f x + g x) / 2
      ring
  · refine ⟨verticalPoint x ⟨-1, by norm_num⟩, ?_⟩
    change ((x : ℝ), (-1 : ℝ)) ∈ V
    refine ⟨e.symm ((x : ℝ), -1), ?_, e.apply_symm_apply _⟩
    intro hp
    have hnonneg := hp.2.1
    change 0 ≤ (-1 - f x) / (g x - f x) at hnonneg
    have hneg : (-1 - f x) / (g x - f x) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr (hfg x))
    exact (not_le_of_gt hneg) hnonneg
  · rw [← preimage_union, hcover, preimage_compl]

/-- Countably avoiding graph curves in a Cantor window also separate the actual carrier. -/
theorem exists_avoiding_local_curve {C : Set ℝ} (hC : IsClosed C) (hCne : C.Nonempty)
    (hCC : C ⊆ cantorSet) [CompactSpace C] [ZeroDimensionalSpace C]
    (T : Set (C × ℝ)) (hTc : T.Countable) (H : Set (ℝ × ℝ)) (hH : H.Countable)
    (hdis : ∀ p ∈ T, ((p.1 : ℝ), p.2) ∉ H) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hCab : C ⊆ Ioo a b)
    (haH : a ∉ Prod.fst '' H) (hbH : b ∉ Prod.fst '' H)
    (hc : -1 ≤ c) (hd : d ≤ 1)
    (hT : {p : C × ℝ | p.2 ∈ Ioo c d} ⊆ closure T) :
    ∃ F G : C(ℝ, ℝ), ∃ hfg : ∀ x, F x < G x,
      let J := graphCurve F G hfg a b
      IsCompact J ∧ MillerTheory.SeparatingSet J ∧
        MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' J) ∧
        Disjoint J H ∧ J ⊆ Icc a b ×ˢ Ioo c d ∧
        (∀ x ∈ C, ∀ y, (x, y) ∈ J ↔ y = F x ∨ y = G x) ∧
        Dense {x : C | (x, F x) ∈ T} ∧ Dense {x : C | (x, G x) ∈ T} := by
  obtain ⟨F, G, hfg, hJc, hJs, hJH, hJsub, hJf, hF, hG⟩ :=
    exists_avoiding_graph_curve hC hCne T hTc H hH hdis hab hcd hCab haH hbH hT
  refine ⟨F, G, hfg, hJc, hJs, ?_, hJH, hJsub, hJf, hF, hG⟩
  obtain ⟨x, hx⟩ := hCne
  have hxI := hCab hx
  have hf := (hJsub (lower_mem_graphCurve F G hfg ⟨hxI.1.le, hxI.2.le⟩)).2.1
  have hg := (hJsub (upper_mem_graphCurve F G hfg ⟨hxI.1.le, hxI.2.le⟩)).2.2
  exact separatingSet_graphCurve_carrier F G hfg ⟨x, hCC hx⟩ hxI
    (lt_of_le_of_lt hc hf) (lt_of_lt_of_le hg hd)

end TopologyByExample.MillerPlane
