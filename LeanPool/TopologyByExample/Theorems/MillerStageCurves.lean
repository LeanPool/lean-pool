/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerFreshPoints
public import LeanPool.TopologyByExample.Theorems.MillerNoncomplete

/-!
# Constructed local curves and the actual Miller stage extension

A countable subset locally dense in a region of the actual continuum supplies the traces
for each compact Cantor window. The resulting curves separate the continuum,
have continuum many retained fibres and avoid a prescribed countable set.
Their trace properties discharge the hypotheses of the fresh-point theorem
for every closed connected separator missing the fixed dense set.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section
open Set Topology Cardinal

namespace TopologyByExample.MillerPlane

open MillerGraphs

/-- A constructed graph curve with dense traces in the specified plane set. -/
structure LocalCurve (Δ : Set (ℝ × ℝ)) where
  /-- The left cap longitude. -/
  left : ℝ
  /-- The right cap longitude. -/
  right : ℝ
  /-- The lower graph. -/
  lower : C(ℝ, ℝ)
  /-- The upper graph. -/
  upper : C(ℝ, ℝ)
  /-- The two graphs are strictly separated. -/
  separated : ∀ x, lower x < upper x
  /-- No retained fibre meets the left cap. -/
  leftOutside : left ∉ cantorSet
  /-- No retained fibre meets the right cap. -/
  rightOutside : right ∉ cantorSet
  /-- The horizontal window contains a Cantor coordinate. -/
  windowNonempty : (cantorWindow left right).Nonempty
  /-- The whole curve lies in the open retained height band. -/
  height : ∀ p ∈ graphCurve lower upper separated left right, p.2 ∈ Ioo (-1 : ℝ) 1
  /-- The lower graph has dense exact trace in the prescribed set. -/
  lowerTrace : Dense {x : cantorWindow left right | ((x : ℝ), lower x) ∈ Δ}
  /-- The upper graph has dense exact trace in the prescribed set. -/
  upperTrace : Dense {x : cantorWindow left right | ((x : ℝ), upper x) ∈ Δ}

namespace LocalCurve

variable {Δ : Set (ℝ × ℝ)}

/-- The literal plane curve determined by the two graphs and caps. -/
def curve (J : LocalCurve Δ) : Set (ℝ × ℝ) :=
  graphCurve J.lower J.upper J.separated J.left J.right

/-- The literal curve is compact. -/
theorem isCompact_curve (J : LocalCurve Δ) : IsCompact J.curve :=
  isCompact_graphCurve _ _ _ _ _

/-- The curve separates the actual continuum. -/
theorem separating_carrier (J : LocalCurve Δ) :
    MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve) := by
  obtain ⟨x, hx⟩ := J.windowNonempty
  have hxi := cantorWindow_subset_Ioo J.leftOutside J.rightOutside hx
  apply separatingSet_graphCurve_carrier _ _ _ ⟨x, hx.1⟩ hxi
  · exact (J.height _ (lower_mem_graphCurve _ _ _ hx.2)).1
  · exact (J.height _ (upper_mem_graphCurve _ _ _ hx.2)).2

/-- The window has continuum many retained vertical fibres. -/
theorem cardinal_window (J : LocalCurve Δ) : #(cantorWindow J.left J.right) = 𝔠 :=
  cardinal_cantorWindow J.leftOutside J.rightOutside J.windowNonempty

/-- Each retained fibre has at most two intersections with the curve. -/
theorem countable_fibre (J : LocalCurve Δ) (x : cantorSet) :
    {y : ℝ | ((x : ℝ), y) ∈ J.curve}.Countable := by
  apply ((countable_singleton (J.upper x)).insert (J.lower x)).mono
  intro y hy
  have h := ((mem_graphCurve_iff_of_ne_caps J.lower J.upper J.separated
    (fun he : (x : ℝ) = J.left ↦ J.leftOutside (he ▸ x.property))
    (fun he : (x : ℝ) = J.right ↦ J.rightOutside (he ▸ x.property))).mp hy).2
  exact h.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr h)

/-- A closed set missing the fixed trace set has nowhere-dense curve-intersection projection. -/
theorem nowhereDense_projection (J : LocalCurve Δ) {B : Set (ℝ × ℝ)}
    (hB : IsClosed B) (hBΔ : Disjoint B Δ) :
    IsNowhereDense {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ J.curve ∩ B} :=
  isNowhereDense_global_curve_projection J.leftOutside J.rightOutside
    ((fun p : cantorWindow J.left J.right × ℝ ↦ ((p.1 : ℝ), p.2)) ⁻¹' Δ)
    J.lower J.upper J.separated J.lowerTrace J.upperTrace hB
    (fun _ hp hb ↦ hBΔ.notMem_of_mem_left hb hp)

/-- Enlarging the prescribed trace set preserves the constructed geometric data. -/
def mono {Δ' : Set (ℝ × ℝ)} (J : LocalCurve Δ) (h : Δ ⊆ Δ') : LocalCurve Δ' where
  left := J.left
  right := J.right
  lower := J.lower
  upper := J.upper
  separated := J.separated
  leftOutside := J.leftOutside
  rightOutside := J.rightOutside
  windowNonempty := J.windowNonempty
  height := J.height
  lowerTrace := J.lowerTrace.mono (fun _ hx ↦ h hx)
  upperTrace := J.upperTrace.mono (fun _ hx ↦ h hx)

/-- Enlarging the trace set leaves the literal curve unchanged. -/
@[simp] theorem curve_mono {Δ' : Set (ℝ × ℝ)} (J : LocalCurve Δ) (h : Δ ⊆ Δ') :
    (J.mono h).curve = J.curve := rfl

end LocalCurve

/-- Inclusion of an exterior-endpoint window into Cantor space is open embedded. -/
theorem isOpenEmbedding_cantorWindow {a b : ℝ} (ha : a ∉ cantorSet) (hb : b ∉ cantorSet) :
    Topology.IsOpenEmbedding (fun x : cantorWindow a b ↦ (⟨x, x.property.1⟩ : cantorSet)) := by
  let j : cantorWindow a b → cantorSet := fun x ↦ ⟨x, x.property.1⟩
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _) continuous_subtype_val Topology.IsEmbedding.subtypeVal
  refine ⟨hj, ?_⟩
  have he : range j = (Subtype.val : cantorSet → ℝ) ⁻¹' Ioo a b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact cantorWindow_subset_Ioo ha hb y.property
    · intro hx
      exact ⟨⟨x, x.property, hx.1.le, hx.2.le⟩, rfl⟩
  rw [he]
  exact isOpen_Ioo.preimage continuous_subtype_val

/-- Local density in the actual carrier supplies the prescribed traces in a smaller window. -/
theorem local_trace_in_window {δ : Set carrier} {a b l r c d : ℝ}
    (ha : a ∉ cantorSet) (hb : b ∉ cantorSet)
    (hC : cantorWindow a b ⊆ Ioo l r) (hc : -1 ≤ c) (hd : d ≤ 1)
    (hδ : ∀ p : carrier, p.val ∈ Ioo l r ×ˢ Ioo c d → p ∈ closure δ) :
    {p : cantorWindow a b × ℝ | p.2 ∈ Ioo c d} ⊆
      closure ((fun p : cantorWindow a b × ℝ ↦ ((p.1 : ℝ), p.2)) ⁻¹'
        ((Subtype.val : carrier → ℝ × ℝ) '' δ)) := by
  let j : cantorWindow a b → cantorSet := fun x ↦ ⟨x, x.property.1⟩
  let f : cantorWindow a b × OpenVerticalHeight → carrier :=
    openVerticalPoint ∘ Prod.map j id
  have hf : IsOpenMap f := isOpenEmbedding_openVerticalPoint.isOpenMap.comp
    ((isOpenEmbedding_cantorWindow ha hb).isOpenMap.prodMap (Homeomorph.refl _).isOpenMap)
  let e : cantorWindow a b × OpenVerticalHeight → cantorWindow a b × ℝ :=
    Prod.map id Subtype.val
  have he : Continuous e := continuous_id.prodMap continuous_subtype_val
  intro p hp
  let z : cantorWindow a b × OpenVerticalHeight :=
    (p.1, ⟨p.2, lt_of_le_of_lt hc hp.1, lt_of_lt_of_le hp.2 hd⟩)
  have hz : f z ∈ closure δ := hδ (f z) ⟨hC p.1.property, hp⟩
  have hm := mem_closure_image he.continuousAt (hf.preimage_closure_subset_closure_preimage hz)
  apply closure_mono (s := e '' (f ⁻¹' δ)) _ hm
  rintro q ⟨z, hz, rfl⟩
  exact ⟨f z, hz, rfl⟩

/-- Construct an actual local curve inside any prescribed rectangle meeting a retained fibre. -/
theorem exists_localCurve {δ : Set carrier} (hδc : δ.Countable)
    {H : Set (ℝ × ℝ)} (hH : H.Countable)
    (hδH : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ) H)
    (x : cantorSet) {l r c d : ℝ} (hl : l < (x : ℝ)) (hr : (x : ℝ) < r)
    (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hδ : ∀ p : carrier, p.val ∈ Ioo l r ×ˢ Ioo c d → p ∈ closure δ) :
    ∃ J : LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' δ),
      Disjoint J.curve H ∧ J.curve ⊆ Ioo l r ×ˢ Ioo c d := by
  obtain ⟨a, b, hla, hax, hxb, hbr, ha, hb, haH, hbH, hxC⟩ :=
    exists_cantorWindow x.property hl hr (hH.image Prod.fst)
  let C := cantorWindow a b
  let Δ := (Subtype.val : carrier → ℝ × ℝ) '' δ
  let T := (fun p : C × ℝ ↦ ((p.1 : ℝ), p.2)) ⁻¹' Δ
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_cantorWindow a b)
  let : ZeroDimensionalSpace C := zeroDimensionalSpace_cantorWindow a b
  have hT : {p : C × ℝ | p.2 ∈ Ioo c d} ⊆ closure T := by
    intro p hp
    exact local_trace_in_window ha hb (fun z hz ↦
      ⟨hla.trans_le hz.2.1, hz.2.2.trans_lt hbr⟩) hc hd hδ hp
  obtain ⟨F, G, hfg, _, _, _, hJH, hJsub, _, hF, hG⟩ :=
    exists_avoiding_local_curve (isCompact_cantorWindow a b).isClosed ⟨x, hxC⟩
      inter_subset_left T ((hδc.image Subtype.val).preimage (injective_stripInclusion C))
      H hH (fun p hp ↦ hδH.notMem_of_mem_left hp) (hax.trans hxb) hcd
      (cantorWindow_subset_Ioo ha hb) haH hbH hc hd hT
  let J : LocalCurve Δ := ⟨a, b, F, G, hfg, ha, hb, ⟨x, hxC⟩,
    fun p hp ↦ ⟨lt_of_le_of_lt hc (hJsub hp).2.1, lt_of_lt_of_le (hJsub hp).2.2 hd⟩,
    hF, hG⟩
  refine ⟨J, hJH, fun p hp ↦ ?_⟩
  have h := hJsub hp
  exact ⟨⟨hla.trans_le h.1.1, h.1.2.trans_lt hbr⟩, h.2⟩

/-- The concrete curve data discharge every geometric hypothesis of fresh-point selection. -/
theorem exists_fresh_point_of_localCurves {ι : Type*} [Countable ι]
    {Δ B : Set (ℝ × ℝ)}
    (hBc : IsClosed B) (hBp : IsPreconnected B)
    (hBs : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B))
    (hBΔ : Disjoint B Δ) (J : ι → LocalCurve Δ) {D : Set carrier} (hD : D.Countable) :
    ∃ p : carrier, p.val ∈ B ∧ (∀ n, p.val ∉ (J n).curve) ∧
      ∀ q ∈ D, p ∉ composant q :=
  exists_fresh_point hBc hBp hBs (fun n ↦ (J n).height)
    (fun n ↦ (J n).countable_fibre) (fun n ↦ ((J n).nowhereDense_projection hBc hBΔ).isMeagre) hD

/-- One actual Miller stage: a fresh separator point and a new curve avoiding all chosen points. -/
theorem exists_stage_extension {ι : Type*} [Countable ι] {Δ B : Set (ℝ × ℝ)}
    (hBc : IsClosed B) (hBp : IsPreconnected B)
    (hBs : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B))
    (hBΔ : Disjoint B Δ) (history : ι → LocalCurve Δ)
    {D : Set carrier} (hD : D.Countable) {δ : Set carrier} (hδc : δ.Countable)
    (hδΔ : (Subtype.val : carrier → ℝ × ℝ) '' δ ⊆ Δ)
    {H : Set (ℝ × ℝ)} (hH : H.Countable)
    (hδH : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ) H)
    (x : cantorSet) {l r c d : ℝ} (hl : l < (x : ℝ)) (hr : (x : ℝ) < r)
    (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hδ : ∀ p : carrier, p.val ∈ Ioo l r ×ˢ Ioo c d → p ∈ closure δ) :
    ∃ (p : carrier) (J : LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' δ)),
      p.val ∈ B ∧ (∀ i, p.val ∉ (history i).curve) ∧
        (∀ q ∈ D, p ∉ composant q) ∧ Disjoint J.curve (insert p.val H) ∧
        J.curve ⊆ Ioo l r ×ˢ Ioo c d := by
  obtain ⟨p, hpB, hpJ, hpD⟩ :=
    exists_fresh_point_of_localCurves hBc hBp hBs hBΔ history hD
  have hdis : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ) (insert p.val H) := by
    apply disjoint_left.mpr
    intro q hq hqH
    rcases hqH with rfl | hqH
    · exact hBΔ.notMem_of_mem_left hpB (hδΔ hq)
    · exact hδH.notMem_of_mem_left hq hqH
  obtain ⟨J, hJH, hJr⟩ := exists_localCurve hδc (hH.insert p.val) hdis x hl hr hc hcd hd hδ
  exact ⟨p, J, hpB, hpJ, hpD, hJH, hJr⟩

end TopologyByExample.MillerPlane
