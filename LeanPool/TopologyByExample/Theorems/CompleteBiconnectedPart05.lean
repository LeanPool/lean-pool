/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Semicontinuity.Basic
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04

/-!
# Complete metric biconnected space theorems (part 5)

Consolidated module combining the following components:
- `CompleteBiconnectedThinSeedCrossing`: Closed interfaces in the thin-seed crossing argument
- `CompleteBiconnectedThinSeedCrossingBridge`: The midpoint bridge in the thin-seed crossing
  argument
- `CompleteBiconnectedThinSeedFormulaKernel`: Analytic kernels for a strip with dense completed
  jumps
- `CompleteBiconnectedThinSeedFormulaTilt`: A continuous increasing tilt with prescribed
  vertical tangents
- `CompleteBiconnectedThinSeedFormulaSeries`: Uniformly bounded radial series
- `CompleteBiconnectedThinSeedFormulaCompletion`: Semicontinuous envelopes of the completed
  radial jumps
- `CompleteBiconnectedThinSeedFormulaRows`: Compact pairwise disjoint completed rows
- `CompleteBiconnectedThinSeedFormulaDensity`: Vertical density of the completed rows
- `CompleteBiconnectedThinSeedFormulaTangents`: Oriented radial limits along the tilted rows

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Closed interfaces in the thin-seed crossing argument -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed

section ClosedCover

variable {X : Type*} [TopologicalSpace X]

/-- A connected set avoiding the interface of a closed cover stays on one side. -/
theorem subset_left_of_closed_cover {S A B : Set X} (hS : IsPreconnected S)
    (hA : IsClosed A) (hB : IsClosed B) (hcover : S ⊆ A ∪ B)
    (havoid : ∀ x ∈ S, x ∉ A ∩ B) (hstart : (S ∩ A).Nonempty) : S ⊆ A := by
  obtain ⟨x, hxS, hxA⟩ := hstart
  intro y hyS
  by_contra hyA
  have hxB : x ∉ B := fun h ↦ havoid x hxS ⟨hxA, h⟩
  have hcomp : S ⊆ Bᶜ ∪ Aᶜ := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact Or.inr (fun hzA ↦ havoid z hz ⟨hzA, hzB⟩)
    · exact Or.inl hzB
  obtain ⟨z, hzS, hzB, hzA⟩ := hS Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hcomp
    ⟨x, hxS, hxB⟩ ⟨y, hyS, hyA⟩
  exact (hcover hzS).elim hzA hzB

/-- A countable closed cover of a nonempty Baire subspace has a locally unique
covering member on some nonempty relative open set. -/
theorem exists_open_localization {H : Set X} [BaireSpace H] (hH : H.Nonempty)
    (D : ℕ → Set X) (hD : ∀ n, IsClosed (D n)) (hcover : H ⊆ ⋃ n, D n) :
    ∃ (n : ℕ) (U : Set X), IsOpen U ∧ (H ∩ U).Nonempty ∧ H ∩ U ⊆ D n := by
  have : Nonempty H := hH.to_subtype
  have hc : ∀ n, IsClosed (Subtype.val ⁻¹' D n : Set H) :=
    fun n ↦ (hD n).preimage continuous_subtype_val
  have hcov : (⋃ n, (Subtype.val ⁻¹' D n : Set H)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover x.property)
    exact mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  obtain ⟨U, hU, heq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (Subtype.val ⁻¹' D n : Set H)))
  refine ⟨n, U, hU, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hn
    refine ⟨x, x.property, ?_⟩
    change x ∈ Subtype.val ⁻¹' U
    rw [heq]
    exact hx
  · rintro x ⟨hxH, hxU⟩
    have hx : (⟨x, hxH⟩ : H) ∈ interior (Subtype.val ⁻¹' D n : Set H) := by
      rw [← heq]
      exact hxU
    exact (interior_subset : interior (Subtype.val ⁻¹' D n : Set H) ⊆
      Subtype.val ⁻¹' D n) hx

/-- A closed binary cover whose only possible interface is one interior point
cannot change color twice along an interval. -/
theorem interval_subset_of_closed_cover {A B : Set ℝ} (hA : IsClosed A) (hB : IsClosed B)
    {a t b : ℝ} (hat : a < t) (htb : t < b) (hcover : Icc a b ⊆ A ∪ B)
    (hinterface : ∀ x ∈ Icc a b, x ∈ A ∩ B → x = t) (ha : a ∈ A) (hb : b ∈ A) :
    Icc a b ⊆ A := by
  have hl : Ico a t ⊆ A := subset_left_of_closed_cover isPreconnected_Ico hA hB
    (fun x hx ↦ hcover ⟨hx.1, hx.2.le.trans htb.le⟩)
    (fun x hx h ↦ hx.2.ne (hinterface x ⟨hx.1, hx.2.le.trans htb.le⟩ h))
    ⟨a, ⟨le_rfl, hat⟩, ha⟩
  have hr : Ioc t b ⊆ A := subset_left_of_closed_cover isPreconnected_Ioc hA hB
    (fun x hx ↦ hcover ⟨hat.le.trans hx.1.le, hx.2⟩)
    (fun x hx h ↦ hx.1.ne' (hinterface x ⟨hat.le.trans hx.1.le, hx.2⟩ h))
    ⟨b, ⟨htb, le_rfl⟩, hb⟩
  have hm : t ∈ A := by
    apply (closure_minimal hl hA)
    rw [closure_Ico hat.ne]
    exact ⟨hat.le, le_rfl⟩
  intro x hx
  rcases lt_trichotomy x t with h | rfl | h
  · exact hl ⟨hx.1, h⟩
  · exact hm
  · exact hr ⟨h, hx.2⟩

/-- If both horizontal anchors have one color, vertical connectedness fills
an entire rectangle with that color when the interface is confined to a graph. -/
theorem rectangle_subset_of_closed_cover {A B : Set (X × ℝ)}
    (hA : IsClosed A) (hB : IsClosed B) {U : Set X} {a b : ℝ} {g : X → ℝ}
    (hbound : ∀ x ∈ U, a < g x ∧ g x < b) (hcover : U ×ˢ Icc a b ⊆ A ∪ B)
    (hinterface : ∀ p ∈ U ×ˢ Icc a b, p ∈ A ∩ B → p.2 = g p.1)
    (ha : ∀ x ∈ U, (x, a) ∈ A) (hb : ∀ x ∈ U, (x, b) ∈ A) :
    U ×ˢ Icc a b ⊆ A := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hc : Continuous (fun y : ℝ ↦ (x, y)) := continuous_const.prodMk continuous_id
  exact interval_subset_of_closed_cover (hA.preimage hc) (hB.preimage hc)
    (hbound x hx).1 (hbound x hx).2 (fun y hy ↦ hcover ⟨hx, hy⟩)
    (fun y hy h ↦ hinterface (x, y) ⟨hx, hy⟩ h) (ha x hx) (hb x hx) ht

/-- At a genuine interface confined to a continuous graph, anchors above and
below the graph cannot both lie on the same closed side. -/
theorem not_both_anchors_of_graph_interface {A B : Set (X × ℝ)}
    (hA : IsClosed A) (hB : IsClosed B) {U : Set X} (hU : IsOpen U)
    {c : X} (hc : c ∈ U) {g : X → ℝ} (hg : ContinuousAt g c)
    {α a b β : ℝ} (hα : α < a) (ha : a < g c) (hb : g c < b) (hβ : b < β)
    (hcover : U ×ˢ Ioo α β ⊆ A ∪ B)
    (hinterface : ∀ p ∈ U ×ˢ Ioo α β, p ∈ A ∩ B → p.2 = g p.1)
    (hp : (c, g c) ∈ closure (B \ A)) : ¬((c, a) ∈ A ∧ (c, b) ∈ A) := by
  rintro ⟨hca, hcb⟩
  have hcaB : (c, a) ∉ B := fun h ↦ ha.ne
    (hinterface (c, a) ⟨hc, hα, ha.trans (hb.trans hβ)⟩ ⟨hca, h⟩)
  have hcbB : (c, b) ∉ B := fun h ↦ hb.ne'
    (hinterface (c, b) ⟨hc, hα.trans (ha.trans hb), hβ⟩ ⟨hcb, h⟩)
  have hcaN : {x : X | (x, a) ∉ B} ∈ 𝓝 c :=
    ((hB.isOpen_compl).preimage (continuous_id.prodMk continuous_const)).mem_nhds hcaB
  have hcbN : {x : X | (x, b) ∉ B} ∈ 𝓝 c :=
    ((hB.isOpen_compl).preimage (continuous_id.prodMk continuous_const)).mem_nhds hcbB
  have hN : {x : X | x ∈ U ∧ (x, a) ∉ B ∧ (x, b) ∉ B ∧ a < g x ∧ g x < b} ∈ 𝓝 c := by
    filter_upwards [hU.mem_nhds hc, hcaN, hcbN, hg (Ioo_mem_nhds ha hb)]
      with x hx hxA hxB hxg
    exact ⟨hx, hxA, hxB, hxg⟩
  obtain ⟨V, hVsub, hVopen, hcV⟩ := mem_nhds_iff.mp hN
  have hfill : V ×ˢ Icc a b ⊆ A := rectangle_subset_of_closed_cover hA hB
    (fun x hx ↦ (hVsub hx).2.2.2)
    (fun p hp ↦ hcover ⟨(hVsub hp.1).1, hα.trans_le hp.2.1, hp.2.2.trans_lt hβ⟩)
    (fun p hp h ↦ hinterface p
      ⟨(hVsub hp.1).1, hα.trans_le hp.2.1, hp.2.2.trans_lt hβ⟩ h)
    (fun x hx ↦ (hcover ⟨(hVsub hx).1, hα, ha.trans (hb.trans hβ)⟩).resolve_right
      (hVsub hx).2.1)
    (fun x hx ↦ (hcover ⟨(hVsub hx).1, hα.trans (ha.trans hb), hβ⟩).resolve_right
      (hVsub hx).2.2.1)
  obtain ⟨p, hpV, hpB, hpA⟩ := (mem_closure_iff.mp hp) (V ×ˢ Ioo a b)
    (hVopen.prod isOpen_Ioo) ⟨hcV, ha, hb⟩
  exact hpA (hfill ⟨hpV.1, hpV.2.1.le, hpV.2.2.le⟩)

/-- The lower and upper portions of a rectangle have the two specified colors. -/
def OppositeBands (A B : Set (X × ℝ)) (U : Set X) (g : X → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ U, ∀ t ∈ Ioo a b, t < g x → (x, t) ∈ A) ∧
  (∀ x ∈ U, ∀ t ∈ Ioo a b, g x < t → (x, t) ∈ B)

/-- Oppositely colored anchors determine the colors of nearby vertical regions
on the two sides of an interface graph. -/
theorem opposite_bands_of_anchors {A B : Set (X × ℝ)}
    (hA : IsClosed A) (hB : IsClosed B) {U : Set X} (hU : IsOpen U)
    {c : X} (hc : c ∈ U) {g : X → ℝ} (hg : ContinuousAt g c)
    {α a b β : ℝ} (hα : α < a) (ha : a < g c) (hb : g c < b) (hβ : b < β)
    (hcover : U ×ˢ Ioo α β ⊆ A ∪ B)
    (hinterface : ∀ p ∈ U ×ˢ Ioo α β, p ∈ A ∩ B → p.2 = g p.1)
    (hca : (c, a) ∈ A) (hcb : (c, b) ∈ B) :
    ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ OppositeBands A B V g a b := by
  have hcaB : (c, a) ∉ B := fun h ↦ ha.ne
    (hinterface (c, a) ⟨hc, hα, ha.trans (hb.trans hβ)⟩ ⟨hca, h⟩)
  have hcbA : (c, b) ∉ A := fun h ↦ hb.ne'
    (hinterface (c, b) ⟨hc, hα.trans (ha.trans hb), hβ⟩ ⟨h, hcb⟩)
  have hcaN : {x : X | (x, a) ∉ B} ∈ 𝓝 c :=
    (hB.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).mem_nhds hcaB
  have hcbN : {x : X | (x, b) ∉ A} ∈ 𝓝 c :=
    (hA.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).mem_nhds hcbA
  have hN : {x : X | x ∈ U ∧ (x, a) ∉ B ∧ (x, b) ∉ A ∧ a < g x ∧ g x < b} ∈ 𝓝 c := by
    filter_upwards [hU.mem_nhds hc, hcaN, hcbN, hg (Ioo_mem_nhds ha hb)]
      with x hx hxA hxB hxg
    exact ⟨hx, hxA, hxB, hxg⟩
  obtain ⟨V, hVsub, hVopen, hcV⟩ := mem_nhds_iff.mp hN
  refine ⟨V, hVopen, hcV, fun x hx ↦ (hVsub hx).1, ?_, ?_⟩
  · intro x hx t ht htg
    have hbnd := (hVsub hx).2.2.2
    have hline : Continuous (fun y : ℝ ↦ (x, y)) := continuous_const.prodMk continuous_id
    have hcov : Ico a (g x) ⊆ (fun y ↦ (x, y)) ⁻¹' A ∪ (fun y ↦ (x, y)) ⁻¹' B :=
      fun y hy ↦ hcover ⟨(hVsub hx).1, hα.trans_le hy.1, hy.2.trans (hbnd.2.trans hβ)⟩
    have hav : ∀ y ∈ Ico a (g x), y ∉ ((fun y ↦ (x, y)) ⁻¹' A ∩
        (fun y ↦ (x, y)) ⁻¹' B) := by
      intro y hy h
      exact hy.2.ne (hinterface (x, y)
        ⟨(hVsub hx).1, hα.trans_le hy.1, hy.2.trans (hbnd.2.trans hβ)⟩ h)
    have hanchor : (x, a) ∈ A :=
      (hcover ⟨(hVsub hx).1, hα, ha.trans (hb.trans hβ)⟩).resolve_right (hVsub hx).2.1
    exact subset_left_of_closed_cover isPreconnected_Ico (hA.preimage hline)
      (hB.preimage hline) hcov hav ⟨a, ⟨le_rfl, hbnd.1⟩, hanchor⟩ ⟨ht.1.le, htg⟩
  · intro x hx t ht hgt
    have hbnd := (hVsub hx).2.2.2
    have hline : Continuous (fun y : ℝ ↦ (x, y)) := continuous_const.prodMk continuous_id
    have hcov : Ioc (g x) b ⊆ (fun y ↦ (x, y)) ⁻¹' B ∪ (fun y ↦ (x, y)) ⁻¹' A := by
      intro y hy
      exact (hcover ⟨(hVsub hx).1, (hα.trans hbnd.1).trans hy.1,
        hy.2.trans_lt hβ⟩).symm
    have hav : ∀ y ∈ Ioc (g x) b, y ∉ ((fun y ↦ (x, y)) ⁻¹' B ∩
        (fun y ↦ (x, y)) ⁻¹' A) := by
      intro y hy h
      exact hy.1.ne' (hinterface (x, y)
        ⟨(hVsub hx).1, (hα.trans hbnd.1).trans hy.1, hy.2.trans_lt hβ⟩ h.symm)
    have hanchor : (x, b) ∈ B :=
      (hcover ⟨(hVsub hx).1, hα.trans (ha.trans hb), hβ⟩).resolve_left (hVsub hx).2.2.1
    exact subset_left_of_closed_cover isPreconnected_Ioc (hB.preimage hline)
      (hA.preimage hline) hcov hav ⟨b, ⟨hbnd.2, le_rfl⟩, hanchor⟩ ⟨hgt, ht.2.le⟩

/-- A genuine closed interface along a continuous graph forces opposite colors
on the two nearby vertical regions. -/
theorem opposite_bands_of_graph_interface {A B : Set (X × ℝ)}
    (hA : IsClosed A) (hB : IsClosed B) {U : Set X} (hU : IsOpen U)
    {c : X} (hc : c ∈ U) {g : X → ℝ} (hg : ContinuousAt g c)
    {α a b β : ℝ} (hα : α < a) (ha : a < g c) (hb : g c < b) (hβ : b < β)
    (hcover : U ×ˢ Ioo α β ⊆ A ∪ B)
    (hinterface : ∀ p ∈ U ×ˢ Ioo α β, p ∈ A ∩ B → p.2 = g p.1)
    (hpA : (c, g c) ∈ closure (A \ B)) (hpB : (c, g c) ∈ closure (B \ A)) :
    ∃ V : Set X, IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧
      (OppositeBands A B V g a b ∨ OppositeBands B A V g a b) := by
  have hl := hcover (show (c, a) ∈ U ×ˢ Ioo α β from
    ⟨hc, hα, ha.trans (hb.trans hβ)⟩)
  have hr := hcover (show (c, b) ∈ U ×ˢ Ioo α β from
    ⟨hc, hα.trans (ha.trans hb), hβ⟩)
  rcases hl with hl | hl
  · have hrB : (c, b) ∈ B := hr.resolve_left fun hrA ↦
      not_both_anchors_of_graph_interface hA hB hU hc hg hα ha hb hβ hcover hinterface hpB
        ⟨hl, hrA⟩
    obtain ⟨V, hV, hcV, hVU, hbands⟩ :=
      opposite_bands_of_anchors hA hB hU hc hg hα ha hb hβ hcover hinterface hl hrB
    exact ⟨V, hV, hcV, hVU, Or.inl hbands⟩
  · have hcover' : U ×ˢ Ioo α β ⊆ B ∪ A := fun p hp ↦ (hcover hp).symm
    have hinterface' : ∀ p ∈ U ×ˢ Ioo α β, p ∈ B ∩ A → p.2 = g p.1 :=
      fun p hp h ↦ hinterface p hp h.symm
    have hrA : (c, b) ∈ A := hr.resolve_right fun hrB ↦
      not_both_anchors_of_graph_interface hB hA hU hc hg hα ha hb hβ hcover' hinterface' hpA
        ⟨hl, hrB⟩
    obtain ⟨V, hV, hcV, hVU, hbands⟩ :=
      opposite_bands_of_anchors hB hA hU hc hg hα ha hb hβ hcover' hinterface' hl hrA
    exact ⟨V, hV, hcV, hVU, Or.inr hbands⟩

end ClosedCover

end TopologyByExample.Conj5ThinSeed
end

/-! ## The midpoint bridge in the thin-seed crossing argument -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

/-- Intersecting an open set with a dense set does not lose any closure points. -/
theorem mem_closure_inter_dense {X : Type*} [TopologicalSpace X] {S G : Set X}
    (hS : IsOpen S) (hG : Dense G) {x : X} (hx : x ∈ closure S) :
    x ∈ closure (S ∩ G) := by
  have h := closure_mono (hG.open_subset_closure_inter hS) hx
  simpa only [closure_closure] using h

namespace StripData

variable (d : StripData)

/-- The left approach to a midpoint puts it in any closed set containing the
nearby generic region above its row. -/
theorem port_mem_of_upper_region {G U : Set Horizontal} (hG : Dense G) (hU : IsOpen U)
    {j : ℕ × ℕ} (hj : d.coordinate j ∈ U) {A : Set Ambient} (hA : IsClosed A)
    (hregion : ∀ c ∈ G, c ∈ U → d.upper j.1 c < d.midpoint j →
      (c, d.midpoint j) ∈ A) : d.port j ∈ A := by
  have : NeBot (𝓝[Iio (d.coordinate j)] (d.coordinate j)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (d.left_accumulation j)
  let S : Set Horizontal := {c | d.upper j.1 c < d.midpoint j}
  have hS : IsOpen S := (d.upper_semicontinuous j.1).isOpen_preimage (d.midpoint j)
  have hcS : d.coordinate j ∈ closure S :=
    mem_closure_of_tendsto
      ((continuous_id.tendsto (d.coordinate j)).mono_left nhdsWithin_le_nhds)
      ((d.left_limit j).snd_nhds.eventually (Iio_mem_nhds (d.lower_lt_midpoint j)))
  have hcSU : d.coordinate j ∈ closure (S ∩ U) := hU.closure_inter ⟨hcS, hj⟩
  have hc : d.coordinate j ∈ closure ((S ∩ U) ∩ G) :=
    mem_closure_inter_dense (hS.inter hU) hG hcSU
  have hline : Continuous (fun c : Horizontal ↦ (c, d.midpoint j)) :=
    continuous_id.prodMk continuous_const
  have hsub : (S ∩ U) ∩ G ⊆ (fun c : Horizontal ↦ (c, d.midpoint j)) ⁻¹' A :=
    fun c hc ↦ hregion c hc.2 hc.1.2 hc.1.1
  exact (closure_minimal hsub (hA.preimage hline)) hc

/-- The right approach to a midpoint puts it in any closed set containing the
nearby generic region below its row. -/
theorem port_mem_of_lower_region {G U : Set Horizontal} (hG : Dense G) (hU : IsOpen U)
    {j : ℕ × ℕ} (hj : d.coordinate j ∈ U) {A : Set Ambient} (hA : IsClosed A)
    (hregion : ∀ c ∈ G, c ∈ U → d.midpoint j < d.lower j.1 c →
      (c, d.midpoint j) ∈ A) : d.port j ∈ A := by
  have : NeBot (𝓝[Ioi (d.coordinate j)] (d.coordinate j)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (d.right_accumulation j)
  let S : Set Horizontal := {c | d.midpoint j < d.lower j.1 c}
  have hS : IsOpen S := (d.lower_semicontinuous j.1).isOpen_preimage (d.midpoint j)
  have hcS : d.coordinate j ∈ closure S :=
    mem_closure_of_tendsto
      ((continuous_id.tendsto (d.coordinate j)).mono_left nhdsWithin_le_nhds)
      ((d.right_limit j).fst_nhds.eventually (Ioi_mem_nhds (d.midpoint_lt_upper j)))
  have hcSU : d.coordinate j ∈ closure (S ∩ U) := hU.closure_inter ⟨hcS, hj⟩
  have hc : d.coordinate j ∈ closure ((S ∩ U) ∩ G) :=
    mem_closure_inter_dense (hS.inter hU) hG hcSU
  have hline : Continuous (fun c : Horizontal ↦ (c, d.midpoint j)) :=
    continuous_id.prodMk continuous_const
  have hsub : (S ∩ U) ∩ G ⊆ (fun c : Horizontal ↦ (c, d.midpoint j)) ⁻¹' A :=
    fun c hc ↦ hregion c hc.2 hc.1.2 hc.1.1
  exact (closure_minimal hsub (hA.preimage hline)) hc

end StripData

end TopologyByExample.Conj5ThinSeed
end

/-! ## Analytic kernels for a strip with dense completed jumps -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed

/-- The continuous odd square root on the real line. -/
def signedRoot (x : ℝ) : ℝ := Real.sqrt x - Real.sqrt (-x)

/-- The signed square root is continuous at zero as well as elsewhere. -/
theorem continuous_signedRoot : Continuous signedRoot :=
  Real.continuous_sqrt.sub (Real.continuous_sqrt.comp continuous_neg)

/-- The signed square root is odd. -/
theorem signedRoot_neg (x : ℝ) : signedRoot (-x) = -signedRoot x := by
  simp only [signedRoot, neg_neg]
  ring

/-- The signed square root vanishes at zero. -/
@[simp] theorem signedRoot_zero : signedRoot 0 = 0 := by simp [signedRoot]

/-- On the nonnegative ray the signed square root is the usual square root. -/
theorem signedRoot_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signedRoot x = Real.sqrt x := by
  rw [signedRoot, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hx), sub_zero]

/-- On the nonpositive ray the signed square root is the negative reflected square root. -/
theorem signedRoot_of_nonpos {x : ℝ} (hx : x ≤ 0) : signedRoot x = -Real.sqrt (-x) := by
  rw [signedRoot, Real.sqrt_eq_zero_of_nonpos hx, zero_sub]

/-- The signed square root is strictly increasing. -/
theorem strictMono_signedRoot : StrictMono signedRoot := by
  intro x y hxy
  by_cases hx : 0 ≤ x
  · rw [signedRoot_of_nonneg hx, signedRoot_of_nonneg (hx.trans hxy.le)]
    exact Real.sqrt_lt_sqrt hx hxy
  · by_cases hy : y ≤ 0
    · rw [signedRoot_of_nonpos (le_of_not_ge hx), signedRoot_of_nonpos hy]
      exact neg_lt_neg (Real.sqrt_lt_sqrt (neg_nonneg.mpr hy) (neg_lt_neg hxy))
    · rw [signedRoot_of_nonpos (le_of_not_ge hx), signedRoot_of_nonneg (le_of_not_ge hy)]
      have hxp : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (by linarith)
      have hyp : 0 < Real.sqrt y := Real.sqrt_pos.mpr (by linarith)
      linarith

/-- The magnitude of the signed square root is the square root of the magnitude. -/
theorem abs_signedRoot (x : ℝ) : |signedRoot x| = Real.sqrt |x| := by
  rcases le_total 0 x with hx | hx
  · rw [signedRoot_of_nonneg hx, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hx]
  · rw [signedRoot_of_nonpos hx, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos hx]

/-- Signed square roots of numbers of magnitude at most one are bounded by one. -/
theorem abs_signedRoot_le_one {x : ℝ} (hx : |x| ≤ 1) : |signedRoot x| ≤ 1 := by
  rw [abs_signedRoot]
  simpa using Real.sqrt_le_sqrt hx

/-- A bounded radial height kernel, defined as zero at its singular center. -/
def radialKernel (x t : ℝ) : ℝ := t / (|x| + |t|)

/-- The radial kernel has magnitude at most one everywhere. -/
theorem abs_radialKernel_le_one (x t : ℝ) : |radialKernel x t| ≤ 1 := by
  rw [radialKernel, abs_div,
    abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg t))]
  exact div_le_one_of_le₀ (by linarith [abs_nonneg x])
    (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Reversing height reverses the radial kernel. -/
theorem radialKernel_neg (x t : ℝ) : radialKernel x (-t) = -radialKernel x t := by
  simp only [radialKernel, abs_neg, neg_div]

/-- The kernel is zero at zero height. -/
@[simp] theorem radialKernel_zero_right (x : ℝ) : radialKernel x 0 = 0 := by
  simp [radialKernel]

/-- At a positive height over the singular longitude, the kernel is one. -/
theorem radialKernel_zero_left_pos {t : ℝ} (ht : 0 < t) : radialKernel 0 t = 1 := by
  simp [radialKernel, abs_of_pos ht, ne_of_gt ht]

/-- At a negative height over the singular longitude, the kernel is minus one. -/
theorem radialKernel_zero_left_neg {t : ℝ} (ht : t < 0) : radialKernel 0 t = -1 := by
  have h := radialKernel_zero_left_pos (neg_pos.mpr ht)
  rw [radialKernel_neg] at h
  linarith

/-- The radial kernel is monotone in height, including at its singular longitude. -/
theorem monotone_radialKernel (x : ℝ) : Monotone (radialKernel x) := by
  intro t u htu
  have ha : 0 ≤ |x| := abs_nonneg x
  have ht : 0 ≤ |x| + |t| := add_nonneg ha (abs_nonneg t)
  have hu : 0 ≤ |x| + |u| := add_nonneg ha (abs_nonneg u)
  by_cases htz : |x| + |t| = 0
  · have hta : |t| = 0 := by linarith [abs_nonneg t]
    have hte : t = 0 := abs_eq_zero.mp hta
    subst t
    rw [radialKernel_zero_right]
    exact div_nonneg htu hu
  · by_cases huz : |x| + |u| = 0
    · have hua : |u| = 0 := by linarith [abs_nonneg u]
      have hue : u = 0 := abs_eq_zero.mp hua
      subst u
      rw [radialKernel_zero_right]
      exact div_nonpos_of_nonpos_of_nonneg htu ht
    · apply (div_le_div_iff₀ (lt_of_le_of_ne ht (Ne.symm htz))
        (lt_of_le_of_ne hu (Ne.symm huz))).mpr
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans htu)]
        nlinarith
      · by_cases hu0 : u ≤ 0
        · rw [abs_of_nonpos (le_of_not_ge ht0), abs_of_nonpos hu0]
          nlinarith
        · rw [abs_of_nonpos (le_of_not_ge ht0), abs_of_nonneg (le_of_not_ge hu0)]
          nlinarith

/-- The radial kernel is continuous away from its unique singular center. -/
theorem continuousAt_radialKernel {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ContinuousAt (fun q : ℝ × ℝ ↦ radialKernel q.1 q.2) p := by
  apply continuous_snd.continuousAt.div
    ((continuous_fst.abs).add continuous_snd.abs).continuousAt
  intro h
  change |p.1| + |p.2| = 0 at h
  have hx : |p.1| = 0 := by linarith [abs_nonneg p.1, abs_nonneg p.2]
  have ht : |p.2| = 0 := by linarith [abs_nonneg p.1, abs_nonneg p.2]
  exact hp (Prod.ext (abs_eq_zero.mp hx) (abs_eq_zero.mp ht))

end TopologyByExample.Conj5ThinSeed
end

/-! ## A continuous increasing tilt with prescribed vertical tangents -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed

/-- The compact interval containing all horizontal coordinates. -/
abbrev BaseInterval := Icc (0 : ℝ) 1

/-- A summable superposition of translated signed square roots. -/
def tilt (b : ℕ → BaseInterval) (w : ℕ → ℝ) (x : BaseInterval) : ℝ :=
  ∑' j, w j * signedRoot ((x : ℝ) - b j)

/-- Each translated root has magnitude at most one on the unit interval. -/
theorem root_term_bound (x y : BaseInterval) : |signedRoot ((x : ℝ) - y)| ≤ 1 := by
  apply abs_signedRoot_le_one
  rw [abs_le]
  constructor <;> linarith [x.property.1, x.property.2, y.property.1, y.property.2]

/-- Nonnegative summable weights dominate the root series pointwise. -/
theorem summable_tilt_terms (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (x : BaseInterval) :
    Summable (fun j ↦ w j * signedRoot ((x : ℝ) - b j)) := by
  apply hs.of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
  exact (mul_le_mul_of_nonneg_left (root_term_bound x (b j)) (hw j)).trans_eq (mul_one _)

/-- Uniform summability makes the tilt continuous. -/
theorem continuous_tilt (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) : Continuous (tilt b w) := by
  apply continuous_tsum (fun j ↦ continuous_const.mul
    (continuous_signedRoot.comp (continuous_subtype_val.sub continuous_const))) hs
  intro j x
  change ‖w j * signedRoot ((x : ℝ) - b j)‖ ≤ w j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
  exact (mul_le_mul_of_nonneg_left (root_term_bound x (b j)) (hw j)).trans_eq (mul_one _)

/-- The tilt has magnitude at most the sum of its weights. -/
theorem abs_tilt_le (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (x : BaseInterval) :
    |tilt b w x| ≤ ∑' j, w j := by
  rw [← Real.norm_eq_abs, tilt]
  apply tsum_of_norm_bounded hs.hasSum
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw j)]
  exact (mul_le_mul_of_nonneg_left (root_term_bound x (b j)) (hw j)).trans_eq (mul_one _)

/-- Every summand increases with the horizontal coordinate. -/
theorem monotone_tilt (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) : Monotone (tilt b w) := by
  intro x y hxy
  exact Summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left
      (strictMono_signedRoot.monotone (sub_le_sub_right (show (x : ℝ) ≤ y from hxy) _))
        (hw j))
    (summable_tilt_terms b hw hs x) (summable_tilt_terms b hw hs y)

/-- A single increment is a lower bound for the increment of the whole tilt. -/
theorem tilt_increment_lower (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {x y : BaseInterval} (hxy : x ≤ y) (j : ℕ) :
    w j * (signedRoot ((y : ℝ) - b j) - signedRoot ((x : ℝ) - b j)) ≤
      tilt b w y - tilt b w x := by
  have hsy := summable_tilt_terms b hw hs y
  have hsx := summable_tilt_terms b hw hs x
  have h := (hsy.sub hsx).le_tsum j (fun i _ ↦ sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left
      (strictMono_signedRoot.monotone (sub_le_sub_right (show (x : ℝ) ≤ y from hxy) _))
        (hw i)))
  rw [hsy.tsum_sub hsx] at h
  simpa only [mul_sub, tilt] using h

/-- A positive weight makes the tilt strictly increasing. -/
theorem strictMono_tilt (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) {j : ℕ} (hj : 0 < w j) :
    StrictMono (tilt b w) := by
  intro x y hxy
  have hp : 0 < w j * (signedRoot ((y : ℝ) - b j) -
      signedRoot ((x : ℝ) - b j)) := mul_pos hj
    (sub_pos.mpr (strictMono_signedRoot
      (sub_lt_sub_right (show (x : ℝ) < y from hxy) _)))
  have hl := tilt_increment_lower b hw hs hxy.le j
  linarith

/-- At its own center a summand gives a square-root lower bound from the right. -/
theorem tilt_right_lower (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (j : ℕ) {x : BaseInterval} (hx : b j ≤ x) :
    w j * Real.sqrt ((x : ℝ) - b j) ≤ tilt b w x - tilt b w (b j) := by
  simpa only [sub_self, signedRoot_zero, sub_zero,
    signedRoot_of_nonneg (sub_nonneg.mpr (show (b j : ℝ) ≤ x from hx))] using
      tilt_increment_lower b hw hs hx j

/-- At its own center a summand gives a square-root lower bound from the left. -/
theorem tilt_left_lower (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (j : ℕ) {x : BaseInterval} (hx : x ≤ b j) :
    w j * Real.sqrt ((b j : ℝ) - x) ≤ tilt b w (b j) - tilt b w x := by
  have h := tilt_increment_lower b hw hs hx j
  rw [sub_self, signedRoot_zero, zero_sub,
    signedRoot_of_nonpos (sub_nonpos.mpr (show (x : ℝ) ≤ b j from hx)),
    neg_neg, neg_sub] at h
  exact h

/-- Every prescribed center has a two-sided square-root increment bound. -/
theorem tilt_abs_lower (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (j : ℕ) (x : BaseInterval) :
    w j * Real.sqrt |(x : ℝ) - b j| ≤ |tilt b w x - tilt b w (b j)| := by
  rcases le_total (b j) x with hx | hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (b j : ℝ) ≤ x from hx)),
      abs_of_nonneg (sub_nonneg.mpr (monotone_tilt b hw hs hx))]
    exact tilt_right_lower b hw hs j hx
  · rw [abs_of_nonpos (sub_nonpos.mpr (show (x : ℝ) ≤ b j from hx)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (monotone_tilt b hw hs hx)), neg_sub]
    exact tilt_left_lower b hw hs j hx

end TopologyByExample.Conj5ThinSeed
end

/-! ## Uniformly bounded radial series -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

variable {ι : Type*}

/-- A translated radial kernel. -/
def centeredKernel (z p : ℝ × ℝ) : ℝ := radialKernel (p.1 - z.1) (p.2 - z.2)

/-- A summable series of bounded translated radial kernels. -/
def radialSeries (z : ι → ℝ × ℝ) (a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' j, a j * centeredKernel (z j) p

/-- The vertical coordinate plus a bounded radial perturbation. -/
def heightTransform (z : ι → ℝ × ℝ) (a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + radialSeries z a p

/-- Each radial summand is bounded by its nonnegative weight. -/
theorem norm_radial_term_le (z p : ℝ × ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ‖a * centeredKernel z p‖ ≤ a := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha]
  exact (mul_le_mul_of_nonneg_left (abs_radialKernel_le_one _ _) ha).trans_eq (mul_one _)

/-- Summability of the weights implies pointwise absolute convergence. -/
theorem summable_radial_terms (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    Summable (fun j ↦ a j * centeredKernel (z j) p) :=
  hs.of_norm_bounded fun j ↦ norm_radial_term_le (z j) p (ha j)

/-- The radial series has a uniform bound independent of the point and of the centers. -/
theorem abs_radialSeries_le (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    |radialSeries z a p| ≤ ∑' j, a j := by
  rw [← Real.norm_eq_abs, radialSeries]
  exact tsum_of_norm_bounded hs.hasSum fun j ↦ norm_radial_term_le (z j) p (ha j)

/-- The full height transformation has a uniformly bounded displacement. -/
theorem heightTransform_displacement (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    |heightTransform z a p - p.2| ≤ ∑' j, a j := by
  simpa only [heightTransform, add_sub_cancel_left] using abs_radialSeries_le z ha hs p

/-- Radial perturbations preserve monotonicity in height. -/
theorem monotone_radialSeries (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (x : ℝ) :
    Monotone (fun t ↦ radialSeries z a (x, t)) := by
  intro t u htu
  exact Summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left
      (monotone_radialKernel (x - (z j).1) (sub_le_sub_right htu _)) (ha j))
    (summable_radial_terms z ha hs (x, t)) (summable_radial_terms z ha hs (x, u))

/-- The leading height term makes every vertical section strictly increasing. -/
theorem strictMono_heightTransform (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (x : ℝ) :
    StrictMono (fun t ↦ heightTransform z a (x, t)) := by
  intro t u htu
  exact add_lt_add_of_lt_of_le htu (monotone_radialSeries z ha hs x htu.le)

/-- A translated kernel is continuous away from its center. -/
theorem continuousAt_centeredKernel {z p : ℝ × ℝ} (hp : p ≠ z) :
    ContinuousAt (centeredKernel z) p := by
  have hne : (p.1 - z.1, p.2 - z.2) ≠ (0, 0) := by
    intro he
    exact hp (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst he))
      (sub_eq_zero.mp (congrArg Prod.snd he)))
  have hc : Continuous (fun q : ℝ × ℝ ↦ (q.1 - z.1, q.2 - z.2)) :=
    (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const)
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ ↦ (q.1 - z.1, q.2 - z.2))
    (g := fun q : ℝ × ℝ ↦ radialKernel q.1 q.2) (continuousAt_radialKernel hne) hc.continuousAt

/-- Uniform convergence preserves continuity at points avoiding all nonzero-weight centers. -/
theorem continuousAt_radialSeries (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) {p : ℝ × ℝ}
    (hp : ∀ j, a j = 0 ∨ p ≠ z j) : ContinuousAt (radialSeries z a) p := by
  classical
  have hterm (j : ι) : ContinuousAt (fun q ↦ a j * centeredKernel (z j) q) p := by
    rcases hp j with hj | hj
    · simp only [hj, zero_mul]
      exact continuousAt_const
    · exact continuousAt_const.mul (continuousAt_centeredKernel hj)
  have hu := tendstoUniformly_tsum hs (fun j q ↦ norm_radial_term_le (z j) q (ha j))
  apply hu.tendsto_of_eventually_tendsto
    (L := fun s : Finset ι ↦ ∑ j ∈ s, a j * centeredKernel (z j) p)
  · filter_upwards with s
    have hc : ContinuousAt (fun q ↦ ∑ j ∈ s, a j * centeredKernel (z j) q) p := by
      fun_prop
    exact hc
  · exact (summable_radial_terms z ha hs p).hasSum

/-- The complete height transformation is continuous away from nonzero-weight centers. -/
theorem continuousAt_heightTransform (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) {p : ℝ × ℝ}
    (hp : ∀ j, a j = 0 ∨ p ≠ z j) : ContinuousAt (heightTransform z a) p :=
  continuous_snd.continuousAt.add (continuousAt_radialSeries z ha hs hp)

end TopologyByExample.Conj5ThinSeed
end

/-! ## Semicontinuous envelopes of the completed radial jumps -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

/-- The lower endpoint assigned to a radial singularity. -/
def completedLower (z p : ℝ × ℝ) : ℝ := if p = z then -1 else centeredKernel z p

/-- The upper endpoint assigned to a radial singularity. -/
def completedUpper (z p : ℝ × ℝ) : ℝ := if p = z then 1 else centeredKernel z p

/-- Lower completed kernels retain the uniform bound. -/
theorem abs_completedLower_le_one (z p : ℝ × ℝ) : |completedLower z p| ≤ 1 := by
  by_cases hp : p = z
  · simp [completedLower, hp]
  · simpa only [completedLower, ite_eq_right hp, centeredKernel] using
      abs_radialKernel_le_one (p.1 - z.1) (p.2 - z.2)

/-- Upper completed kernels retain the uniform bound. -/
theorem abs_completedUpper_le_one (z p : ℝ × ℝ) : |completedUpper z p| ≤ 1 := by
  by_cases hp : p = z
  · simp [completedUpper, hp]
  · simpa only [completedUpper, ite_eq_right hp, centeredKernel] using
      abs_radialKernel_le_one (p.1 - z.1) (p.2 - z.2)

/-- Away from the center, the lower completed kernel is continuous. -/
theorem continuousAt_completedLower {z p : ℝ × ℝ} (hp : p ≠ z) :
    ContinuousAt (completedLower z) p := by
  apply (continuousAt_centeredKernel hp).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
  exact ite_eq_right (show q ≠ z from hq)

/-- Away from the center, the upper completed kernel is continuous. -/
theorem continuousAt_completedUpper {z p : ℝ × ℝ} (hp : p ≠ z) :
    ContinuousAt (completedUpper z) p := by
  apply (continuousAt_centeredKernel hp).congr_of_eventuallyEq
  filter_upwards [isOpen_compl_singleton.mem_nhds hp] with q hq
  exact ite_eq_right (show q ≠ z from hq)

/-- Filling a center by its lower endpoint gives a lower semicontinuous kernel. -/
theorem lowerSemicontinuous_completedLower (z : ℝ × ℝ) :
    LowerSemicontinuous (completedLower z) := by
  intro p
  by_cases hp : p = z
  · subst p
    intro y hy
    have hy' : y < -1 := by simpa [completedLower] using hy
    exact Eventually.of_forall fun q ↦ hy'.trans_le (abs_le.mp (abs_completedLower_le_one z q)).1
  · exact (continuousAt_completedLower hp).lowerSemicontinuousAt

/-- Filling a center by its upper endpoint gives an upper semicontinuous kernel. -/
theorem upperSemicontinuous_completedUpper (z : ℝ × ℝ) :
    UpperSemicontinuous (completedUpper z) := by
  intro p
  by_cases hp : p = z
  · subst p
    intro y hy
    have hy' : 1 < y := by simpa [completedUpper] using hy
    exact Eventually.of_forall fun q ↦ (abs_le.mp (abs_completedUpper_le_one z q)).2.trans_lt hy'
  · exact (continuousAt_completedUpper hp).upperSemicontinuousAt

/-- A uniformly summable real series of lower semicontinuous functions is lower semicontinuous. -/
theorem lowerSemicontinuous_tsum_real {ι X : Type*} [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ j, LowerSemicontinuous (f j))
    {a : ι → ℝ} (ha : Summable a) (hbound : ∀ j x, ‖f j x‖ ≤ a j) :
    LowerSemicontinuous (fun x ↦ ∑' j, f j x) := by
  classical
  have hu := Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum ha hbound)
  intro x y hy
  let ε := ((∑' j, f j x) - y) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨s, hs⟩ := (hu ε hε).exists
  have hx := hs x
  rw [Real.dist_eq, abs_lt] at hx
  have hmid : y + ε < ∑ j ∈ s, f j x := by dsimp [ε] at *; linarith [hx.2]
  have he := lowerSemicontinuousAt_sum (a := s) (fun j _ ↦ hf j x) (y + ε) hmid
  filter_upwards [he] with z hz
  have hh := hs z
  rw [Real.dist_eq, abs_lt] at hh
  linarith [hh.1]

/-- A uniformly summable real series of upper semicontinuous functions is upper semicontinuous. -/
theorem upperSemicontinuous_tsum_real {ι X : Type*} [TopologicalSpace X]
    (f : ι → X → ℝ) (hf : ∀ j, UpperSemicontinuous (f j))
    {a : ι → ℝ} (ha : Summable a) (hbound : ∀ j x, ‖f j x‖ ≤ a j) :
    UpperSemicontinuous (fun x ↦ ∑' j, f j x) := by
  have hn := lowerSemicontinuous_tsum_real (fun j x ↦ -f j x) (fun j ↦ (hf j).neg)
    ha (fun j x ↦ by simpa only [norm_neg] using hbound j x)
  have he : (-(fun x ↦ ∑' j, -f j x)) = (fun x ↦ ∑' j, f j x) := by
    funext x
    change -(∑' j, -f j x) = ∑' j, f j x
    rw [tsum_neg, neg_neg]
  exact he ▸ hn.neg

variable {ι : Type*}

/-- The lower envelope of all completed radial jumps. -/
def lowerHeight (z : ι → ℝ × ℝ) (a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + ∑' j, a j * completedLower (z j) p

/-- The upper envelope of all completed radial jumps. -/
def upperHeight (z : ι → ℝ × ℝ) (a : ι → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 + ∑' j, a j * completedUpper (z j) p

/-- The lower envelope is lower semicontinuous. -/
theorem lowerSemicontinuous_lowerHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) : LowerSemicontinuous (lowerHeight z a) := by
  apply continuous_snd.lowerSemicontinuous.add
  refine lowerSemicontinuous_tsum_real _ ?_ hs ?_
  · intro j
    exact (continuous_const.mul continuous_id).comp_lowerSemicontinuous
      (lowerSemicontinuous_completedLower (z j)) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (ha j))
  · intro j p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
    exact (mul_le_mul_of_nonneg_left (abs_completedLower_le_one (z j) p)
      (ha j)).trans_eq (mul_one _)

/-- The upper envelope is upper semicontinuous. -/
theorem upperSemicontinuous_upperHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) : UpperSemicontinuous (upperHeight z a) := by
  apply continuous_snd.upperSemicontinuous.add
  refine upperSemicontinuous_tsum_real _ ?_ hs ?_
  · intro j
    exact (continuous_const.mul continuous_id).comp_upperSemicontinuous
      (upperSemicontinuous_completedUpper (z j)) (fun _ _ h ↦ mul_le_mul_of_nonneg_left h (ha j))
  · intro j p
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
    exact (mul_le_mul_of_nonneg_left (abs_completedUpper_le_one (z j) p)
      (ha j)).trans_eq (mul_one _)

/-- The completed lower series is absolutely summable. -/
theorem summable_lower_terms (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    Summable (fun j ↦ a j * completedLower (z j) p) := by
  apply hs.of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
  exact (mul_le_mul_of_nonneg_left (abs_completedLower_le_one (z j) p)
    (ha j)).trans_eq (mul_one _)

/-- The completed upper series is absolutely summable. -/
theorem summable_upper_terms (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    Summable (fun j ↦ a j * completedUpper (z j) p) := by
  apply hs.of_norm_bounded
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
  exact (mul_le_mul_of_nonneg_left (abs_completedUpper_le_one (z j) p)
    (ha j)).trans_eq (mul_one _)

/-- The lower envelope is below the upper envelope. -/
theorem lowerHeight_le_upperHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    lowerHeight z a p ≤ upperHeight z a p := by
  change p.2 + (∑' j, a j * completedLower (z j) p) ≤
    p.2 + (∑' j, a j * completedUpper (z j) p)
  apply add_le_add le_rfl
  apply Summable.tsum_le_tsum _ (summable_lower_terms z ha hs p) (summable_upper_terms z ha hs p)
  intro j
  apply mul_le_mul_of_nonneg_left _ (ha j)
  by_cases hp : p = z j <;> simp [completedLower, completedUpper, hp]

/-- The lower envelope moves height by at most the sum of the weights. -/
theorem lowerHeight_displacement (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    |lowerHeight z a p - p.2| ≤ ∑' j, a j := by
  simp only [lowerHeight, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded hs.hasSum
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
  exact (mul_le_mul_of_nonneg_left (abs_completedLower_le_one (z j) p)
    (ha j)).trans_eq (mul_one _)

/-- The upper envelope moves height by at most the sum of the weights. -/
theorem upperHeight_displacement (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (p : ℝ × ℝ) :
    |upperHeight z a p - p.2| ≤ ∑' j, a j := by
  simp only [upperHeight, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  apply tsum_of_norm_bounded hs.hasSum
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
  exact (mul_le_mul_of_nonneg_left (abs_completedUpper_le_one (z j) p)
    (ha j)).trans_eq (mul_one _)

/-- Off the set of centers, the lower envelope equals the ordinary height transformation. -/
theorem lowerHeight_eq_of_ne (z : ι → ℝ × ℝ) (a : ι → ℝ) {p : ℝ × ℝ}
    (hp : ∀ j, p ≠ z j) : lowerHeight z a p = heightTransform z a p := by
  simp only [lowerHeight, heightTransform, radialSeries, completedLower, ite_eq_right (hp _)]

/-- Off the set of centers, the upper envelope equals the ordinary height transformation. -/
theorem upperHeight_eq_of_ne (z : ι → ℝ × ℝ) (a : ι → ℝ) {p : ℝ × ℝ}
    (hp : ∀ j, p ≠ z j) : upperHeight z a p = heightTransform z a p := by
  simp only [upperHeight, heightTransform, radialSeries, completedUpper, ite_eq_right (hp _)]

/-- Completed values at two strictly ordered input heights cannot cross. -/
theorem completedKernel_ordered (z : ℝ × ℝ) (x : ℝ) {t u : ℝ} (htu : t < u) :
    completedUpper z (x, t) ≤ completedLower z (x, u) := by
  by_cases ht : (x, t) = z
  · have hu : (x, u) ≠ z := by
      intro hu
      exact htu.ne ((congrArg Prod.snd ht).trans (congrArg Prod.snd hu).symm)
    rw [completedUpper, ite_eq_left ht, completedLower, ite_eq_right hu, centeredKernel]
    have hx : x - z.1 = 0 := sub_eq_zero.mpr (congrArg Prod.fst ht)
    have htu' : 0 < u - z.2 := sub_pos.mpr (by simpa only [← congrArg Prod.snd ht] using htu)
    rw [hx, radialKernel_zero_left_pos htu']
  · by_cases hu : (x, u) = z
    · rw [completedUpper, ite_eq_right ht, completedLower, ite_eq_left hu, centeredKernel]
      have hx : x - z.1 = 0 := sub_eq_zero.mpr (congrArg Prod.fst hu)
      have htu' : t - z.2 < 0 := sub_neg.mpr (by simpa only [← congrArg Prod.snd hu] using htu)
      rw [hx, radialKernel_zero_left_neg htu']
    · rw [completedUpper, ite_eq_right ht, completedLower, ite_eq_right hu]
      exact monotone_radialKernel (x - z.1) (sub_le_sub_right htu.le _)

/-- Completed vertical intervals at distinct input heights are strictly separated. -/
theorem upperHeight_lt_lowerHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (x : ℝ) {t u : ℝ} (htu : t < u) :
    upperHeight z a (x, t) < lowerHeight z a (x, u) := by
  apply add_lt_add_of_lt_of_le htu
  exact Summable.tsum_le_tsum
    (fun j ↦ mul_le_mul_of_nonneg_left (completedKernel_ordered (z j) x htu) (ha j))
    (summable_upper_terms z ha hs (x, t)) (summable_lower_terms z ha hs (x, u))

/-- A uniformly summable series is continuous at a point where all its summands are continuous. -/
theorem continuousAt_tsum_real {I X : Type*} [TopologicalSpace X]
    (f : I → X → ℝ) {x : X} (hf : ∀ j, ContinuousAt (f j) x)
    {a : I → ℝ} (ha : Summable a) (hbound : ∀ j y, ‖f j y‖ ≤ a j) :
    ContinuousAt (fun y ↦ ∑' j, f j y) x := by
  classical
  apply (tendstoUniformly_tsum ha hbound).tendsto_of_eventually_tendsto
    (L := fun s : Finset I ↦ ∑ j ∈ s, f j x)
  · filter_upwards with s
    have hc : ContinuousAt (fun y ↦ ∑ j ∈ s, f j y) x := by fun_prop
    exact hc
  · exact (ha.of_norm_bounded fun j ↦ hbound j x).hasSum

/-- The lower envelope is continuous away from its nonzero-weight centers. -/
theorem continuousAt_lowerHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) {p : ℝ × ℝ}
    (hp : ∀ j, a j = 0 ∨ p ≠ z j) : ContinuousAt (lowerHeight z a) p := by
  apply continuous_snd.continuousAt.add
  refine continuousAt_tsum_real _ ?_ hs ?_
  · intro j
    rcases hp j with hj | hj
    · simp only [hj, zero_mul]
      exact continuousAt_const
    · exact continuousAt_const.mul (continuousAt_completedLower hj)
  · intro j q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
    exact (mul_le_mul_of_nonneg_left (abs_completedLower_le_one (z j) q)
      (ha j)).trans_eq (mul_one _)

/-- The upper envelope is continuous away from its nonzero-weight centers. -/
theorem continuousAt_upperHeight (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) {p : ℝ × ℝ}
    (hp : ∀ j, a j = 0 ∨ p ≠ z j) : ContinuousAt (upperHeight z a) p := by
  apply continuous_snd.continuousAt.add
  refine continuousAt_tsum_real _ ?_ hs ?_
  · intro j
    rcases hp j with hj | hj
    · simp only [hj, zero_mul]
      exact continuousAt_const
    · exact continuousAt_const.mul (continuousAt_completedUpper hj)
  · intro j q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha j)]
    exact (mul_le_mul_of_nonneg_left (abs_completedUpper_le_one (z j) q)
      (ha j)).trans_eq (mul_one _)

end TopologyByExample.Conj5ThinSeed
end

/-! ## Compact pairwise disjoint completed rows -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed

variable {ι X : Type*}

/-- The band obtained by completing every radial jump along a tilted horizontal row. -/
def completedRow (coord g : X → ℝ) (z : ι → ℝ × ℝ) (a : ι → ℝ) (q : ℝ) : Set (X × ℝ) :=
  {p | lowerHeight z a (coord p.1, q + g p.1) ≤ p.2 ∧
    p.2 ≤ upperHeight z a (coord p.1, q + g p.1)}

/-- Every completed row meets every vertical fiber. -/
theorem completedRow_fiber_nonempty (coord g : X → ℝ) (z : ι → ℝ × ℝ)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (q : ℝ) (x : X) :
    ∃ y : ℝ, (x, y) ∈ completedRow coord g z a q :=
  ⟨lowerHeight z a (coord x, q + g x), le_rfl,
    lowerHeight_le_upperHeight z ha hs (coord x, q + g x)⟩

/-- Distinct input levels define disjoint completed rows. -/
theorem disjoint_completedRows (coord g : X → ℝ) (z : ι → ℝ × ℝ)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a) {q r : ℝ} (hqr : q ≠ r) :
    Disjoint (completedRow coord g z a q) (completedRow coord g z a r) := by
  apply disjoint_left.mpr
  intro p hpq hpr
  rcases lt_or_gt_of_ne hqr with h | h
  · have ht := upperHeight_lt_lowerHeight z ha hs (coord p.1)
      (add_lt_add_of_lt_of_le h (le_rfl : g p.1 ≤ g p.1))
    exact (not_lt_of_ge (hpr.1.trans hpq.2)) ht
  · have ht := upperHeight_lt_lowerHeight z ha hs (coord p.1)
      (add_lt_add_of_lt_of_le h (le_rfl : g p.1 ≤ g p.1))
    exact (not_lt_of_ge (hpq.1.trans hpr.2)) ht

/-- A bound on the tilt gives a common bounded height interval for a completed row. -/
theorem completedRow_height_bounds (coord g : X → ℝ) (z : ι → ℝ × ℝ)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {W : ℝ} (hg : ∀ x, |g x| ≤ W) (q : ℝ) {p : X × ℝ}
    (hp : p ∈ completedRow coord g z a q) :
    p.2 ∈ Icc (q - W - ∑' j, a j) (q + W + ∑' j, a j) := by
  have hL := abs_le.mp (lowerHeight_displacement z ha hs (coord p.1, q + g p.1))
  have hU := abs_le.mp (upperHeight_displacement z ha hs (coord p.1, q + g p.1))
  have hg' := abs_le.mp (hg p.1)
  constructor <;> linarith [hp.1, hp.2, hL.1, hU.2]

variable [TopologicalSpace X]

/-- Completed rows are closed because their bounding envelopes are semicontinuous. -/
theorem isClosed_completedRow {coord g : X → ℝ} (hc : Continuous coord) (hg : Continuous g)
    (z : ι → ℝ × ℝ) {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (q : ℝ) :
    IsClosed (completedRow coord g z a q) := by
  have hrow : Continuous (fun x ↦ (coord x, q + g x)) :=
    hc.prodMk (continuous_const.add hg)
  have hL := (lowerSemicontinuous_lowerHeight z ha hs).comp hrow
  have hU := (upperSemicontinuous_upperHeight z ha hs).comp hrow
  exact hL.isClosed_epigraph.inter hU.IsClosed_hypograph

/-- Every completed row over a compact base is compact. -/
theorem isCompact_completedRow [CompactSpace X] {coord g : X → ℝ}
    (hc : Continuous coord) (hg : Continuous g) (z : ι → ℝ × ℝ)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {W : ℝ} (hW : ∀ x, |g x| ≤ W) (q : ℝ) :
    IsCompact (completedRow coord g z a q) := by
  apply (isCompact_univ.prod
    (isCompact_Icc (a := q - W - ∑' j, a j) (b := q + W + ∑' j, a j))).of_isClosed_subset
      (isClosed_completedRow hc hg z ha hs q)
  intro p hp
  exact ⟨mem_univ _, completedRow_height_bounds coord g z ha hs hW q hp⟩

omit [TopologicalSpace X] in
/-- A completed row has vertical oscillation at most twice the tilt and weight bounds. -/
theorem completedRow_vertical_bound (coord g : X → ℝ) (z : ι → ℝ × ℝ)
    {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hs : Summable a)
    {W : ℝ} (hW : ∀ x, |g x| ≤ W) (q : ℝ) {p r : X × ℝ}
    (hp : p ∈ completedRow coord g z a q) (hr : r ∈ completedRow coord g z a q) :
    dist p.2 r.2 ≤ 2 * (W + ∑' j, a j) := by
  have hp' := completedRow_height_bounds coord g z ha hs hW q hp
  have hr' := completedRow_height_bounds coord g z ha hs hW q hr
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hp'.1, hp'.2, hr'.1, hr'.2]

end TopologyByExample.Conj5ThinSeed
end

/-! ## Vertical density of the completed rows -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed

variable {ι : Type*}

/-- Every output height belongs to a completed vertical interval. -/
theorem exists_completed_preimage (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (x y : ℝ) :
    ∃ t, lowerHeight z a (x, t) ≤ y ∧ y ≤ upperHeight z a (x, t) := by
  let L : ℝ → ℝ := fun t ↦ lowerHeight z a (x, t)
  let U : ℝ → ℝ := fun t ↦ upperHeight z a (x, t)
  have hL : LowerSemicontinuous L :=
    (lowerSemicontinuous_lowerHeight z ha hs).comp (continuous_const.prodMk continuous_id)
  have hU : UpperSemicontinuous U :=
    (upperSemicontinuous_upperHeight z ha hs).comp (continuous_const.prodMk continuous_id)
  have hcover : (univ : Set ℝ) ⊆ {t | L t ≤ y} ∪ {t | y ≤ U t} := by
    intro t _
    rcases le_total (L t) y with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (lowerHeight_le_upperHeight z ha hs (x, t)))
  have hleft : (univ ∩ {t | L t ≤ y}).Nonempty := by
    refine ⟨y - ∑' j, a j, mem_univ _, ?_⟩
    have h := (abs_le.mp (lowerHeight_displacement z ha hs (x, y - ∑' j, a j))).2
    dsimp [L]
    linarith
  have hright : (univ ∩ {t | y ≤ U t}).Nonempty := by
    refine ⟨y + ∑' j, a j, mem_univ _, ?_⟩
    have h := (abs_le.mp (upperHeight_displacement z ha hs (x, y + ∑' j, a j))).1
    dsimp [U]
    linarith
  obtain ⟨t, _, ht⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    {t | L t ≤ y} {t | y ≤ U t} (hL.isClosed_preimage y)
      (hU.isClosed_preimage y) hcover hleft hright
  exact ⟨t, ht⟩

/-- Dense row input levels meet every open vertical output interval. -/
theorem completed_vertical_dense (z : ι → ℝ × ℝ) {a : ι → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hs : Summable a) (x : ℝ)
    (q : ℕ → ℝ) (hq : DenseRange q)
    (hcenters : ∀ j, (z j).1 = x → (z j).2 ∈ range q)
    {l u : ℝ} (hlu : l < u) :
    ∃ n t, t ∈ Ioo l u ∧ lowerHeight z a (x, q n) ≤ t ∧
      t ≤ upperHeight z a (x, q n) := by
  obtain ⟨y, hly, hyu⟩ := exists_between hlu
  obtain ⟨t, htL, htU⟩ := exists_completed_preimage z ha hs x y
  by_cases hsing : ∃ j, (x, t) = z j
  · obtain ⟨j, hj⟩ := hsing
    obtain ⟨n, hn⟩ := hcenters j (congrArg Prod.fst hj).symm
    have htn : t = q n := (congrArg Prod.snd hj).trans hn.symm
    exact ⟨n, y, ⟨hly, hyu⟩, htn ▸ htL, htn ▸ htU⟩
  · push Not at hsing
    have hEq := (lowerHeight_eq_of_ne z a hsing).trans
      (upperHeight_eq_of_ne z a hsing).symm
    have hty : lowerHeight z a (x, t) = y := le_antisymm htL (hEq ▸ htU)
    have hc : ContinuousAt (fun s : ℝ ↦ lowerHeight z a (x, s)) t :=
      (continuousAt_lowerHeight z ha hs (fun j ↦ Or.inr (hsing j))).comp
        (continuous_const.prodMk continuous_id).continuousAt
    have hmem : {s | lowerHeight z a (x, s) ∈ Ioo l u} ∈ 𝓝 t :=
      hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (hty ▸ ⟨hly, hyu⟩))
    obtain ⟨s, ⟨n, rfl⟩, hsn⟩ := hq.inter_nhds_nonempty hmem
    exact ⟨n, lowerHeight z a (x, q n), hsn, le_rfl,
      lowerHeight_le_upperHeight z ha hs (x, q n)⟩

end TopologyByExample.Conj5ThinSeed
end

/-! ## Oriented radial limits along the tilted rows -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed

/-- Horizontal reflection leaves the radial kernel unchanged. -/
theorem radialKernel_neg_left (x t : ℝ) : radialKernel (-x) t = radialKernel x t := by
  simp only [radialKernel, abs_neg]

/-- A square-root tangent gives an explicit error bound for the positive radial limit. -/
theorem radialKernel_positive_error {h t w : ℝ} (hh : 0 < h) (ht : 0 < t) (hw : 0 < w)
    (hbound : w * Real.sqrt h ≤ t) : |radialKernel h t - 1| ≤ Real.sqrt h / w := by
  have hd : 0 < h + t := add_pos hh ht
  have hk : radialKernel h t ≤ 1 := (abs_le.mp (abs_radialKernel_le_one h t)).2
  rw [abs_of_nonpos (sub_nonpos.mpr hk)]
  have he : -(radialKernel h t - 1) = h / (h + t) := by
    rw [radialKernel, abs_of_pos hh, abs_of_pos ht]
    field_simp
    ring
  rw [he]
  apply (div_le_div_iff₀ hd hw).mpr
  have hs : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hsq : (Real.sqrt h) ^ 2 = h := Real.sq_sqrt hh.le
  nlinarith [mul_nonneg hs hh.le, mul_le_mul_of_nonneg_left hbound hs]

/-- The radial kernel on a tilted row tends to one from the right of every center. -/
theorem tendsto_radial_tilt_right (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (j : ℕ) (hj : 0 < w j) :
    Tendsto (fun x : BaseInterval ↦
      radialKernel ((x : ℝ) - b j) (tilt b w x - tilt b w (b j)))
      (𝓝[Ioi (b j)] (b j)) (𝓝 1) := by
  have hc : Continuous (fun x : BaseInterval ↦ Real.sqrt ((x : ℝ) - b j) / w j) :=
    (Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const)).div_const _
  have hlim : Tendsto (fun x : BaseInterval ↦ Real.sqrt ((x : ℝ) - b j) / w j)
      (𝓝[Ioi (b j)] (b j)) (𝓝 0) := by
    simpa using (hc.tendsto (b j)).mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxr : (b j : ℝ) < x := hx
  rw [Real.dist_eq]
  exact radialKernel_positive_error (sub_pos.mpr hxr)
    (sub_pos.mpr (strictMono_tilt b hw hs hj hx)) hj (tilt_right_lower b hw hs j hx.le)

/-- The radial kernel on a tilted row tends to minus one from the left of every center. -/
theorem tendsto_radial_tilt_left (b : ℕ → BaseInterval) {w : ℕ → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hs : Summable w) (j : ℕ) (hj : 0 < w j) :
    Tendsto (fun x : BaseInterval ↦
      radialKernel ((x : ℝ) - b j) (tilt b w x - tilt b w (b j)))
      (𝓝[Iio (b j)] (b j)) (𝓝 (-1)) := by
  have hc : Continuous (fun x : BaseInterval ↦ Real.sqrt ((b j : ℝ) - x) / w j) :=
    (Real.continuous_sqrt.comp (continuous_const.sub continuous_subtype_val)).div_const _
  have hlim : Tendsto (fun x : BaseInterval ↦ Real.sqrt ((b j : ℝ) - x) / w j)
      (𝓝[Iio (b j)] (b j)) (𝓝 0) := by
    simpa using (hc.tendsto (b j)).mono_left nhdsWithin_le_nhds
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxr : (x : ℝ) < b j := hx
  have hb := radialKernel_positive_error (sub_pos.mpr hxr)
    (sub_pos.mpr (strictMono_tilt b hw hs hj hx)) hj (tilt_left_lower b hw hs j hx.le)
  have he : radialKernel ((b j : ℝ) - x) (tilt b w (b j) - tilt b w x) =
      -radialKernel ((x : ℝ) - b j) (tilt b w x - tilt b w (b j)) := by
    rw [← neg_sub (x : ℝ) (b j), ← neg_sub (tilt b w x) (tilt b w (b j)),
      radialKernel_neg_left, radialKernel_neg]
  rw [he] at hb
  rw [Real.dist_eq]
  convert hb using 1
  rw [show -radialKernel ((x : ℝ) - b j) (tilt b w x - tilt b w (b j)) - 1 =
    -(radialKernel ((x : ℝ) - b j) (tilt b w x - tilt b w (b j)) - (-1)) by ring,
      abs_neg]

end TopologyByExample.Conj5ThinSeed
end
