/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart03
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart02
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart04
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart05
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart06

/-!
# Complete metric biconnected space theorems (part 7)

Consolidated module combining the following components:
- `CompleteBiconnectedThinSeedCrossingLocal`: Excluding a localized generic color interface
- `CompleteBiconnectedThinSeedCrossingRays`: Constancy on generic upper rays
- `CompleteBiconnectedThinSeedNontrivial`: Nonport points in the thin seed
- `CompleteBiconnectedThinSeedParametrizationTools`: Boundary traces and oriented Cantor
  parametrizations
- `CompleteBiconnectedThinSeedParametrizationPorts`: Indexed ports and the trace interface
- `CompleteBiconnectedThinSeedParametrizationTraceTools`: Propagating generic fiber colors to
  the thin seed
- `CompleteBiconnectedThinSeedParametrizationTrace`: Trace laws and port detection from generic
  fiber constancy
- `CompleteBiconnectedThinSeedParametrization`: Parametrized thin seeds in the CH carrier
- `CompleteBiconnectedCompleteMetricTools`: Helpers for assembling the complete metric
  counterexample
- `CompleteBiconnectedCompletePieces`: Actual normalized complete pieces
- `CompleteBiconnectedCompleteObstructions`: Actual coloring obstructions in the padded complete
  pieces

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Excluding a localized generic color interface -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- Generic coordinates have singleton fibers in every completed row. -/
theorem lower_eq_upper_of_generic {F : Set Ambient} {c : Horizontal}
    (hc : c ∈ d.genericCoordinates F) (n : ℕ) : d.lower n c = d.upper n c := by
  apply d.singleton_fiber
  rintro ⟨k, hk⟩
  exact hc (Or.inl ⟨(n, k), hk⟩)

/-- A lower endpoint is continuous at every point where its band is a singleton. -/
theorem continuousAt_lower_of_eq {n : ℕ} {c : Horizontal}
    (hc : d.lower n c = d.upper n c) : ContinuousAt (d.lower n) c := by
  apply continuousAt_iff_lower_upperSemicontinuousAt.mpr
  refine ⟨d.lower_semicontinuous n c, ?_⟩
  intro y hy
  have hy' : d.upper n c < y := hc ▸ hy
  filter_upwards [d.upper_semicontinuous n c y hy'] with x hx
  exact (d.lower_le_upper n x).trans_lt hx

/-- An internal midpoint above the boundary and away from a finite deletion
survives in the actual punctured seed. -/
theorem internal_port_mem_thin_diff {n k : ℕ} (hn : n ≠ 0) {F : Set Ambient}
    (hupper : d.port (n, k) ∈ d.upperDomain)
    (hF : d.coordinate (n, k) ∉ Prod.fst '' F) : d.port (n, k) ∈ d.thin \ F := by
  refine ⟨Or.inr ⟨⟨d.port_mem_strip _, hupper⟩, ?_⟩, ?_⟩
  · rintro ⟨l, hl⟩
    exact hn (congrArg Prod.fst (d.coordinate_injective hl).symm)
  · intro h
    exact hF ⟨d.port (n, k), h, rfl⟩

/-- A closed color interface localized to one internal row cannot occur at a
generic point when both colors are genuine relative closure points. -/
theorem no_localized_generic_interface {F : Set Ambient} (hF : F.Finite)
    {A B : Set Ambient} (hA : IsClosed A) (hB : IsClosed B)
    (hcover : d.upperDomain ⊆ A ∪ B)
    (havoid : Disjoint (d.thin \ F) (A ∩ B))
    {n : ℕ} (hn : n ≠ 0) {c : Horizontal} (hcG : c ∈ d.genericCoordinates F)
    {t : ℝ} (hrow : (c, t) ∈ d.row n)
    {U : Set Horizontal} (hU : IsOpen U) (hcU : c ∈ U) {α β : ℝ}
    (hαt : α < t) (htβ : t < β) (hupper : U ×ˢ Ioo α β ⊆ d.upperDomain)
    (hinterface : ∀ p ∈ U ×ˢ Ioo α β, p.1 ∈ d.genericCoordinates F →
      p ∈ A ∩ B → p ∈ d.row n)
    (hpA : ((⟨c, hcG⟩, t) : ↥(d.genericCoordinates F) × ℝ) ∈
      closure (d.genericEmbedding F ⁻¹' (A \ B)))
    (hpB : ((⟨c, hcG⟩, t) : ↥(d.genericCoordinates F) × ℝ) ∈
      closure (d.genericEmbedding F ⁻¹' (B \ A))) : False := by
  let G := d.genericCoordinates F
  let emb := d.genericEmbedding F
  let g : G → ℝ := fun x ↦ d.lower n x
  let UG : Set G := Subtype.val ⁻¹' U
  let cg : G := ⟨c, hcG⟩
  have hceq : d.lower n c = t :=
    le_antisymm hrow.1 (by simpa only [d.lower_eq_upper_of_generic hcG n] using hrow.2)
  have hgc : g cg = t := hceq
  have hg : ContinuousAt g cg :=
    (d.continuousAt_lower_of_eq (d.lower_eq_upper_of_generic hcG n)).comp
      continuous_subtype_val.continuousAt
  obtain ⟨a, hαa, hat⟩ := exists_between hαt
  obtain ⟨b, htb, hbβ⟩ := exists_between htβ
  have hcovG : UG ×ˢ Ioo α β ⊆ emb ⁻¹' A ∪ emb ⁻¹' B :=
    fun p hp ↦ hcover (hupper ⟨hp.1, hp.2⟩)
  have hintG : ∀ p ∈ UG ×ˢ Ioo α β, p ∈ emb ⁻¹' A ∩ emb ⁻¹' B → p.2 = g p.1 := by
    intro p hp h
    have hr := hinterface (emb p) ⟨hp.1, hp.2⟩ p.1.property h
    have hr' : d.lower n p.1.val ≤ p.2 ∧ p.2 ≤ d.upper n p.1.val := hr
    rw [← d.lower_eq_upper_of_generic p.1.property n] at hr'
    exact (le_antisymm hr'.1 hr'.2).symm
  obtain ⟨V, hV, hcV, hVU, hbands⟩ := opposite_bands_of_graph_interface
    (hA.preimage (d.isEmbedding_genericEmbedding F).continuous)
    (hB.preimage (d.isEmbedding_genericEmbedding F).continuous)
    (hU.preimage continuous_subtype_val) (show cg ∈ UG from hcU) hg hαa
    (hgc ▸ hat) (hgc ▸ htb) hbβ hcovG hintG
    (show (cg, g cg) ∈ closure (emb ⁻¹' A \ emb ⁻¹' B) by simpa [hgc, emb] using hpA)
    (show (cg, g cg) ∈ closure (emb ⁻¹' B \ emb ⁻¹' A) by simpa [hgc, emb] using hpB)
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hV
  have hcW : c ∈ W := by
    change cg ∈ Subtype.val ⁻¹' W
    rw [hWV]
    exact hcV
  let O : Set Horizontal := W ∩ U ∩
    {x | a < d.lower n x} ∩ {x | d.upper n x < b} ∩ (Prod.fst '' F)ᶜ
  have hO : IsOpen O := (((hW.inter hU).inter
    ((d.lower_semicontinuous n).isOpen_preimage a)).inter
    ((d.upper_semicontinuous n).isOpen_preimage b)).inter (hF.image Prod.fst).isClosed.isOpen_compl
  have hcO : c ∈ O := by
    refine ⟨⟨⟨⟨hcW, hcU⟩, ?_⟩, ?_⟩, ?_⟩
    · change a < d.lower n c
      rw [hceq]
      exact hat
    · change d.upper n c < b
      rw [← d.lower_eq_upper_of_generic hcG n, hceq]
      exact htb
    · exact fun h ↦ hcG (Or.inr h)
  obtain ⟨k, hkO⟩ := (d.dense_coordinate n).exists_mem_open hO ⟨c, hcO⟩
  have hkW : d.coordinate (n, k) ∈ W := hkO.1.1.1.1
  have hkm : d.midpoint (n, k) ∈ Ioo a b :=
    ⟨hkO.1.1.2.trans (d.lower_lt_midpoint _), (d.midpoint_lt_upper _).trans hkO.1.2⟩
  have hport : d.port (n, k) ∈ d.thin \ F := d.internal_port_mem_thin_diff hn
    (hupper ⟨hkO.1.1.1.2, hαa.trans hkm.1, hkm.2.trans hbβ⟩) hkO.2
  have hGdense : Dense G := d.dense_genericCoordinates hF.countable
  have hband_transfer {C D : Set Ambient} (hC : IsClosed C) (hD : IsClosed D)
      (hbands : OppositeBands (emb ⁻¹' C) (emb ⁻¹' D) V g a b) :
      d.port (n, k) ∈ C ∩ D := by
    have hVmem (x : Horizontal) (hxG : x ∈ G) (hxW : x ∈ W) : (⟨x, hxG⟩ : G) ∈ V := by
      rw [← hWV]
      exact hxW
    refine ⟨d.port_mem_of_lower_region hGdense hW hkW hC ?_,
      d.port_mem_of_upper_region hGdense hW hkW hD ?_⟩
    · intro x hxG hxW hx
      exact hbands.1 ⟨x, hxG⟩ (hVmem x hxG hxW) _ hkm hx
    · intro x hxG hxW hx
      have hx' : g ⟨x, hxG⟩ < d.midpoint (n, k) :=
        (d.lower_le_upper n x).trans_lt hx
      exact hbands.2 ⟨x, hxG⟩ (hVmem x hxG hxW) _ hkm hx'
  apply disjoint_left.mp havoid hport
  rcases hbands with h | h
  · exact hband_transfer hA hB h
  · exact (hband_transfer hB hA h).symm

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Constancy on generic upper rays -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- A seed point whose coordinate is generic belongs to the generic actual set. -/
theorem mem_genericPoints_of_mem_thin {F : Set Ambient} {p : Ambient}
    (hp : p ∈ d.thin) (hc : p.1 ∈ d.genericCoordinates F) : p ∈ d.genericPoints F := by
  refine ⟨d.thin_subset_strip hp, ?_, hc⟩
  rcases hp with ⟨k, rfl⟩ | hp
  · exact False.elim (hc (Or.inl ⟨(0, k), rfl⟩))
  · exact hp.1.2

/-- Continuous binary colorings remain constant on generic upper rays after
an arbitrary finite deletion from the seed. -/
theorem generic_ray_constant {F : Set Ambient} (hF : F.Finite)
    (f : ↥(d.thin \ F) → Bool) (hf : Continuous f) (x y : ↥(d.thin \ F))
    (hx : x.val.1 ∈ d.genericCoordinates F) (hxy : x.val.1 = y.val.1) : f x = f y := by
  by_contra hne
  have hxp := d.mem_genericPoints_of_mem_thin x.property.1 hx
  have hyp := d.mem_genericPoints_of_mem_thin y.property.1 (hxy ▸ hx)
  have hH := d.genericInterface_nonempty_of_ne hF.countable f hxp hyp hxy hne
  obtain ⟨n, hn, p, hp, U, α, β, hU, hpU, hpI, hupper, hlocal⟩ :=
    d.exists_interface_rectangle hF.countable f hf hH
  have hrow := hlocal p ⟨hpU, hpI⟩ hp.2.2 hp.1
  apply d.no_localized_generic_interface hF isClosed_closure isClosed_closure
    (d.upperDomain_subset_colorClosure_union hF.countable f)
    (d.colorClosure_inter_avoids f hf).symm hn hp.2.2 hrow hU hpU hpI.1 hpI.2 hupper hlocal
  · exact d.generic_colorClosure_regular f hf false
      (show d.genericEmbedding F (⟨p.1, hp.2.2⟩, p.2) ∈ d.colorClosure f false from hp.1.1)
  · exact d.generic_colorClosure_regular f hf true
      (show d.genericEmbedding F (⟨p.1, hp.2.2⟩, p.2) ∈ d.colorClosure f true from hp.1.2)

/-- The undeleted seed has constant binary color on each generic upper ray. -/
theorem generic_ray_constant_empty (f : d.Space → Bool) (hf : Continuous f) (x y : d.Space)
    (hx : d.projection x ∈ d.genericCoordinates ∅) (hxy : d.projection x = d.projection y) :
    f x = f y := by
  let into : ↥(d.thin \ (∅ : Set Ambient)) → d.Space := fun z ↦ ⟨z.val, z.property.1⟩
  have hi : Continuous into := continuous_subtype_val.subtype_mk _
  exact d.generic_ray_constant finite_empty (f ∘ into) (hf.comp hi)
    ⟨x.val, x.property, notMem_empty _⟩ ⟨y.val, y.property, notMem_empty _⟩ hx hxy

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Nonport points in the thin seed -/

noncomputable section
open Set Topology

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- A generic coordinate cannot be a boundary-port coordinate. -/
theorem not_boundaryCoordinates_of_generic {F : Set Ambient} {c : Horizontal}
    (hc : c ∈ d.genericCoordinates F) : c ∉ d.boundaryCoordinates := by
  rintro ⟨k, hk⟩
  exact hc (Or.inl ⟨(0, k), hk⟩)

/-- Finite deletion leaves a point outside the boundary-port set. -/
theorem exists_nonport_avoiding {F : Set Ambient} (hF : F.Finite) :
    ∃ x : d.Space, x ∉ range d.boundaryPort ∧ x.val ∉ F := by
  let : Nonempty Horizontal := ⟨d.coordinate (0, 0)⟩
  obtain ⟨c, hc⟩ := (d.dense_genericCoordinates hF.countable).nonempty
  obtain ⟨t, ht, htF⟩ := d.exists_thin_fiber_avoiding
    (d.not_boundaryCoordinates_of_generic hc) hF
  refine ⟨⟨(c, t), ht⟩, ?_, htF⟩
  rintro ⟨k, hk⟩
  have he : d.coordinate (0, k) = c := congrArg (fun x : d.Space ↦ d.projection x) hk
  exact hc (Or.inl ⟨(0, k), he⟩)

/-- Every actual thin seed has a point outside its boundary ports. -/
theorem exists_nonport : ∃ x : d.Space, x ∉ range d.boundaryPort := by
  obtain ⟨x, hx, _⟩ := d.exists_nonport_avoiding (F := ∅) finite_empty
  exact ⟨x, hx⟩

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Boundary traces and oriented Cantor parametrizations -/

noncomputable section
open Set Topology TopologicalSpace Filter Metric

namespace TopologyByExample.Conj5ThinSeed

open Conj5CantorHomeomorph

/-- The two local restrictions on a boundary-port coloring. -/
structure TraceRegular (B : Set Horizontal) (f : Horizontal → Bool) : Prop where
  /-- Near a coordinate outside the ports, all nearby ports have one color. -/
  at_nonport : ∀ x ∉ B, ∃ v : Bool, ∀ᶠ y in 𝓝 x, y ∈ B → f y = v
  /-- Ports approaching a port from the left eventually have its color. -/
  at_port : ∀ x ∈ B, ∀ᶠ y in 𝓝[Iio x] x, y ∈ B → f y = f x

/-- A dense set has an injective left-approaching sequence at a left accumulation point. -/
theorem exists_left_sequence_of_mem_closure {B : Set Horizontal} (hB : Dense B)
    {x : Horizontal} (hx : x ∈ closure (Iio x)) :
    ∃ a : ℕ → Horizontal, Function.Injective a ∧
      (∀ n, a n ∈ B ∧ a n < x) ∧ Tendsto a atTop (𝓝 x) := by
  apply exists_injective_sequence_tendsto (A := B ∩ Iio x)
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hzx, hzε⟩ := Metric.mem_closure_iff.mp hx ε hε
    have hzlow : (x : ℝ) - ε < z := by
      have hh : |(x : ℝ) - z| < ε := hzε
      linarith [(abs_lt.mp hh).2]
    let U : Set Horizontal := (Subtype.val : Horizontal → ℝ) ⁻¹' Ioo ((x : ℝ) - ε) x
    have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨y, hyU, hyB⟩ := hB.inter_open_nonempty U hU ⟨z, hzlow, hzx⟩
    refine ⟨y, ⟨hyB, hyU.2⟩, ?_⟩
    change |(x : ℝ) - y| < ε
    rw [abs_of_pos (sub_pos.mpr hyU.2)]
    linarith [hyU.1]
  · exact fun h ↦ lt_irrefl x h.2

/-- A common limit of opposite colors admits a parametrization violating
boundary trace regularity. -/
theorem exists_obstructing_homeomorph {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [ZeroDimensionalSpace Y] [PerfectSpace Y] [Nonempty Y]
    {B : Set Horizontal} (hB : Dense B) (hBc : B.Countable)
    {x₀ : Horizontal} (hxB : x₀ ∈ B) (hxleft : x₀ ∈ closure (Iio x₀))
    {E : Set Y} (hE : Dense E) (hEc : E.Countable) (color : Y → Bool)
    {r : Y} {a b : ℕ → Y}
    (haE : ∀ n, a n ∈ E) (hbE : ∀ n, b n ∈ E)
    (haC : ∀ n, color (a n) = false) (hbC : ∀ n, color (b n) = true)
    (ha : Tendsto a atTop (𝓝 r)) (hb : Tendsto b atTop (𝓝 r)) :
    ∃ e : Horizontal ≃ₜ Y, e '' B = E ∧
      ¬∃ f : Horizontal → Bool, TraceRegular B f ∧ ∀ x ∈ B, f x = color (e x) := by
  let : CompactSpace Horizontal := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let : TotallyDisconnectedSpace Horizontal :=
    totallyDisconnectedSpace_subtype_iff.mpr
      BernsteinMeagreReservoir.totallyDisconnected_cantorSet
  let : PerfectSpace Horizontal := Conj5CantorCenters.cantor_perfectSpace
  let : Nonempty Horizontal := ⟨x₀⟩
  by_cases hrE : r ∈ E
  · let A : Set Y := {y | y ∈ E ∧ color y ≠ color r}
    have hrA : r ∉ A := fun h ↦ h.2 rfl
    have hrcl : r ∈ closure A := by
      cases hcr : color r with
      | false =>
        exact mem_closure_of_tendsto hb (Eventually.of_forall fun n ↦
          ⟨hbE n, by simp [hbC n, hcr]⟩)
      | true =>
        exact mem_closure_of_tendsto ha (Eventually.of_forall fun n ↦
          ⟨haE n, by simp [haC n, hcr]⟩)
    obtain ⟨s, hsi, hsB, hs⟩ := exists_left_sequence_of_mem_closure hB hxleft
    obtain ⟨t, hti, htA, ht⟩ := exists_injective_sequence_tendsto hrcl hrA
    obtain ⟨e, her, hest, heB⟩ := exists_homeomorph_sequences hB hBc hE hEc hs ht hsi hti
      (fun n he ↦ lt_irrefl x₀ (he ▸ (hsB n).2))
      (fun n he ↦ hrA (he ▸ htA n))
      ⟨fun _ ↦ hrE, fun _ ↦ hxB⟩
      (fun n ↦ ⟨fun _ ↦ (htA n).1, fun _ ↦ (hsB n).1⟩)
    refine ⟨e, heB, ?_⟩
    rintro ⟨f, hf, hfc⟩
    have hsleft : Tendsto s atTop (𝓝[Iio x₀] x₀) :=
      tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall fun n ↦ (hsB n).2⟩
    obtain ⟨n, hn⟩ := (hsleft.eventually (hf.at_port x₀ hxB)).exists
    have he := hn (hsB n).1
    rw [hfc _ (hsB n).1, hfc _ hxB, her, hest n] at he
    exact (htA n).2 he
  · obtain ⟨e, heB⟩ := exists_homeomorph_dense hB hBc hE hEc
    refine ⟨e, heB, ?_⟩
    rintro ⟨f, hf, hfc⟩
    have hrB : e.symm r ∉ B := by
      intro h
      exact hrE (heB ▸ ⟨e.symm r, h, e.apply_symm_apply r⟩)
    obtain ⟨v, hv⟩ := hf.at_nonport (e.symm r) hrB
    have hmem (y : Y) (hy : y ∈ E) : e.symm y ∈ B := by
      rw [← heB] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      simpa using hx
    obtain ⟨n, hn⟩ := ((e.symm.continuous.tendsto r).comp ha |>.eventually hv).exists
    obtain ⟨m, hm⟩ := ((e.symm.continuous.tendsto r).comp hb |>.eventually hv).exists
    have hn' := hn (hmem _ (haE n))
    have hm' := hm (hmem _ (hbE m))
    change f (e.symm (a n)) = v at hn'
    change f (e.symm (b m)) = v at hm'
    rw [hfc _ (hmem _ (haE n)), e.apply_symm_apply, haC n] at hn'
    rw [hfc _ (hmem _ (hbE m)), e.apply_symm_apply, hbC m] at hm'
    exact Bool.false_ne_true (hn'.trans hm'.symm)

end TopologyByExample.Conj5ThinSeed
end

/-! ## Indexed ports and the trace interface -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5ThinSeed

/-- The neighborhood conclusions of the thin-seed crossing argument. -/
structure TraceLaws (d : StripData) : Prop where
  /-- Nonport coordinates have a neighborhood of monochromatic boundary ports. -/
  nonport : ∀ (f : d.Space → Bool), Continuous f → ∀ c ∉ d.boundaryCoordinates,
    ∃ U : Set Horizontal, IsOpen U ∧ c ∈ U ∧
      ∃ v : Bool, ∀ k, d.coordinate (0, k) ∈ U → f (d.boundaryPort k) = v
  /-- Boundary ports have their own color on all sufficiently close ports to the left. -/
  port : ∀ (f : d.Space → Bool), Continuous f → ∀ k,
    ∃ U : Set Horizontal, IsOpen U ∧ d.coordinate (0, k) ∈ U ∧
      ∀ l, d.coordinate (0, l) ∈ U → d.coordinate (0, l) < d.coordinate (0, k) →
        f (d.boundaryPort l) = f (d.boundaryPort k)

namespace StripData

variable (d : StripData)

/-- The unique boundary port over a horizontal boundary coordinate. -/
def portAt (c : d.boundaryCoordinates) : d.Space :=
  d.boundaryPort c.property.choose

/-- The port chosen by its coordinate has exactly that coordinate. -/
theorem projection_portAt (c : d.boundaryCoordinates) :
    d.projection (d.portAt c) = c.val := c.property.choose_spec

/-- Coordinate indexing recovers the original enumerated port. -/
theorem portAt_coordinate (k : ℕ) :
    d.portAt ⟨d.coordinate (0, k), ⟨k, rfl⟩⟩ = d.boundaryPort k :=
  (d.projection_eq_iff _ k).mp (d.projection_portAt _)

/-- A point over a boundary coordinate is its coordinate-indexed port. -/
theorem eq_portAt_of_projection_eq (x : d.Space) (c : d.boundaryCoordinates)
    (h : d.projection x = c.val) : x = d.portAt c := by
  apply (d.projection_eq_iff x c.property.choose).mp
  exact h.trans c.property.choose_spec.symm

/-- Horizontal coordinate indexing is injective on the ports. -/
theorem portAt_injective : Function.Injective d.portAt := by
  intro x y h
  apply Subtype.ext
  rw [← d.projection_portAt x, ← d.projection_portAt y, h]

/-- Coordinate-indexed and enumerated ports have the same range. -/
theorem range_portAt : range d.portAt = range d.boundaryPort := by
  ext p
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.property.choose, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨d.coordinate (0, k), ⟨k, rfl⟩⟩, d.portAt_coordinate k⟩

/-- The coordinate-indexed port set is closed. -/
theorem isClosed_range_portAt : IsClosed (range d.portAt) :=
  d.range_portAt ▸ d.isClosed_boundaryPorts

/-- The coordinate-indexed port set is discrete. -/
theorem isDiscrete_range_portAt : IsDiscrete (range d.portAt) :=
  d.range_portAt ▸ d.isDiscrete_boundaryPorts

/-- The horizontal boundary coordinates form a countable dense set. -/
theorem countable_boundaryCoordinates : d.boundaryCoordinates.Countable := countable_range _

/-- The horizontal boundary coordinates are dense. -/
theorem dense_boundaryCoordinates : Dense d.boundaryCoordinates := d.dense_coordinate 0

/-- A total horizontal trace, with an immaterial value away from the boundary coordinates. -/
def portTrace (f : d.Space → Bool) (c : Horizontal) : Bool := by
  classical
  exact if hc : c ∈ d.boundaryCoordinates then f (d.portAt ⟨c, hc⟩) else false

/-- The horizontal trace evaluates to the original color at an enumerated port. -/
theorem portTrace_coordinate (f : d.Space → Bool) (k : ℕ) :
    d.portTrace f (d.coordinate (0, k)) = f (d.boundaryPort k) := by
  simp only [portTrace,
    dite_eq_left (show d.coordinate (0, k) ∈ d.boundaryCoordinates from ⟨k, rfl⟩)]
  rw [d.portAt_coordinate]

/-- Neighborhood trace laws imply the filter formulation of trace regularity. -/
theorem traceRegular_portTrace (h : TraceLaws d) {f : d.Space → Bool} (hf : Continuous f) :
    TraceRegular d.boundaryCoordinates (d.portTrace f) := by
  constructor
  · intro c hc
    obtain ⟨U, hU, hcU, v, hv⟩ := h.nonport f hf c hc
    refine ⟨v, (show ∀ᶠ y in 𝓝 c, y ∈ U from hU.mem_nhds hcU).mono ?_⟩
    rintro y hy ⟨k, rfl⟩
    exact (d.portTrace_coordinate f k).trans (hv k hy)
  · rintro c ⟨k, rfl⟩
    obtain ⟨U, hU, hcU, hv⟩ := h.port f hf k
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hcU), self_mem_nhdsWithin] with y hy hyl
    rintro ⟨l, rfl⟩
    rw [d.portTrace_coordinate, d.portTrace_coordinate]
    exact hv l hy hyl

end StripData

end TopologyByExample.Conj5ThinSeed
end

/-! ## Propagating generic fiber colors to the thin seed -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5ThinSeed

/-- Monochromatic surviving generic fibers in an intermediate seed subset. -/
def RayConstant (d : StripData) (F S : Set Ambient) (f : S → Bool) : Prop :=
  ∀ x y : S, x.val.1 ∈ d.genericCoordinates F → x.val.1 = y.val.1 → f x = f y

namespace StripData

variable (d : StripData)

/-- Generic points are dense in every intermediate subspace containing them. -/
theorem dense_genericPoints_intermediate {F S : Set Ambient} (hF : F.Countable)
    (hGS : d.genericPoints F ⊆ S) (hS : S ⊆ d.thin) :
    Dense {p : S | p.val ∈ d.genericPoints F} := by
  apply IsInducing.subtypeVal.dense_iff.mpr
  have he : (Subtype.val : S → Ambient) '' {p : S | p.val ∈ d.genericPoints F} =
      d.genericPoints F := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hp
      exact ⟨⟨p, hGS hp⟩, hp, rfl⟩
  rw [he]
  exact fun p ↦ d.thin_subset_closure_genericPoints hF (hS p.property)

/-- A continuous binary coloring is constant on the seed part of a rectangle around any point. -/
theorem exists_monochrome_rectangle {S : Set Ambient} {f : S → Bool}
    (hf : Continuous f) (p : S) :
    ∃ (U : Set Horizontal) (V : Set ℝ), IsOpen U ∧ IsOpen V ∧
      p.val.1 ∈ U ∧ p.val.2 ∈ V ∧ ∀ q : S, q.val ∈ U ×ˢ V → f q = f p := by
  obtain ⟨O, hO, he⟩ := isOpen_induced_iff.mp
    (hf.isOpen_preimage {f p} (isOpen_discrete _))
  have hpO : p.val ∈ O := by
    change p ∈ (Subtype.val : S → Ambient) ⁻¹' O
    rw [he]
    rfl
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.mp hO p.val.1 p.val.2 hpO
  refine ⟨U, V, hU, hV, hpU, hpV, ?_⟩
  intro q hq
  have hqO : q ∈ (Subtype.val : S → Ambient) ⁻¹' O := hUV hq
  rw [he] at hqO
  exact hqO

/-- A color fixed on generic fibers over an open window is fixed on all surviving points there. -/
theorem color_eq_on_window {F S : Set Ambient} (hF : F.Countable)
    (hGS : d.genericPoints F ⊆ S) (hS : S ⊆ d.thin) {f : S → Bool} (hf : Continuous f)
    {U : Set Horizontal} (hU : IsOpen U) {v : Bool}
    (hgen : ∀ p : S, p.val ∈ d.genericPoints F → p.val.1 ∈ U → f p = v) :
    ∀ p : S, p.val.1 ∈ U → f p = v := by
  let A : Set S := {p | p.val.1 ∉ U} ∪ {p | f p = v}
  have hAc : IsClosed A :=
    ((hU.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))).union
      (isClosed_singleton.preimage hf)
  have hGA : {p : S | p.val ∈ d.genericPoints F} ⊆ A := by
    intro p hp
    by_cases hpU : p.val.1 ∈ U
    · exact Or.inr (hgen p hp hpU)
    · exact Or.inl hpU
  have hAll := closure_minimal hGA hAc
  rw [(d.dense_genericPoints_intermediate hF hGS hS).closure_eq] at hAll
  intro p hp
  exact (hAll (mem_univ p)).resolve_left (fun h ↦ h hp)

/-- A monochrome rectangle meeting the upper ray over every base point colors all those fibers. -/
theorem color_eq_of_rectangle {F S : Set Ambient} (hF : F.Countable)
    (hGS : d.genericPoints F ⊆ S) (hS : S ⊆ d.thin) {f : S → Bool} (hf : Continuous f)
    (hRay : RayConstant d F S f) {U : Set Horizontal} {V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hVray : ∀ c ∈ U, (V ∩ Ioi (d.upper 0 c)).Nonempty)
    {v : Bool} (hrect : ∀ p : S, p.val ∈ U ×ˢ V → f p = v) :
    ∀ p : S, p.val.1 ∈ U → f p = v := by
  apply d.color_eq_on_window hF hGS hS hf hU
  intro p hp hpU
  obtain ⟨t, htS, htV⟩ := (d.dense_generic_fiber hp.2.2).exists_mem_open
    (hV.inter isOpen_Ioi) (hVray p.val.1 hpU)
  have htG : (p.val.1, t) ∈ d.genericPoints F := ⟨htS, htV.2, hp.2.2⟩
  let q : S := ⟨(p.val.1, t), hGS htG⟩
  exact (hRay p q hp.2.2 rfl).trans (hrect q ⟨hpU, htV.1⟩)

/-- A surviving point in the upper domain has a monochromatic horizontal window. -/
theorem exists_monochrome_window {F S : Set Ambient} (hF : F.Countable)
    (hGS : d.genericPoints F ⊆ S) (hS : S ⊆ d.thin) {f : S → Bool} (hf : Continuous f)
    (hRay : RayConstant d F S f) (p : S) (hp : p.val ∈ d.upperDomain) :
    ∃ U : Set Horizontal, IsOpen U ∧ p.val.1 ∈ U ∧
      ∀ q : S, q.val.1 ∈ U → f q = f p := by
  obtain ⟨U, V, hU, hV, hpU, hpV, hrect⟩ := exists_monochrome_rectangle hf p
  obtain ⟨U', V', hU', hV', hpU', hpV', hdom⟩ :=
    isOpen_prod_iff.mp d.isOpen_upperDomain p.val.1 p.val.2 hp
  refine ⟨U ∩ U', hU.inter hU', ⟨hpU, hpU'⟩, ?_⟩
  apply d.color_eq_of_rectangle hF hGS hS hf hRay (hU.inter hU') (hV.inter hV')
  · intro c hc
    exact ⟨p.val.2, ⟨hpV, hpV'⟩,
      hdom (show (c, p.val.2) ∈ U' ×ˢ V' from ⟨hc.2, hpV'⟩)⟩
  · intro q hq
    exact hrect q ⟨hq.1.1, hq.2.1⟩

end StripData

end TopologyByExample.Conj5ThinSeed
end

/-! ## Trace laws and port detection from generic fiber constancy -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5ThinSeed.StripData

variable (d : StripData)

/-- The two boundary trace laws follow from generic fiber constancy. -/
theorem traceLaws_of_rayConstant
    (hRay : ∀ f : d.Space → Bool, Continuous f → RayConstant d ∅ d.thin f) : TraceLaws d := by
  have hGS : d.genericPoints ∅ ⊆ d.thin :=
    fun p hp ↦ (d.genericPoints_subset hp).1
  constructor
  · intro f hf c hc
    obtain ⟨t, ht, _⟩ := d.exists_thin_fiber_avoiding hc finite_empty
    let p : d.Space := ⟨(c, t), ht⟩
    have hp : p.val ∈ d.upperDomain := by
      rcases ht with ⟨k, hk⟩ | ht
      · exact False.elim (hc ⟨k, congrArg Prod.fst hk⟩)
      · exact ht.1.2
    obtain ⟨U, hU, hcU, hcol⟩ := d.exists_monochrome_window countable_empty hGS
      Subset.rfl hf (hRay f hf) p hp
    exact ⟨U, hU, hcU, f p, fun k hk ↦ hcol (d.boundaryPort k) hk⟩
  · intro f hf k
    obtain ⟨U, V, hU, hV, hcU, hmV, hrect⟩ := exists_monochrome_rectangle hf (d.boundaryPort k)
    have hlim : ∀ᶠ c in 𝓝[Iio (d.coordinate (0, k))] (d.coordinate (0, k)),
        d.upper 0 c < d.midpoint (0, k) :=
      (d.left_limit (0, k)).snd_nhds.eventually (Iio_mem_nhds (d.lower_lt_midpoint (0, k)))
    obtain ⟨R, hRn, hR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hlim
    obtain ⟨W, hWsub, hW, hcW⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hcU) hRn)
    have hcol := d.color_eq_of_rectangle countable_empty hGS Subset.rfl hf (hRay f hf)
      (hW.inter isOpen_Iio) hV
      (fun c hc ↦ ⟨d.midpoint (0, k), hmV, hR ⟨(hWsub hc.1).2, hc.2⟩⟩)
      (fun p hp ↦ hrect p ⟨(hWsub hp.1.1).1, hp.2⟩)
    exact ⟨W, hW, hcW, fun l hl hlt ↦ hcol (d.boundaryPort l) ⟨hl, hlt⟩⟩

/-- Every color in a finite ambient puncture occurs at one of its surviving boundary ports. -/
theorem exists_port_same_color {F : Set Ambient} (hF : F.Finite)
    {f : ↥(d.thin \ F) → Bool} (hf : Continuous f) (hRay : RayConstant d F (d.thin \ F) f)
    (p : ↥(d.thin \ F)) :
    ∃ (k : ℕ) (hk : d.port (0, k) ∉ F),
      f ⟨d.port (0, k), d.boundary_port_mem_thin k, hk⟩ = f p := by
  rcases p.property.1 with ⟨k, hk⟩ | hp
  · have hkF : d.port (0, k) ∉ F := fun h ↦ p.property.2 (hk ▸ h)
    exact ⟨k, hkF, congrArg f (Subtype.ext hk)⟩
  · obtain ⟨U, hU, hpU, hcol⟩ := d.exists_monochrome_window hF.countable
      d.genericPoints_subset sdiff_subset hf hRay p hp.1.2
    let : PerfectSpace Horizontal := Conj5CantorCenters.cantor_perfectSpace
    have hd := d.dense_boundaryCoordinates.sdiff_finite (hF.image Prod.fst)
    obtain ⟨c, ⟨⟨k, rfl⟩, hcF⟩, hcU⟩ := hd.exists_mem_open hU ⟨p.val.1, hpU⟩
    have hkF : d.port (0, k) ∉ F := fun h ↦ hcF ⟨d.port (0, k), h, rfl⟩
    exact ⟨k, hkF, hcol ⟨d.port (0, k), d.boundary_port_mem_thin k, hkF⟩ hcU⟩

/-- The actual thin seed satisfies the two boundary trace laws. -/
theorem traceLaws : TraceLaws d :=
  d.traceLaws_of_rayConstant (fun f hf ↦ d.generic_ray_constant_empty f hf)

/-- Every color after a finite deletion from the seed occurs at a surviving boundary port. -/
theorem detects_ports (F : Set d.Space) (hF : F.Finite)
    (f : ↥(Fᶜ) → Bool) (hf : Continuous f) (x : ↥(Fᶜ)) :
    ∃ (k : ℕ) (hk : d.boundaryPort k ∉ F), f ⟨d.boundaryPort k, hk⟩ = f x := by
  let F' : Set Ambient := (Subtype.val : d.Space → Ambient) '' F
  let into : ↥(d.thin \ F') → ↥(Fᶜ) := fun p ↦
    ⟨⟨p.val, p.property.1⟩, fun h ↦ p.property.2 ⟨⟨p.val, p.property.1⟩, h, rfl⟩⟩
  have hi : Continuous into :=
    (continuous_subtype_val.subtype_mk (fun p : ↥(d.thin \ F') ↦ p.property.1)).subtype_mk _
  let x' : ↥(d.thin \ F') := ⟨x.val.val, x.val.property, by
    rintro ⟨p, hp, hpx⟩
    exact x.property (Subtype.ext hpx ▸ hp)⟩
  have hF' : F'.Finite := hF.image Subtype.val
  obtain ⟨k, hk, he⟩ := d.exists_port_same_color hF' (hf.comp hi)
    (d.generic_ray_constant hF' (f ∘ into) (hf.comp hi)) x'
  have hkF : d.boundaryPort k ∉ F := fun h ↦ hk ⟨d.boundaryPort k, h, rfl⟩
  exact ⟨k, hkF, he⟩

end TopologyByExample.Conj5ThinSeed.StripData
end

/-! ## Parametrized thin seeds in the CH carrier -/

noncomputable section
open Set Topology TopologicalSpace Filter Cardinal

namespace TopologyByExample.Conj5ThinSeed

open Conj5Carrier MillerPlane

/-- A horizontal Cantor parametrization into a specified carrier. -/
structure Parametrization (d : StripData) (D M : Set carrier) where
  /-- The compact Cantor image. -/
  piece : CantorPiece D
  /-- The image is contained in the carrier. -/
  subset : piece.points ⊆ M
  /-- The chosen horizontal homeomorphism. -/
  homeomorph : Horizontal ≃ₜ piece.points
  /-- Boundary coordinates correspond exactly to core points. -/
  core_image : homeomorph '' d.boundaryCoordinates = piece.coreTrace

namespace Parametrization

variable {d : StripData} {D M : Set carrier} (P : Parametrization d D M)

/-- Core labels occurring in the compact piece. -/
def labels : Set D := {k | k.val ∈ P.piece.points}

/-- The exact correspondence between occurring core labels and boundary coordinates. -/
def labelEquiv : P.labels ≃ d.boundaryCoordinates where
  toFun k := ⟨P.homeomorph.symm ⟨k.val.val, k.property⟩, by
    have hk : (⟨k.val.val, k.property⟩ : P.piece.points) ∈ P.piece.coreTrace := k.val.property
    rw [← P.core_image] at hk
    obtain ⟨x, hx, he⟩ := hk
    rw [← he, P.homeomorph.symm_apply_apply]
    exact hx⟩
  invFun c := ⟨⟨(P.homeomorph c.val).val, by
    have hh := P.core_image ▸ (show P.homeomorph c.val ∈
      P.homeomorph '' d.boundaryCoordinates from ⟨c.val, c.property, rfl⟩)
    exact hh⟩, (P.homeomorph c.val).property⟩
  left_inv k := by
    apply Subtype.ext
    apply Subtype.ext
    change (P.homeomorph (P.homeomorph.symm ⟨k.val.val, k.property⟩)).val = k.val.val
    exact congrArg Subtype.val (P.homeomorph.apply_symm_apply _)
  right_inv c := by
    apply Subtype.ext
    exact P.homeomorph.symm_apply_apply _

/-- The port indexed by an occurring core label. -/
def port (k : P.labels) : d.Space := d.portAt (P.labelEquiv k)

/-- Core labels index distinct seed ports. -/
theorem port_injective : Function.Injective P.port :=
  d.portAt_injective.comp P.labelEquiv.injective

/-- The label-indexed port set is precisely the original boundary-port set. -/
theorem range_port : range P.port = range d.boundaryPort := by
  rw [← d.range_portAt]
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨P.labelEquiv k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨P.labelEquiv.symm k, congrArg d.portAt (P.labelEquiv.apply_symm_apply k)⟩

/-- The continuous map from the thin seed into the carrier. -/
def map (x : d.Space) : M :=
  ⟨(P.homeomorph (d.projection x)).val, P.subset (P.homeomorph _).property⟩

/-- The parametrized map is continuous. -/
theorem continuous_map : Continuous P.map :=
  ((continuous_subtype_val.comp P.homeomorph.continuous).comp d.continuous_projection).subtype_mk _

/-- Each label-indexed port maps to that core label. -/
theorem map_port (k : P.labels) : (P.map (P.port k)).val = k.val.val := by
  change (P.homeomorph (d.projection (d.portAt (P.labelEquiv k)))).val = k.val.val
  rw [d.projection_portAt]
  exact congrArg Subtype.val (P.homeomorph.apply_symm_apply _)

/-- Every fiber over a core point is the singleton port carrying that label. -/
theorem eq_port_of_map_val_eq (x : d.Space) (k : D) (h : (P.map x).val = k.val) :
    ∃ hk : k ∈ P.labels, x = P.port ⟨k, hk⟩ := by
  have hk : k ∈ P.labels := by
    change k.val ∈ P.piece.points
    rw [← h]
    exact (P.homeomorph (d.projection x)).property
  refine ⟨hk, d.eq_portAt_of_projection_eq x (P.labelEquiv ⟨k, hk⟩) ?_⟩
  change d.projection x = P.homeomorph.symm ⟨k.val, hk⟩
  apply P.homeomorph.injective
  rw [P.homeomorph.apply_symm_apply]
  exact Subtype.ext h

end Parametrization

/-- The binary color assigned by a carrier coloring, with red represented by false. -/
def coreColor {D : Set carrier} (c : Coloring D) (x : carrier) : Bool := by
  classical
  exact decide (x ∉ c.red)

/-- Every carrier coloring admits a parametrized seed whose prescribed port colors do not extend. -/
theorem exists_obstructing_parametrization (hCH : continuum.{0} = aleph 1)
    (d : StripData) (htrace : TraceLaws d) (c : Coloring core.points) :
    ∃ P : Parametrization d core.points (constructedSet hCH),
      Disjoint P.piece.points c.deleted ∧
      ¬∃ f : d.Space → Bool, Continuous f ∧
        ∀ k, f (d.boundaryPort k) = coreColor c (P.map (d.boundaryPort k)).val := by
  classical
  obtain ⟨C, hCM, hCP, r, a, b, hrC, haC, hbC, ha, hb⟩ := exists_constructed_witness hCH c
  let a' (n : ℕ) : C.points := ⟨a n, (haC n).2⟩
  let b' (n : ℕ) : C.points := ⟨b n, (hbC n).2⟩
  let r' : C.points := ⟨r, hrC⟩
  let color (y : C.points) : Bool := coreColor c y.val
  have ha' : Tendsto a' atTop (𝓝 r') := tendsto_subtype_rng.mpr ha
  have hb' : Tendsto b' atTop (𝓝 r') := tendsto_subtype_rng.mpr hb
  obtain ⟨e, he, hbad⟩ := exists_obstructing_homeomorph
    d.dense_boundaryCoordinates d.countable_boundaryCoordinates
    (show d.coordinate (0, 0) ∈ d.boundaryCoordinates from ⟨0, rfl⟩)
    (d.left_accumulation (0, 0)) C.dense_coreTrace (C.countable_coreTrace core.countable)
    color (fun n ↦ (c.red_subset (haC n).1).1) (fun n ↦ (hbC n).1.1)
    (fun n ↦ by simp [color, coreColor, a', (haC n).1])
    (fun n ↦ by
      have hn : b n ∉ c.red := fun h ↦ (hbC n).1.2 (Or.inr h)
      simp [color, coreColor, b', hn]) ha' hb'
  let P : Parametrization d core.points (constructedSet hCH) := ⟨C, hCM, e, he⟩
  refine ⟨P, hCP, ?_⟩
  rintro ⟨f, hf, hfc⟩
  apply hbad
  refine ⟨d.portTrace f, d.traceRegular_portTrace htrace hf, ?_⟩
  rintro x ⟨k, rfl⟩
  exact (d.portTrace_coordinate f k).trans (hfc k)

/-- Each carrier coloring has an actual parametrized thin seed detecting it. -/
theorem exists_obstructing_seed (hCH : continuum.{0} = aleph 1)
    (d : StripData) (c : Coloring core.points) :
    ∃ P : Parametrization d core.points (constructedSet hCH),
      Disjoint P.piece.points c.deleted ∧
      ¬∃ f : d.Space → Bool, Continuous f ∧
        ∀ k, f (d.boundaryPort k) = coreColor c (P.map (d.boundaryPort k)).val :=
  exists_obstructing_parametrization hCH d d.traceLaws c

end TopologyByExample.Conj5ThinSeed
end

/-! ## Helpers for assembling the complete metric counterexample -/

noncomputable section
open Set Topology TopologicalSpace Function

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- The nontrivial connected carrier continuum is infinite. -/
theorem infinite_ambient_carrier : Infinite carrier := by
  apply infinite_univ_iff.mp
  intro h
  have hs := isPreconnected_univ.isDiscrete_iff_subsingleton.mp h.isDiscrete
  obtain ⟨x, y, hxy⟩ := exists_pair_ne carrier
  exact hxy (hs (mem_univ x) (mem_univ y))

/-- The fixed dense core is infinite. -/
theorem infinite_core : Infinite core.points := by
  have := infinite_ambient_carrier
  exact Set.infinite_coe_iff.mpr core.dense.infinite

/-- A nonconstant binary coloring gives an enumerated finite-puncture requirement. -/
theorem exists_coloring_of_bool {D : Set carrier} (P : Set D) (hP : P.Finite)
    (χ : D → Bool) (hχ : ∃ x ∉ P, ∃ y ∉ P, χ x ≠ χ y) :
    ∃ c : Coloring D, c.deleted = (Subtype.val : D → carrier) '' P ∧
      ∀ k : D, k ∉ P → Conj5ThinSeed.coreColor c k.val = χ k := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hχ
  have hfalse : ∃ k ∉ P, χ k = false := by
    cases hxχ : χ x <;> cases hyχ : χ y
    · exact False.elim (hxy (hxχ.trans hyχ.symm))
    · exact ⟨x, hx, hxχ⟩
    · exact ⟨y, hy, hyχ⟩
    · exact False.elim (hxy (hxχ.trans hyχ.symm))
  have htrue : ∃ k ∉ P, χ k = true := by
    cases hxχ : χ x <;> cases hyχ : χ y
    · exact False.elim (hxy (hxχ.trans hyχ.symm))
    · exact ⟨y, hy, hyχ⟩
    · exact ⟨x, hx, hxχ⟩
    · exact False.elim (hxy (hxχ.trans hyχ.symm))
  let R : Set carrier := Subtype.val '' {k : D | k ∉ P ∧ χ k = false}
  have hR : R ⊆ D \ (Subtype.val : D → carrier) '' P := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨k.property, ?_⟩
    rintro ⟨l, hl, he⟩
    exact hk.1 (Subtype.val_injective he ▸ hl)
  have hRn : R.Nonempty := by
    obtain ⟨k, hk, he⟩ := hfalse
    exact ⟨k.val, k, ⟨hk, he⟩, rfl⟩
  have hBn : (D \ ((Subtype.val : D → carrier) '' P ∪ R)).Nonempty := by
    obtain ⟨k, hk, he⟩ := htrue
    refine ⟨k.val, k.property, ?_⟩
    rintro (⟨l, hl, hle⟩ | ⟨l, hl, hle⟩)
    · exact hk (Subtype.val_injective hle ▸ hl)
    · have hlk := Subtype.val_injective hle
      have hh := hl.2
      rw [hlk, he] at hh
      contradiction
  let c : Coloring D := ⟨Subtype.val '' P, hP.image _,
    (by rintro _ ⟨k, _, rfl⟩; exact k.property), R, hR, hRn, hBn⟩
  refine ⟨c, rfl, ?_⟩
  intro k hk
  change decide (k.val ∉ c.red) = χ k
  have he : k.val ∈ c.red ↔ χ k = false := by
    constructor
    · rintro ⟨l, hl, hle⟩
      exact Subtype.val_injective hle ▸ hl.2
    · intro h
      exact ⟨k, ⟨hk, h⟩, rfl⟩
  cases h : χ k <;> simp [he, h]

end Conj5Carrier

namespace MetricAmalgam.Padding

variable {X Y K : Type*} [MetricSpace X] [MetricSpace Y] {L : Set K} {p : L → X}

/-- Robust detection of port colors is unchanged by transporting a compatible metric. -/
theorem DetectsPortColors.homeomorph (hdet : DetectsPortColors L p) (h : X ≃ₜ Y) :
    DetectsPortColors L (h ∘ p) := by
  intro F hF f hf y
  let P : Set X := h ⁻¹' F
  have hP : P.Finite := hF.preimage h.injective.injOn
  let into : ↥(Pᶜ) → ↥(Fᶜ) := fun x ↦ ⟨h x, x.property⟩
  have hinto : Continuous into := (h.continuous.comp continuous_subtype_val).subtype_mk _
  have hy : h.symm y.val ∉ P := by
    intro hp
    exact y.property (by simpa only [P, mem_preimage, h.apply_symm_apply] using hp)
  obtain ⟨k, hk, he⟩ := hdet P hP (f ∘ into) (hf.comp hinto) ⟨h.symm y.val, hy⟩
  refine ⟨k, hk, ?_⟩
  simpa only [Function.comp_apply, into, h.apply_symm_apply] using he

end MetricAmalgam.Padding

end TopologyByExample
end

/-! ## Actual normalized complete pieces -/

noncomputable section
open Set Topology TopologicalSpace Function

namespace TopologyByExample.Conj5CompletePieces

open Conj5ThinSeed MetricAmalgam MillerPlane

/-- The thin seed with a chosen compatible complete metric. -/
def Raw (d : StripData) := d.Space

namespace Raw

variable (d : StripData)

instance : TopologicalSpace (Raw d) := inferInstanceAs (TopologicalSpace d.Space)
instance : PolishSpace (Raw d) := inferInstanceAs (PolishSpace d.Space)
instance : MetricSpace (Raw d) := completelyMetrizableMetric (Raw d)
instance : CompleteSpace (Raw d) := complete_completelyMetrizableMetric (Raw d)
instance : TotallyDisconnectedSpace (Raw d) := inferInstanceAs (TotallyDisconnectedSpace d.Space)

/-- The chosen complete metric induces the original seed topology. -/
def homeomorph : Raw d ≃ₜ d.Space := Homeomorph.refl _

/-- The boundary ports in the complete-metric copy of the seed. -/
def ports : Set (Raw d) := (homeomorph d) ⁻¹' range d.boundaryPort

instance : Countable (ports d) :=
  ((countable_range d.boundaryPort).preimage (homeomorph d).injective).to_subtype

instance : DiscreteTopology (ports d) := by
  change DiscreteTopology (range d.boundaryPort)
  exact isDiscrete_iff_discreteTopology.mp d.isDiscrete_boundaryPorts

/-- The boundary-port set is closed in the complete-metric seed. -/
theorem isClosed_ports : IsClosed (ports d) :=
  d.isClosed_boundaryPorts.preimage (homeomorph d).continuous

/-- A continuous real coordinate separating all boundary ports by at least one. -/
def separator : C(Raw d, ℝ) := separatingFunction (ports d) (isClosed_ports d)

end Raw

variable {d : StripData} {D M : Set carrier} (P : Parametrization d D M)

/-- The bounded carrier used for nonexpanding coordinate maps. -/
abbrev Carrier (M : Set carrier) := BoundedMetric M

/-- The full unit-discrete core. -/
abbrev Core (D : Set carrier) := DiscreteCore D

/-- The parametrized map out of the complete-metric seed. -/
def rawMap : C(Raw d, Carrier M) :=
  ⟨fun x ↦ ⟨P.map (Raw.homeomorph d x)⟩,
    BoundedMetric.homeomorph.symm.continuous.comp
      (P.continuous_map.comp (Raw.homeomorph d).continuous)⟩

/-- The bounded complete normalization of one parametrized seed. -/
abbrev Normalized := NormalizedMetric (Raw.separator d) (rawMap P)

/-- Normalization preserves the original seed topology. -/
def normalizedHomeomorph : Normalized P ≃ₜ d.Space :=
  (MetricAmalgam.normalizedHomeomorph (Raw.separator d) (rawMap P)).trans (Raw.homeomorph d)

/-- The original port with its normalized metric. -/
def normalizedPort (k : P.labels) : Normalized P := (normalizedHomeomorph P).symm (P.port k)

/-- The carrier map on the normalized piece. -/
def normalizedMap (x : Normalized P) : Carrier M :=
  rawMap P (MetricAmalgam.normalizedHomeomorph (Raw.separator d) (rawMap P) x)

/-- The normalized carrier map is nonexpanding. -/
theorem lipschitz_normalizedMap : LipschitzWith 1 (normalizedMap P) :=
  lipschitz_normalized_map (Raw.separator d) (rawMap P) (fun _ _ ↦ BoundedMetric.dist_le_one _ _)

/-- Distinct ports have exact unit distance in the normalized metric. -/
theorem normalizedPort_dist {k l : P.labels} (hkl : k ≠ l) :
    dist (normalizedPort P k) (normalizedPort P l) = 1 := by
  apply normalized_dist_eq_one
  have hk : (Raw.homeomorph d).symm (P.port k) ∈ Raw.ports d := by
    change P.port k ∈ range d.boundaryPort
    rw [← P.range_port]
    exact mem_range_self k
  have hl : (Raw.homeomorph d).symm (P.port l) ∈ Raw.ports d := by
    change P.port l ∈ range d.boundaryPort
    rw [← P.range_port]
    exact mem_range_self l
  exact separatingFunction_dist (Raw.ports d) (Raw.isClosed_ports d) ⟨_, hk⟩ ⟨_, hl⟩
    (fun h ↦ hkl (P.port_injective ((Raw.homeomorph d).symm.injective
      (congrArg Subtype.val h))))

/-- Add all missing core labels to the normalized piece. -/
abbrev Space := Padding (Normalized P) D P.labels

/-- The entire discrete core embedded in one padded piece. -/
def port : Core D → Space P := Padding.port P.labels (normalizedPort P)

/-- The padded core inclusion is isometric. -/
theorem isometry_port : Isometry (port P) :=
  Padding.isometry_port P.labels (normalizedPort P) (fun _ _ h ↦ normalizedPort_dist P h)

/-- The original thin seed included in the padded complete piece. -/
def inclusion (x : d.Space) : Space P := UnitSum.inl ((normalizedHomeomorph P).symm x)

/-- The original seed inclusion is continuous. -/
theorem continuous_inclusion : Continuous (inclusion P) :=
  (UnitSum.isometry_inl (fun _ _ ↦ BoundedMetric.dist_le_one _ _)).continuous.comp
    (normalizedHomeomorph P).symm.continuous

/-- Every label present in the parametrization is included at its original port. -/
theorem port_eq_inclusion (k : P.labels) :
    port P ⟨k.val⟩ = inclusion P (P.port k) := Padding.port_mem _ _ _ k.property

variable (hDM : D ⊆ M)

/-- The core-label inclusion in the bounded carrier. -/
def coreMap (k : D) : Carrier M := ⟨⟨k.val, hDM k.property⟩⟩

/-- The map from the padded piece to the bounded carrier. -/
def map : Space P → Carrier M := Padding.map P.labels (normalizedMap P) (coreMap hDM)

/-- Padding preserves the unit Lipschitz bound of the carrier map. -/
theorem lipschitz_map : LipschitzWith 1 (map P hDM) :=
  Padding.lipschitz_map P.labels (normalizedMap P) (coreMap hDM) (lipschitz_normalizedMap P)
    BoundedMetric.dist_le_one

/-- The padded map takes every port to its prescribed carrier label. -/
theorem map_port (k : Core D) : map P hDM (port P k) = coreMap hDM k.val := by
  apply Padding.map_port
  intro l
  apply congrArg BoundedMetric.mk
  apply Subtype.ext
  exact P.map_port l

/-- Core labels remain distinct in the bounded carrier. -/
theorem coreMap_injective : Injective (coreMap hDM) := by
  intro k l h
  apply Subtype.ext
  have hval : (coreMap hDM k).val = (coreMap hDM l).val :=
    congrArg (fun z : Carrier M ↦ z.val) h
  exact congrArg (fun z : M ↦ z.val) hval

/-- Every padded fiber over a core point consists of its one core port. -/
theorem eq_port_of_map_eq (x : Space P) (k : Core D)
    (hx : map P hDM x = coreMap hDM k.val) : x = port P k := by
  apply Padding.eq_port_of_map_eq P.labels (normalizedPort P) (normalizedMap P) (coreMap hDM)
    (coreMap_injective hDM) _ x k hx
  intro y l hy
  have hval : (normalizedMap P y).val = (coreMap hDM l).val :=
    congrArg (fun z : Carrier M ↦ z.val) hy
  have hy' : (P.map (normalizedHomeomorph P y)).val = l.val :=
    congrArg (fun z : M ↦ z.val) hval
  obtain ⟨hl, heq⟩ := P.eq_port_of_map_val_eq (normalizedHomeomorph P y) l hy'
  refine ⟨hl, (normalizedHomeomorph P).injective ?_⟩
  simpa only [normalizedPort, Homeomorph.apply_symm_apply] using heq

omit hDM in
/-- The inclusion of the raw seed is injective. -/
theorem inclusion_injective : Injective (inclusion P) :=
  (UnitSum.isometry_inl (fun _ _ ↦ BoundedMetric.dist_le_one _ _)).injective.comp
    (normalizedHomeomorph P).symm.injective

omit hDM in
/-- An original nonport remains outside the entire padded core. -/
theorem inclusion_notMem_range_port {x : d.Space} (hx : x ∉ range d.boundaryPort) :
    inclusion P x ∉ range (port P) := by
  classical
  rintro ⟨k, hk⟩
  by_cases hkl : k.val ∈ P.labels
  · have he : port P k = inclusion P (P.port ⟨k.val, hkl⟩) := by
      change port P ⟨k.val⟩ = _
      exact port_eq_inclusion P ⟨k.val, hkl⟩
    have heq := inclusion_injective P (he.symm.trans hk)
    apply hx
    rw [← P.range_port]
    exact ⟨⟨k.val, hkl⟩, heq⟩
  · have he : port P k = UnitSum.inr ⟨⟨k.val, hkl⟩⟩ :=
      Padding.port_notMem P.labels (normalizedPort P) _ hkl
    rw [he] at hk
    have hsum : Sum.inr (DiscreteCore.mk (⟨k.val, hkl⟩ : ↥(P.labelsᶜ))) =
        Sum.inl ((normalizedHomeomorph P).symm x) :=
      congrArg (fun z : Space P ↦ z.val) hk
    cases hsum

omit hDM in
/-- Reindexing the original boundary ports by carrier labels preserves robust color detection. -/
theorem detects_original_ports : Padding.DetectsPortColors P.labels P.port := by
  intro F hF f hf x
  obtain ⟨k, hk, heq⟩ := d.detects_ports F hF f hf x
  have hmem : d.boundaryPort k ∈ range P.port := by
    rw [P.range_port]
    exact mem_range_self k
  obtain ⟨l, hl⟩ := hmem
  refine ⟨l, hl ▸ hk, ?_⟩
  convert heq using 1
  congr 1
  exact Subtype.ext hl

omit hDM in
/-- Every color after finite deletion from a padded normalized piece occurs at a core port. -/
theorem detects_ports (F : Set (Space P)) (hF : F.Finite)
    (f : ↥(Fᶜ) → Bool) (hf : Continuous f) (x : ↥(Fᶜ)) :
    ∃ (k : Core D) (hk : port P k ∉ F), f ⟨port P k, hk⟩ = f x := by
  have hn : Padding.DetectsPortColors P.labels (normalizedPort P) :=
    (detects_original_ports P).homeomorph (normalizedHomeomorph P).symm
  exact Padding.detectsPortColors P.labels (normalizedPort P)
    (fun _ _ ↦ BoundedMetric.dist_le_one _ _) hn F hF f hf x

/-- The padded map restricts to the parametrized original map. -/
theorem map_inclusion (x : d.Space) : map P hDM (inclusion P x) = ⟨P.map x⟩ := rfl

/-- Every normalized padded piece is complete. -/
theorem completeSpace : CompleteSpace (Space P) := inferInstance

/-- Every normalized padded piece is totally disconnected. -/
theorem totallyDisconnectedSpace : TotallyDisconnectedSpace (Space P) := inferInstance

end TopologyByExample.Conj5CompletePieces
end

/-! ## Actual coloring obstructions in the padded complete pieces -/

noncomputable section
open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5Complete

open Conj5Carrier Conj5ThinSeed MetricAmalgam

/-- All parametrized Cantor pieces in the actual CH carrier. -/
abbrev Index (hCH : continuum.{0} = aleph 1) (d : StripData) :=
  Parametrization d Conj5Carrier.core.points (constructedSet hCH)

/-- Every nonconstant coloring has an actual obstructing padded complete piece. -/
theorem exists_obstructing_piece (hCH : continuum.{0} = aleph 1) (d : StripData)
    (Q : Set (Conj5CompletePieces.Core Conj5Carrier.core.points)) (hQ : Q.Finite)
    (χ : Conj5CompletePieces.Core Conj5Carrier.core.points → Bool)
    (hχ : ∃ k ∉ Q, ∃ l ∉ Q, χ k ≠ χ l) :
    ∃ P : Index hCH d,
      ObstructsColor (fun P : Index hCH d ↦ Conj5CompletePieces.port P)
        (fun P ↦ Conj5CompletePieces.isometry_port P) P Q χ := by
  classical
  let Q₀ : Set Conj5Carrier.core.points := DiscreteCore.mk ⁻¹' Q
  have hQ₀ : Q₀.Finite := hQ.preimage (by
    intro x _ y _ he
    exact congrArg DiscreteCore.val he)
  have hχ₀ : ∃ k ∉ Q₀, ∃ l ∉ Q₀, χ ⟨k⟩ ≠ χ ⟨l⟩ := by
    obtain ⟨k, hk, l, hl, hkl⟩ := hχ
    exact ⟨k.val, hk, l.val, hl, hkl⟩
  obtain ⟨c, hcQ, hcχ⟩ := exists_coloring_of_bool Q₀ hQ₀ (fun k ↦ χ ⟨k⟩) hχ₀
  obtain ⟨P, hPQ, hobs⟩ := exists_obstructing_seed hCH d c
  have hQL : ∀ k ∈ Q, k.val ∉ P.labels := by
    intro k hk hkL
    apply hPQ.notMem_of_mem_left hkL
    rw [hcQ]
    exact ⟨k.val, hk, rfl⟩
  have hinc (x : d.Space) : Conj5CompletePieces.inclusion P x ∉
      Conj5CompletePieces.port P '' Q := by
    rintro ⟨⟨k⟩, hk, he⟩
    have hnot := hQL ⟨k⟩ hk
    change Padding.port P.labels (Conj5CompletePieces.normalizedPort P) ⟨k⟩ =
      UnitSum.inl ((Conj5CompletePieces.normalizedHomeomorph P).symm x) at he
    rw [Padding.port_notMem _ _ _ hnot] at he
    cases congrArg (fun z : Conj5CompletePieces.Space P ↦ z.val) he
  refine ⟨P, ?_⟩
  intro f hf hext
  let into : d.Space → ↥((Conj5CompletePieces.port P '' Q)ᶜ) :=
    fun x ↦ ⟨Conj5CompletePieces.inclusion P x, hinc x⟩
  have hinto : Continuous into := (Conj5CompletePieces.continuous_inclusion P).subtype_mk _
  apply hobs
  refine ⟨f ∘ into, hf.comp hinto, ?_⟩
  intro n
  obtain ⟨k, hk⟩ : d.boundaryPort n ∈ range P.port :=
    P.range_port.symm ▸ mem_range_self n
  have hkQ : (DiscreteCore.mk k.val) ∉ Q := fun h ↦ hQL ⟨k.val⟩ h k.property
  have hport : Conj5CompletePieces.port P ⟨k.val⟩ =
      Conj5CompletePieces.inclusion P (d.boundaryPort n) :=
    (Conj5CompletePieces.port_eq_inclusion P k).trans
      (congrArg (Conj5CompletePieces.inclusion P) hk)
  have hfport : f (into (d.boundaryPort n)) = χ ⟨k.val⟩ := by
    have he := hext ⟨⟨k.val⟩, hkQ⟩
    convert he using 1
    congr 1
    exact Subtype.ext hport.symm
  have hmap : (P.map (d.boundaryPort n)).val = k.val.val := by
    rw [← hk]
    exact P.map_port k
  change f (into (d.boundaryPort n)) = coreColor c (P.map (d.boundaryPort n)).val
  rw [hfport, hmap]
  exact (hcχ k.val hkQ).symm

/-- There is at least one parametrized piece in the actual family. -/
theorem nonempty_index (hCH : continuum.{0} = aleph 1) (d : StripData) :
    Nonempty (Index hCH d) := by
  let c := Classical.choice (nonempty_coloring Conj5Carrier.core)
  obtain ⟨P, _, _⟩ := exists_obstructing_seed hCH d c
  exact ⟨P⟩

end TopologyByExample.Conj5Complete
end
