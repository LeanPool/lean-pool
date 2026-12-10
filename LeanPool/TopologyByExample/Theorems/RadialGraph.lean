/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerConeBlowUp

/-!
# Radial graphs over widely connected metric spaces

We use the oscillating curve of the Miller cone construction over an arbitrary metric
base. Over a nontrivial widely connected base, a totally disconnected fibre preserves
wide connectedness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Topology TopologicalSpace
namespace TopologyByExample
open MillerConeBlowUp
variable {X : Type*} [MetricSpace X]
namespace RadialGraph

/-- The graph map `X → UniformCone D` driven by `dist · p`. -/
def graphMap (p : X) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] (x : X) : UniformCone D :=
  oscCurve (TopologicalSpace.denseSeq D) (dist x p)

/-- The underlying subset of `X × UniformCone D`. -/
def carrier (p : X) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] : Set (X × UniformCone D) :=
  { z | (z.1 ≠ p ∧ z.2 = graphMap p D z.1) ∨
        (z.1 = p ∧ ∃ d : D, z.2 = UniformCone.base d) }

end RadialGraph

/-- Replace a point of the metric space by a closed copy of the separable fibre. -/
abbrev RadialGraph (p : X) (D : Type*) [TopologicalSpace D]
    [Nonempty D] [SeparableSpace D] : Type _ :=
  ↥(RadialGraph.carrier p D)

namespace RadialGraph

variable {p : X} {D : Type*} [TopologicalSpace D]
  [Nonempty D] [SeparableSpace D]

/-- Inclusion of the fibre `D` over `p`. -/
def fibre (d : D) : RadialGraph p D :=
  ⟨(p, UniformCone.base d), Or.inr ⟨rfl, d, rfl⟩⟩

/-- Inclusion of the punctured metric space `{x // x ≠ p}` onto the graph part. -/
def graph (x : ({p}ᶜ : Set X)) : RadialGraph p D :=
  ⟨(x.val, graphMap p D x.val), Or.inl ⟨x.property, rfl⟩⟩

/-- Continuous projection onto `X`. -/
def proj (z : RadialGraph p D) : X := z.val.1

theorem continuous_proj : Continuous (proj (p := p) (D := D)) :=
  continuous_fst.comp continuous_subtype_val

theorem fibre_injective : Function.Injective (fibre (p := p) (D := D)) := by
  intro d₁ d₂ h
  have h2 : UniformCone.base d₁ = UniformCone.base d₂ := congrArg (fun z ↦ z.val.2) h
  exact UniformCone.isEmbedding_base.injective h2

theorem graph_injective : Function.Injective (graph (p := p) (D := D)) := by
  intro x₁ x₂ h
  exact Subtype.ext (congrArg (fun z ↦ z.val.1) h)

theorem fibre_ne_graph (d : D) (x : ({p}ᶜ : Set X)) :
    fibre (p := p) d ≠ graph (p := p) x := by
  intro h
  have h1 : p = x.val := congrArg (fun z ↦ z.val.1) h
  exact x.property h1.symm

theorem mem_range_fibre_iff (z : RadialGraph p D) :
    z ∈ range (fibre (p := p) (D := D)) ↔ z.val.1 = p := by
  constructor
  · rintro ⟨d, rfl⟩; rfl
  · intro h1
    rcases z.property with ⟨hne, _⟩ | ⟨_, d, hd⟩
    · exact (hne h1).elim
    · exact ⟨d, Subtype.ext (Prod.ext h1.symm hd.symm)⟩

theorem mem_range_graph_iff (z : RadialGraph p D) :
    z ∈ range (graph (p := p) (D := D)) ↔ z.val.1 ≠ p := by
  constructor
  · rintro ⟨x, rfl⟩; exact x.property
  · intro hne
    rcases z.property with ⟨_, h2⟩ | ⟨heq, _⟩
    · exact ⟨⟨z.val.1, hne⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
    · exact (hne heq).elim

instance instNonempty : Nonempty (RadialGraph p D) :=
  ⟨fibre (Classical.arbitrary D)⟩

instance instNontrivial [Nontrivial X] : Nontrivial (RadialGraph p D) := by
  obtain ⟨x, hx⟩ := exists_ne p
  exact ⟨⟨fibre (Classical.arbitrary D), graph ⟨x, hx⟩, fibre_ne_graph _ _⟩⟩

theorem not_subsingleton [Nontrivial X] : ¬Subsingleton (RadialGraph p D) :=
  not_subsingleton_iff_nontrivial.2 inferInstance

/-- The fibre map `D → RadialGraph p D` is a closed embedding. -/
theorem isClosedEmbedding_fibre : IsClosedEmbedding (fibre (p := p) (D := D)) := by
  have hcomp : ((↑) : RadialGraph p D → X × UniformCone D) ∘ fibre =
      fun d ↦ (p, UniformCone.base d) := rfl
  have hemb_amb : IsEmbedding (fun d : D ↦ (p, UniformCone.base d)) :=
    (isEmbedding_prodMkRight p).comp UniformCone.isEmbedding_base
  have hemb : IsEmbedding (fibre (p := p) (D := D)) :=
    (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (hcomp ▸ hemb_amb)
  refine ⟨hemb, ?_⟩
  have hrange : range (fibre (p := p) (D := D)) = proj ⁻¹' {p} := by
    ext z
    exact mem_range_fibre_iff z
  rw [hrange]
  exact isClosed_singleton.preimage continuous_proj

/-- `graphMap` is continuous on `{p}ᶜ`. -/
theorem continuous_graphMap_restrict :
    Continuous (fun x : ({p}ᶜ : Set X) ↦ graphMap p D x.val) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hd_pos : 0 < dist x.val p := dist_pos.mpr x.property
  have hdist : ContinuousAt (fun y : ({p}ᶜ : Set X) ↦
      dist y.val p) x :=
    (continuous_subtype_val.dist continuous_const).continuousAt
  exact ContinuousAt.comp (g := oscCurve (TopologicalSpace.denseSeq D))
    (f := fun y : ({p}ᶜ : Set X) ↦ dist y.val p)
    (continuousAt_oscCurve (TopologicalSpace.denseSeq D) hd_pos) hdist

/-- The graph map `{p}ᶜ → RadialGraph p D` is an open embedding. -/
theorem isOpenEmbedding_graph : IsOpenEmbedding (graph (p := p) (D := D)) := by
  have hcont : Continuous (graph (p := p) (D := D)) :=
    (continuous_subtype_val.prodMk continuous_graphMap_restrict).subtype_mk _
  have hemb : IsEmbedding (graph (p := p) (D := D)) :=
    IsEmbedding.of_comp hcont continuous_proj IsEmbedding.subtypeVal
  refine ⟨hemb, ?_⟩
  have hrange : range (graph (p := p) (D := D)) = proj ⁻¹' {p}ᶜ := by
    ext z
    exact mem_range_graph_iff z
  rw [hrange]
  exact isClosed_singleton.isOpen_compl.preimage continuous_proj

/-- The distance function `dist · p` on `X` hits an entire interval
`(0, δ)`. -/
private theorem exists_dist_eq_of_lt [Nontrivial X] [PreconnectedSpace X] (p : X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioo (0 : ℝ) δ,
      ∃ x : X, x ≠ p ∧ dist x p = t := by
  obtain ⟨q, hqp⟩ := exists_ne p
  let δ := dist q p
  have hδ : 0 < δ := dist_pos.mpr hqp
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  let f : X → ℝ := fun x ↦ dist x p
  have hf : Continuous f := continuous_id.dist continuous_const
  have h0 : (0 : ℝ) ∈ range f := ⟨p, dist_self _⟩
  have hq : δ ∈ range f := ⟨q, rfl⟩
  have hIcc : Icc 0 δ ⊆ range f := (isPreconnected_range hf).Icc_subset h0 hq
  obtain ⟨x, hx⟩ := hIcc ⟨ht.1.le, ht.2.le⟩
  refine ⟨x, fun hxe ↦ ?_, hx⟩
  rw [hxe] at hx
  simp only [f, dist_self] at hx
  linarith [ht.1]

/-- The open graph part is dense in `RadialGraph p D`. -/
theorem denseRange_graph [Nontrivial X] [PreconnectedSpace X] :
    DenseRange (graph (p := p) (D := D)) := by
  intro z
  rcases eq_or_ne z.val.1 p with h1 | hne
  · obtain ⟨d, hd⟩ := (mem_range_fibre_iff z).mpr h1
    rw [← hd, mem_closure_iff]
    intro U hUo hfd
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hpU₁, hbU₂, hprod⟩ := isOpen_prod_iff.mp hWo _ _ hfd
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₁o p hpU₁
    have hpre_open : IsOpen (UniformCone.base ⁻¹' U₂) :=
      hU₂o.preimage UniformCone.continuous_base
    have hd_mem : d ∈ UniformCone.base ⁻¹' U₂ := hbU₂
    obtain ⟨m, hm⟩ := (TopologicalSpace.denseRange_denseSeq D).exists_mem_open hpre_open ⟨d, hd_mem⟩
    obtain ⟨δ, hδ, hdist⟩ := exists_dist_eq_of_lt p
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hr hδ)
    obtain ⟨k, hkN, hvisit⟩ := exists_visitIdx_ge m N
    have hmid_lt : midPt k < min r δ := by
      have hle : rightEnd k ≤ 1 / ((N : ℝ) + 1) := by
        unfold rightEnd
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hkN 1)
      exact (midPt_lt_rightEnd k).trans_le (hle.trans hN.le)
    obtain ⟨x, hxp, hxdist⟩ :=
      hdist (midPt k) ⟨midPt_pos k, lt_of_lt_of_le hmid_lt (min_le_right _ _)⟩
    refine ⟨graph ⟨x, hxp⟩, ?_, mem_range_self _⟩
    apply hprod
    refine ⟨hball ?_, ?_⟩
    · change dist x p < r
      rw [hxdist]
      exact lt_of_lt_of_le hmid_lt (min_le_left _ _)
    · change graphMap p D x ∈ U₂
      rw [graphMap, hxdist, oscCurve_midPt, hvisit]
      exact hm
  · exact subset_closure ((mem_range_graph_iff z).mpr hne)

/-! ### Connectedness and wide connectedness -/

/-- `RadialGraph p D` is preconnected. -/
theorem preconnectedSpace [Nontrivial X] [WidelyConnectedSpace X] :
    PreconnectedSpace (RadialGraph p D) := by
  have hpc_punc : IsPreconnected ({p}ᶜ : Set X) :=
    WidelyConnectedSpace.isPreconnected_puncture p
  let _ : PreconnectedSpace ({p}ᶜ : Set X) :=
    isPreconnected_iff_preconnectedSpace.mp hpc_punc
  have hpc_range : IsPreconnected (range (graph (p := p) (D := D))) :=
    isPreconnected_range isOpenEmbedding_graph.continuous
  refine ⟨?_⟩
  rw [← denseRange_graph.closure_eq]
  exact hpc_range.closure

private theorem nonsubsingleton_image [TotallyDisconnectedSpace D] :
    ∀ S : Set (RadialGraph p D),
        IsPreconnected S → ¬S.Subsingleton → ¬(proj '' S).Subsingleton := by
  intro S hSc hSn hsub
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Set.not_subsingleton_iff.mp hSn
  have hproj_eq : proj z₁ = proj z₂ :=
    hsub (mem_image_of_mem proj hz₁) (mem_image_of_mem proj hz₂)
  by_cases hp : proj z₁ = p
  · have hS_sub : S ⊆ range (fibre (p := p) (D := D)) := by
      intro w hw
      rw [mem_range_fibre_iff]
      exact (hsub (mem_image_of_mem proj hw) (mem_image_of_mem proj hz₁)).trans hp
    let S₀ : Set D := fibre ⁻¹' S
    have hS₀_img : fibre '' S₀ = S := by
      ext w
      constructor
      · rintro ⟨d, hd, rfl⟩; exact hd
      · intro hw
        obtain ⟨d, rfl⟩ := hS_sub hw
        exact ⟨d, hw, rfl⟩
    have hS₀_pc : IsPreconnected S₀ :=
      isClosedEmbedding_fibre.isInducing.isPreconnected_image.mp (hS₀_img.symm ▸ hSc)
    obtain ⟨d₁, rfl⟩ := hS_sub hz₁
    obtain ⟨d₂, rfl⟩ := hS_sub hz₂
    have hd_eq : d₁ = d₂ :=
      (isTotallyDisconnected_of_totallyDisconnectedSpace (univ : Set D))
        S₀ (subset_univ _) hS₀_pc hz₁ hz₂
    exact hne (congrArg fibre hd_eq)
  · have hz₁g := (mem_range_graph_iff z₁).mpr hp
    have hp₂ : z₂.val.1 ≠ p := by
      change proj z₂ ≠ p
      rw [← hproj_eq]
      exact hp
    have hz₂g := (mem_range_graph_iff z₂).mpr hp₂
    obtain ⟨x₁, rfl⟩ := hz₁g
    obtain ⟨x₂, rfl⟩ := hz₂g
    exact hne (congrArg graph (Subtype.ext hproj_eq))

instance [Nontrivial X] [WidelyConnectedSpace X] [TotallyDisconnectedSpace D] :
    WidelyConnectedSpace (RadialGraph p D) where
  isPreconnected_univ := preconnectedSpace.isPreconnected_univ
  dense_of_preconnected A hc hn := by
    have hd := WidelyConnectedSpace.dense_of_preconnected (proj '' A)
      (hc.image proj continuous_proj.continuousOn) (nonsubsingleton_image A hc hn)
    apply Dense.of_closure
    apply Dense.mono _ (denseRange_graph (p := p) (D := D))
    rintro _ ⟨x, rfl⟩
    rw [mem_closure_iff]
    intro U hU hx
    have ho := isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap
      _ (hU.preimage isOpenEmbedding_graph.continuous)
    obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩ := hd.exists_mem_open ho ⟨_, x, hx, rfl⟩
    have hneq : proj y ≠ p := he ▸ z.property
    obtain ⟨w, rfl⟩ := (mem_range_graph_iff y).2 hneq
    have hzw : z = w := Subtype.ext he
    exact ⟨graph w, hzw ▸ hz, hy⟩

end RadialGraph
end TopologyByExample
