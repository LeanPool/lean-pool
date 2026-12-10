/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.NoetherianSpace
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.CountableDispersionSet
public import LeanPool.TopologyByExample.Theorems.GridProperties
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint
public import LeanPool.TopologyByExample.Theorems.UniformCone

/-!
# Triage batch 10 theorems

Formalizations resolving unary operator transfer candidates from open-problem triage batch 10:

* `ClosedExtension` preserves `HasCountableDispersionSet`, `HasNontrivialConvergentSequence`,
  `RadialSpace`, `SequentialSpace`, `FrechetUrysohnSpace`, `CountablyTightSpace`, countable extent,
  limit-point compactness, and `¬ closed-discrete-continuum`, and reflects `ContainsBetaNat`.
* `OnePoint` reflects `NoetherianSpace`, `HereditarilyLindelofSpace`, and `ContainsBetaNat`, and
  preserves `HasClosedPoint` and `BaireSpace`.
* `ℕ → X` preserves `HasClosedPoint`.
* `UniformCone` preserves `PseudocompactSpace`.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace TopologyByExample

universe u v

/-! ### Shared helper for reflecting `ContainsBetaNat` through a co-singleton embedding -/

private theorem continuous_ultrafilter_map {α β : Type*} (g : α → β) :
    Continuous (Ultrafilter.map g : Ultrafilter α → Ultrafilter β) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨s, rfl⟩
  change IsOpen {u : Ultrafilter α | g ⁻¹' s ∈ u}
  exact isOpen_generateFrom_of_mem ⟨g ⁻¹' s, rfl⟩

private theorem isEmbedding_ultrafilter_map_of_injective {α β : Type*} {g : α → β}
    (hg : Function.Injective g) :
    IsEmbedding (Ultrafilter.map g : Ultrafilter α → Ultrafilter β) := by
  refine (continuous_ultrafilter_map g).isClosedEmbedding ?_ |>.isEmbedding
  intro u v huv
  ext s
  have h1 : g '' s ∈ Ultrafilter.map g u ↔ g '' s ∈ Ultrafilter.map g v := by rw [huv]
  simpa only [Ultrafilter.mem_map, hg.preimage_image] using h1

private theorem containsBetaNat_of_embedding_compl_singleton {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {ι : X → Y} (hι : IsEmbedding ι) (p : Y) (hrange : range ι = {p}ᶜ)
    (hY : ContainsBetaNat Y) : ContainsBetaNat X := by
  obtain ⟨f, hf⟩ := hY
  let e0 : ℕ → ℕ := fun n ↦ 2 * n
  let e1 : ℕ → ℕ := fun n ↦ 2 * n + 1
  have he0 : Function.Injective e0 := fun a b h ↦ by dsimp [e0] at h; omega
  have he1 : Function.Injective e1 := fun a b h ↦ by dsimp [e1] at h; omega
  have hdisj : Disjoint (range (Ultrafilter.map e0)) (range (Ultrafilter.map e1)) := by
    rw [Set.disjoint_left]
    rintro w ⟨u, rfl⟩ ⟨v, hv⟩
    have h0 : range e0 ∈ Ultrafilter.map e0 u := by
      rw [Ultrafilter.mem_map]
      have : e0 ⁻¹' range e0 = Set.univ := by ext n; simp
      rw [this]
      exact Filter.univ_mem
    have h1 : range e1 ∈ Ultrafilter.map e1 v := by
      rw [Ultrafilter.mem_map]
      have : e1 ⁻¹' range e1 = Set.univ := by ext n; simp
      rw [this]
      exact Filter.univ_mem
    rw [hv] at h1
    have hinter : (range e0 ∩ range e1) ∈ Ultrafilter.map e0 u := Filter.inter_mem h0 h1
    have hempty : range e0 ∩ range e1 = ∅ := by
      ext k
      simp only [mem_inter_iff, mem_range, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨a, rfl⟩ ⟨b, hb⟩
      dsimp [e0, e1] at hb
      omega
    rw [hempty] at hinter
    exact (Ultrafilter.map e0 u).empty_notMem hinter
  have hsub_or : (∀ u, f (Ultrafilter.map e0 u) ≠ p) ∨ (∀ u, f (Ultrafilter.map e1 u) ≠ p) := by
    by_contra h
    push Not at h
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
    have heq : Ultrafilter.map e0 u = Ultrafilter.map e1 v := hf.injective (hu.trans hv.symm)
    exact Set.disjoint_left.1 hdisj ⟨u, rfl⟩ ⟨v, heq.symm⟩
  have lift : ∀ (e : ℕ → ℕ), Function.Injective e →
      (∀ u, f (Ultrafilter.map e u) ≠ p) → ContainsBetaNat X := by
    intro e he hne
    have hmem : ∀ u, f (Ultrafilter.map e u) ∈ range ι := fun u ↦ by
      rw [hrange]
      exact hne u
    choose g hg using hmem
    have hcomp : ι ∘ g = f ∘ Ultrafilter.map e := funext hg
    have hfe : IsEmbedding (f ∘ Ultrafilter.map e) :=
      hf.comp (isEmbedding_ultrafilter_map_of_injective he)
    have hgemb : IsEmbedding g := by
      refine ⟨⟨?_⟩, ?_⟩
      · rw [hfe.eq_induced, ← hcomp, hι.eq_induced, induced_compose]
      · intro a b hab
        exact hfe.injective (by simpa only [Function.comp_apply, ← hg] using congrArg ι hab)
    exact ⟨⟨g, hgemb⟩⟩
  rcases hsub_or with h0 | h1
  · exact lift e0 he0 h0
  · exact lift e1 he1 h1

/-! ### `ClosedExtension` transfers -/

/-- The closed extension preserves having a countable dispersion set. -/
theorem closedExtension_hasCountableDispersionSet {X : Type u} [TopologicalSpace X]
    (hX : HasCountableDispersionSet X) : HasCountableDispersionSet (ClosedExtension X) := by
  obtain ⟨D, hDc, hDtd⟩ := hX.exists_set
  refine ⟨⟨insert ClosedExtension.point (ClosedExtension.some '' D),
    (hDc.image _).insert _, ?_⟩⟩
  have hcompl : (insert ClosedExtension.point (ClosedExtension.some '' D))ᶜ =
      ClosedExtension.some '' Dᶜ := by
    ext z
    cases z with
    | point => simp
    | coe x => simp [ClosedExtension.some_injective.mem_set_image]
  rw [hcompl]
  intro s hs hpre
  have hsub : ClosedExtension.some ⁻¹' s ⊆ Dᶜ := by
    intro x hx
    have : ClosedExtension.some x ∈ ClosedExtension.some '' Dᶜ := hs hx
    rwa [ClosedExtension.some_injective.mem_set_image] at this
  have hpre' : IsPreconnected (ClosedExtension.some ⁻¹' s) := by
    intro U V hUo hVo hcov hU hV
    let U' : Set (ClosedExtension X) := insert ClosedExtension.point (ClosedExtension.some '' U)
    let V' : Set (ClosedExtension X) := insert ClosedExtension.point (ClosedExtension.some '' V)
    have hU'o : IsOpen U' := ⟨by simpa [U'] using hUo, fun _ ↦ mem_insert _ _⟩
    have hV'o : IsOpen V' := ⟨by simpa [V'] using hVo, fun _ ↦ mem_insert _ _⟩
    have hcov' : s ⊆ U' ∪ V' := by
      intro z hz
      obtain ⟨x, _, rfl⟩ := hs hz
      rcases hcov hz with hxU | hxV
      · exact Or.inl (mem_insert_of_mem _ ⟨x, hxU, rfl⟩)
      · exact Or.inr (mem_insert_of_mem _ ⟨x, hxV, rfl⟩)
    have hU'ne : (s ∩ U').Nonempty := by
      obtain ⟨x, hxs, hxU⟩ := hU
      exact ⟨ClosedExtension.some x, hxs, mem_insert_of_mem _ ⟨x, hxU, rfl⟩⟩
    have hV'ne : (s ∩ V').Nonempty := by
      obtain ⟨x, hxs, hxV⟩ := hV
      exact ⟨ClosedExtension.some x, hxs, mem_insert_of_mem _ ⟨x, hxV, rfl⟩⟩
    obtain ⟨z, hzs, hzU', hzV'⟩ := hpre U' V' hU'o hV'o hcov' hU'ne hV'ne
    obtain ⟨x, _, rfl⟩ := hs hzs
    rcases hzU' with hp | ⟨x1, hx1U, h1⟩
    · exact (ClosedExtension.some_ne_point x hp).elim
    · rcases hzV' with hp | ⟨x2, hx2V, h2⟩
      · exact (ClosedExtension.some_ne_point x hp).elim
      · exact ⟨x, hzs, ClosedExtension.some_injective h1 ▸ hx1U,
          ClosedExtension.some_injective h2 ▸ hx2V⟩
  have hss : (ClosedExtension.some ⁻¹' s).Subsingleton := hDtd _ hsub hpre'
  intro a ha b hb
  obtain ⟨x, _, rfl⟩ := hs ha
  obtain ⟨y, _, rfl⟩ := hs hb
  exact congrArg ClosedExtension.some (hss ha hb)

/-- The closed extension reflects containing a copy of `βℕ`. -/
theorem closedExtension_containsBetaNat_reflects {X : Type u} [TopologicalSpace X]
    (h : ContainsBetaNat (ClosedExtension X)) : ContainsBetaNat X :=
  containsBetaNat_of_embedding_compl_singleton
    ClosedExtension.isClosedEmbedding_some.isEmbedding
    ClosedExtension.point ClosedExtension.range_some h

/-- The closed extension preserves having a nontrivial convergent sequence. -/
theorem closedExtension_hasNontrivialConvergentSequence {X : Type u} [TopologicalSpace X]
    (h : HasNontrivialConvergentSequence X) :
    HasNontrivialConvergentSequence (ClosedExtension X) := by
  obtain ⟨f, x, hfinj, hftend⟩ := h
  exact ⟨⟨ClosedExtension.some ∘ f, ClosedExtension.some x,
    ClosedExtension.some_injective.comp hfinj,
    (ClosedExtension.isClosedEmbedding_some.continuous.tendsto x).comp hftend⟩⟩

private theorem closedExtension_tendsto_point (X : Type u) [TopologicalSpace X]
    (z : ClosedExtension X) :
    Tendsto (fun _ : ℕ ↦ (ClosedExtension.point : ClosedExtension X)) atTop (𝓝 z) := by
  rw [tendsto_nhds]
  intro U hUo hzU
  have hpU : ClosedExtension.point ∈ U := hUo.2 ⟨z, hzU⟩
  exact Filter.Eventually.of_forall fun _ ↦ hpU

/-- The closed extension preserves radiality. -/
theorem closedExtension_radialSpace {X : Type u} [TopologicalSpace X]
    (hX : RadialSpace X) : RadialSpace (ClosedExtension X) := by
  refine ⟨fun A z hz ↦ ?_⟩
  by_cases hpA : ClosedExtension.point ∈ A
  · let lin : LinearOrder ({ClosedExtension.point} : Set (ClosedExtension X)) :=
      LinearOrder.lift' (fun _ ↦ (0 : ℕ))
        (fun a b _ ↦ Subtype.ext (a.property.trans b.property.symm))
    have hwf : WellFoundedLT ({ClosedExtension.point} : Set (ClosedExtension X)) :=
      InvImage.wf (fun _ ↦ (0 : ℕ)) Nat.lt_wfRel.wf
    refine ⟨{ClosedExtension.point}, ⟨⟨ClosedExtension.point, rfl⟩⟩,
      lin, hwf, singleton_subset_iff.2 hpA, ?_⟩
    rw [tendsto_nhds]
    intro U hUo hzU
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [y.property]
      exact hUo.2 ⟨z, hzU⟩
  · cases z with
    | point =>
      rw [mem_closure_iff] at hz
      obtain ⟨y, hyU, hyA⟩ := hz {ClosedExtension.point} ClosedExtension.isOpen_singleton_point rfl
      exact (hpA (hyU ▸ hyA)).elim
    | coe x =>
      have hxcl : x ∈ closure (ClosedExtension.some ⁻¹' A) := by
        have hAeq : A = ClosedExtension.some '' (ClosedExtension.some ⁻¹' A) := by
          ext w
          cases w with
          | point => simp [hpA]
          | coe y => simp
        rw [hAeq, ClosedExtension.isClosedEmbedding_some.closure_image_eq] at hz
        rwa [ClosedExtension.some_injective.mem_set_image] at hz
      obtain ⟨S, hSne, hSlin, hSwf, hSA, hStend⟩ := hX.out _ x hxcl
      let e : S ≃ (ClosedExtension.some '' S : Set (ClosedExtension X)) :=
        Equiv.Set.image ClosedExtension.some S ClosedExtension.some_injective
      let hne' : Nonempty (ClosedExtension.some '' S : Set (ClosedExtension X)) :=
        ⟨e (Classical.arbitrary S)⟩
      let hlin' : LinearOrder (ClosedExtension.some '' S : Set (ClosedExtension X)) :=
        LinearOrder.lift' e.symm e.symm.injective
      have hwf' : WellFoundedLT (ClosedExtension.some '' S : Set (ClosedExtension X)) :=
        InvImage.wf e.symm hSwf
      refine ⟨ClosedExtension.some '' S, hne', hlin', hwf', ?_, ?_⟩
      · rintro _ ⟨y, hyS, rfl⟩
        exact hSA hyS
      · have hmono : Tendsto e.symm atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro a
          refine ⟨e a, fun b hb ↦ ?_⟩
          have : e.symm (e a) ≤ e.symm b := hb
          simpa using this
        have hcomp := (ClosedExtension.isClosedEmbedding_some.continuous.tendsto x).comp
          (hStend.comp hmono)
        convert hcomp using 1
        funext y
        change y.val = ClosedExtension.some (e.symm y).val
        have h1 := congrArg Subtype.val (Equiv.apply_symm_apply e y)
        exact h1.symm

/-- The closed extension preserves sequentiality. -/
theorem closedExtension_sequentialSpace {X : Type u} [TopologicalSpace X]
    (hX : SequentialSpace X) : SequentialSpace (ClosedExtension X) := by
  let _ := hX
  refine ⟨fun s hs ↦ ?_⟩
  by_cases hps : ClosedExtension.point ∈ s
  · have huniv : s = Set.univ := by
      ext z
      simp only [mem_univ, iff_true]
      exact hs (fun _ ↦ hps) (closedExtension_tendsto_point X z)
    rw [huniv]
    exact isClosed_univ
  · have hpre_seq : IsSeqClosed (ClosedExtension.some ⁻¹' s) := by
      intro f x hf hftend
      exact hs (fun n ↦ hf n)
        ((ClosedExtension.isClosedEmbedding_some.continuous.tendsto x).comp hftend)
    have hpre_closed : IsClosed (ClosedExtension.some ⁻¹' s) := hpre_seq.isClosed
    have hseq : s = ClosedExtension.some '' (ClosedExtension.some ⁻¹' s) := by
      ext w
      cases w with
      | point => simp [hps]
      | coe y => simp
    rw [hseq]
    exact ClosedExtension.isClosedEmbedding_some.isClosedMap _ hpre_closed

/-- The closed extension preserves being Fréchet–Urysohn. -/
theorem closedExtension_frechetUrysohnSpace {X : Type u} [TopologicalSpace X]
    (hX : FrechetUrysohnSpace X) : FrechetUrysohnSpace (ClosedExtension X) := by
  let _ := hX
  refine ⟨fun s z hz ↦ ?_⟩
  by_cases hps : ClosedExtension.point ∈ s
  · exact ⟨fun _ ↦ ClosedExtension.point, fun _ ↦ hps, closedExtension_tendsto_point X z⟩
  · cases z with
    | point =>
      rw [mem_closure_iff] at hz
      obtain ⟨y, hyU, hyA⟩ := hz {ClosedExtension.point} ClosedExtension.isOpen_singleton_point rfl
      exact (hps (hyU ▸ hyA)).elim
    | coe x =>
      have hxcl : x ∈ closure (ClosedExtension.some ⁻¹' s) := by
        have hseq : s = ClosedExtension.some '' (ClosedExtension.some ⁻¹' s) := by
          ext w
          cases w with
          | point => simp [hps]
          | coe y => simp
        rw [hseq, ClosedExtension.isClosedEmbedding_some.closure_image_eq] at hz
        rwa [ClosedExtension.some_injective.mem_set_image] at hz
      have hxseq : x ∈ seqClosure (ClosedExtension.some ⁻¹' s) :=
        FrechetUrysohnSpace.closure_subset_seqClosure _ hxcl
      obtain ⟨f, hf, hftend⟩ := hxseq
      exact ⟨ClosedExtension.some ∘ f, fun n ↦ hf n,
        (ClosedExtension.isClosedEmbedding_some.continuous.tendsto x).comp hftend⟩

/-- The closed extension preserves countable tightness. -/
theorem closedExtension_countablyTightSpace {X : Type u} [TopologicalSpace X]
    (hX : CountablyTightSpace X) : CountablyTightSpace (ClosedExtension X) := by
  refine ⟨fun A z hz ↦ ?_⟩
  by_cases hpA : ClosedExtension.point ∈ A
  · refine ⟨{ClosedExtension.point}, singleton_subset_iff.2 hpA, countable_singleton _, ?_⟩
    rw [ClosedExtension.closure_singleton_point]
    exact mem_univ z
  · cases z with
    | point =>
      rw [mem_closure_iff] at hz
      obtain ⟨y, hyU, hyA⟩ := hz {ClosedExtension.point} ClosedExtension.isOpen_singleton_point rfl
      exact (hpA (hyU ▸ hyA)).elim
    | coe x =>
      have hxcl : x ∈ closure (ClosedExtension.some ⁻¹' A) := by
        have hAeq : A = ClosedExtension.some '' (ClosedExtension.some ⁻¹' A) := by
          ext w
          cases w with
          | point => simp [hpA]
          | coe y => simp
        rw [hAeq, ClosedExtension.isClosedEmbedding_some.closure_image_eq] at hz
        rwa [ClosedExtension.some_injective.mem_set_image] at hz
      obtain ⟨C, hCA, hCc, hxC⟩ := hX.out _ x hxcl
      refine ⟨ClosedExtension.some '' C, ?_, hCc.image _, ?_⟩
      · rintro _ ⟨y, hyC, rfl⟩
        exact hCA hyC
      · rw [ClosedExtension.isClosedEmbedding_some.closure_image_eq]
        exact ⟨x, hxC, rfl⟩

/-- The closed extension preserves countable extent. -/
theorem closedExtension_countableExtent {X : Type u} [TopologicalSpace X]
    (hX : ∀ s : Set X, ¬ s.Countable → ∃ x, AccPt x (𝓟 s)) :
    ∀ s : Set (ClosedExtension X), ¬ s.Countable → ∃ x, AccPt x (𝓟 s) := by
  intro s hs
  have hpre_unc : ¬ (ClosedExtension.some ⁻¹' s).Countable := by
    intro hc
    apply hs
    have hsub : s ⊆ insert ClosedExtension.point
        (ClosedExtension.some '' (ClosedExtension.some ⁻¹' s)) := by
      intro z hz
      cases z with
      | point => exact mem_insert _ _
      | coe x => exact mem_insert_of_mem _ ⟨x, hz, rfl⟩
    exact ((hc.image _).insert _).mono hsub
  obtain ⟨x, hx⟩ := hX _ hpre_unc
  refine ⟨ClosedExtension.some x, ?_⟩
  rw [accPt_iff_nhds] at hx ⊢
  intro U hU
  obtain ⟨y, ⟨hyU, hys⟩, hyx⟩ := hx (ClosedExtension.some ⁻¹' U)
    (ClosedExtension.isClosedEmbedding_some.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨ClosedExtension.some y, ⟨hyU, hys⟩, fun h ↦ hyx (ClosedExtension.some_injective h)⟩

/-- The closed extension preserves limit-point compactness. -/
theorem closedExtension_limitPointCompact {X : Type u} [TopologicalSpace X]
    (hX : ∀ s : Set X, s.Infinite → ∃ x, AccPt x (𝓟 s)) :
    ∀ s : Set (ClosedExtension X), s.Infinite → ∃ x, AccPt x (𝓟 s) := by
  intro s hs
  have hpre_inf : (ClosedExtension.some ⁻¹' s).Infinite := by
    intro hfin
    apply hs
    have hsub : s ⊆ insert ClosedExtension.point
        (ClosedExtension.some '' (ClosedExtension.some ⁻¹' s)) := by
      intro z hz
      cases z with
      | point => exact mem_insert _ _
      | coe x => exact mem_insert_of_mem _ ⟨x, hz, rfl⟩
    exact ((hfin.image _).insert _).subset hsub
  obtain ⟨x, hx⟩ := hX _ hpre_inf
  refine ⟨ClosedExtension.some x, ?_⟩
  rw [accPt_iff_nhds] at hx ⊢
  intro U hU
  obtain ⟨y, ⟨hyU, hys⟩, hyx⟩ := hx (ClosedExtension.some ⁻¹' U)
    (ClosedExtension.isClosedEmbedding_some.continuous.continuousAt.preimage_mem_nhds hU)
  exact ⟨ClosedExtension.some y, ⟨hyU, hys⟩, fun h ↦ hyx (ClosedExtension.some_injective h)⟩

/-- The closed extension reflects having a closed discrete subset of cardinality at least `𝔠`. -/
theorem closedExtension_closedDiscreteContinuum_reflects {X : Type u} [TopologicalSpace X]
    (h : ∃ s : Set (ClosedExtension X), IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s) :
    ∃ s : Set X, IsClosed s ∧ IsDiscrete s ∧ 𝔠 ≤ #s := by
  obtain ⟨s, hscl, hsdisc, hscard⟩ := h
  refine ⟨ClosedExtension.some ⁻¹' s,
    hscl.preimage ClosedExtension.isClosedEmbedding_some.continuous, ?_, ?_⟩
  · rw [isDiscrete_iff_discreteTopology] at hsdisc ⊢
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hopen_img : IsOpen ({(⟨ClosedExtension.some x.val, x.property⟩ : s)} : Set s) :=
      isOpen_discrete _
    let f : ↥(ClosedExtension.some ⁻¹' s) → ↥s := fun y ↦ ⟨ClosedExtension.some y.val, y.property⟩
    have hfc : Continuous f :=
      (ClosedExtension.isClosedEmbedding_some.continuous.comp continuous_subtype_val).subtype_mk _
    have hpre : f ⁻¹' {⟨ClosedExtension.some x.val, x.property⟩} = {x} := by
      ext y
      simp [f, Subtype.ext_iff]
    exact hpre ▸ hopen_img.preimage hfc
  · have hsub : s ⊆ insert ClosedExtension.point
        (ClosedExtension.some '' (ClosedExtension.some ⁻¹' s)) := by
      intro z hz
      cases z with
      | point => exact mem_insert _ _
      | coe x => exact mem_insert_of_mem _ ⟨x, hz, rfl⟩
    have hle : #s ≤ #(ClosedExtension.some ⁻¹' s) + 1 := by
      calc #s ≤ #(insert ClosedExtension.point
              (ClosedExtension.some '' (ClosedExtension.some ⁻¹' s)) : Set (ClosedExtension X)) :=
            Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #(ClosedExtension.some '' (ClosedExtension.some ⁻¹' s)) + 1 := Cardinal.mk_insert_le
        _ = #(ClosedExtension.some ⁻¹' s) + 1 := by
            rw [Cardinal.mk_image_eq ClosedExtension.some_injective]
    by_contra hlt
    have hlt' : #(ClosedExtension.some ⁻¹' s) < 𝔠 := not_le.1 hlt
    have h1lt : (1 : Cardinal.{u}) < Cardinal.continuum.{u} :=
      lt_of_lt_of_le (by simp [Cardinal.one_lt_aleph0]) Cardinal.aleph0_le_continuum
    have hsum : #(ClosedExtension.some ⁻¹' s) + 1 < 𝔠 :=
      Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt' h1lt
    exact not_lt_of_ge (hscard.trans hle) hsum

/-! ### `OnePoint` transfers -/

/-- The one-point compactification reflects Noetherianity. -/
theorem onePoint_noetherianSpace_reflects {X : Type u} [TopologicalSpace X]
    (h : NoetherianSpace (OnePoint X)) : NoetherianSpace X := by
  let _ := h
  exact (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding.noetherianSpace

/-- The one-point compactification reflects hereditary Lindelöfness. -/
theorem onePoint_hereditarilyLindelofSpace_reflects {X : Type u} [TopologicalSpace X]
    (h : HereditarilyLindelofSpace (OnePoint X)) : HereditarilyLindelofSpace X := by
  let _ := h
  refine ⟨fun s _ ↦ ?_⟩
  exact (OnePoint.isOpenEmbedding_coe (X := X)).isInducing.isLindelof_iff.2
    (HereditarilyLindelofSpace.isLindelof _)

/-- The one-point compactification preserves having a closed point. -/
theorem onePoint_hasClosedPoint {X : Type u} [TopologicalSpace X]
    (h : HasClosedPoint X) : HasClosedPoint (OnePoint X) := by
  obtain ⟨x, hx⟩ := h.exists_isClosed
  refine ⟨⟨OnePoint.some x, ?_⟩⟩
  rw [← isOpen_compl_iff, OnePoint.isOpen_iff_of_mem (by simp)]
  have hpre : (OnePoint.some : X → OnePoint X) ⁻¹' ({OnePoint.some x}ᶜ) = {x}ᶜ := by
    ext y
    simp
  rw [hpre, compl_compl]
  exact ⟨hx, isCompact_singleton⟩

/-- The one-point compactification reflects containing a copy of `βℕ`. -/
theorem onePoint_containsBetaNat_reflects {X : Type u} [TopologicalSpace X]
    (h : ContainsBetaNat (OnePoint X)) : ContainsBetaNat X := by
  refine containsBetaNat_of_embedding_compl_singleton
    (OnePoint.isOpenEmbedding_coe (X := X)).isEmbedding (OnePoint.infty : OnePoint X) ?_ h
  ext z
  cases z <;> simp

/-- The one-point compactification preserves being a Baire space. -/
theorem onePoint_baireSpace {X : Type u} [TopologicalSpace X]
    (hX : BaireSpace X) : BaireSpace (OnePoint X) := by
  let _ := hX
  refine ⟨fun U hUo hUd ↦ ?_⟩
  rw [dense_iff_inter_open]
  intro V hVo hVne
  by_cases hVinf : (V ∩ range (OnePoint.some : X → OnePoint X)).Nonempty
  · have hpre_open : ∀ n, IsOpen ((OnePoint.some : X → OnePoint X) ⁻¹' U n) := fun n ↦
      (hUo n).preimage OnePoint.continuous_coe
    have hpre_dense : ∀ n, Dense ((OnePoint.some : X → OnePoint X) ⁻¹' U n) := by
      intro n
      rw [dense_iff_inter_open]
      intro W hWo hWne
      have hW' : IsOpen ((OnePoint.some : X → OnePoint X) '' W) :=
        OnePoint.isOpenEmbedding_coe.isOpenMap W hWo
      obtain ⟨z, hzW', hzU⟩ := (dense_iff_inter_open.1 (hUd n)) _ hW' (hWne.image _)
      obtain ⟨x, hxW, rfl⟩ := hzW'
      exact ⟨x, hxW, hzU⟩
    have hd := dense_iInter_of_isOpen hpre_open hpre_dense
    have hVpre_ne : ((OnePoint.some : X → OnePoint X) ⁻¹' V).Nonempty := by
      obtain ⟨_, hv, x, rfl⟩ := hVinf
      exact ⟨x, hv⟩
    obtain ⟨x, hxV, hxU⟩ := (dense_iff_inter_open.1 hd) _
      (hVo.preimage OnePoint.continuous_coe) hVpre_ne
    exact ⟨OnePoint.some x, hxV, by simpa using hxU⟩
  · have hVeq : V = {(OnePoint.infty : OnePoint X)} := by
      ext z
      cases z with
      | infty =>
        simp only [mem_singleton_iff, iff_true]
        obtain ⟨w, hw⟩ := hVne
        cases w with
        | infty => exact hw
        | coe x => exact (hVinf ⟨OnePoint.some x, hw, x, rfl⟩).elim
      | coe x =>
        simp only [mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
        intro hx
        exact hVinf ⟨OnePoint.some x, hx, x, rfl⟩
    have hinf_mem : ∀ n, (OnePoint.infty : OnePoint X) ∈ U n := by
      intro n
      obtain ⟨z, hzV, hzU⟩ := (dense_iff_inter_open.1 (hUd n)) V hVo hVne
      rw [hVeq, mem_singleton_iff] at hzV
      exact hzV ▸ hzU
    exact ⟨OnePoint.infty, hVeq ▸ rfl, mem_iInter.2 hinf_mem⟩

/-! ### `CountablePower` transfers -/

/-- A countable power preserves having a closed point. -/
theorem countablePower_hasClosedPoint {X : Type u} [TopologicalSpace X]
    (h : HasClosedPoint X) : HasClosedPoint (ℕ → X) := by
  obtain ⟨x, hx⟩ := h.exists_isClosed
  refine ⟨⟨fun _ ↦ x, ?_⟩⟩
  have heq : ({fun _ : ℕ ↦ x} : Set (ℕ → X)) = ⋂ n : ℕ, (fun f : ℕ → X ↦ f n) ⁻¹' {x} := by
    ext f
    simp [funext_iff]
  rw [heq]
  exact isClosed_iInter fun n ↦ hx.preimage (continuous_apply n)

/-! ### `UniformCone` transfers -/

/-- The uniform-height cone preserves pseudocompactness. -/
theorem uniformCone_pseudocompactSpace {X : Type u} [TopologicalSpace X]
    (hX : PseudocompactSpace X) : PseudocompactSpace (UniformCone X) := by
  refine ⟨fun f ↦ ?_⟩
  have hcont_at : ContinuousAt f UniformCone.apex := f.continuous.continuousAt
  have hnbhd : f ⁻¹' Metric.ball (f UniformCone.apex) 1 ∈ 𝓝 (UniformCone.apex : UniformCone X) :=
    hcont_at (Metric.ball_mem_nhds _ zero_lt_one)
  rw [mem_nhds_iff] at hnbhd
  obtain ⟨U, hUf, hUo, haU⟩ := hnbhd
  obtain ⟨ε, hε, hstrip⟩ := (UniformCone.isOpen_iff U).1 hUo |>.2 haU
  let δ : ℝ := min (ε / 2) 1
  have hδpos : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδle : δ ≤ 1 := min_le_right _ _
  have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let I : Type := ↥(Icc δ 1)
  have : CompactSpace I := isCompact_iff_compactSpace.1 isCompact_Icc
  have : Nonempty I := ⟨⟨δ, left_mem_Icc.2 hδle⟩⟩
  let embed : X × I → UniformCone X :=
    fun p ↦ UniformCone.of (p.1, ⟨p.2.val, lt_of_lt_of_le hδpos p.2.property.1, p.2.property.2⟩)
  have hembed_cont : Continuous embed :=
    UniformCone.continuous_of.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  let g : C(X × I, ℝ) := f.comp ⟨embed, hembed_cont⟩
  have hbdd_top : ∀ x : X, ∃ t : I, ∀ s : I, g (x, s) ≤ g (x, t) := fun x ↦
    isCompact_univ.exists_isMaxOn univ_nonempty
      (g.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn |>
      fun ⟨t, _, ht⟩ ↦ ⟨t, fun s ↦ ht (mem_univ s)⟩
  have hbdd_bot : ∀ x : X, ∃ t : I, ∀ s : I, g (x, t) ≤ g (x, s) := fun x ↦
    isCompact_univ.exists_isMinOn univ_nonempty
      (g.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn |>
      fun ⟨t, _, ht⟩ ↦ ⟨t, fun s ↦ ht (mem_univ s)⟩
  let supG : X → ℝ := fun x ↦ ⨆ s : I, g (x, s)
  let infG : X → ℝ := fun x ↦ ⨅ s : I, g (x, s)
  have hsup_cont : Continuous supG := by
    rw [continuous_iff_continuousAt]
    intro x
    rw [Metric.continuousAt_iff']
    intro η hη
    have htube : ∀ s : I, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ V : Set I, IsOpen V ∧ s ∈ V ∧ ∀ p ∈ W ×ˢ V, dist (g p) (g (x, s)) < η / 2 := by
      intro s
      have hmem : g ⁻¹' Metric.ball (g (x, s)) (η / 2) ∈ 𝓝 (x, s) :=
        g.continuous.continuousAt (Metric.ball_mem_nhds _ (half_pos hη))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨W₀, hW₀, V₀, hV₀, hsub⟩ := hmem
      obtain ⟨W, hWW₀, hWo, hxW⟩ := mem_nhds_iff.1 hW₀
      obtain ⟨V, hVV₀, hVo, hsV⟩ := mem_nhds_iff.1 hV₀
      exact ⟨W, hWo, hxW, V, hVo, hsV, fun p hp ↦ hsub ⟨hWW₀ hp.1, hVV₀ hp.2⟩⟩
    choose W hWo hxW V hVo hsV hdist using htube
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hVo (fun s _ ↦ mem_iUnion.2 ⟨s, hsV s⟩)
    refine Filter.mem_of_superset
      ((isOpen_biInter_finset (s := F) fun s _ ↦ hWo s).mem_nhds
        (mem_iInter₂.2 fun s _ ↦ hxW s))
      fun y hy ↦ ?_
    have hpt : ∀ s : I, |g (y, s) - g (x, s)| < η := by
      intro s
      have hsF : s ∈ ⋃ t ∈ F, V t := hF (mem_univ s)
      simp only [mem_iUnion] at hsF
      obtain ⟨t, htF, hst⟩ := hsF
      have hyW : y ∈ W t := mem_iInter₂.1 hy t htF
      have d1 : dist (g (y, s)) (g (x, t)) < η / 2 := hdist t (y, s) ⟨hyW, hst⟩
      have d2 : dist (g (x, s)) (g (x, t)) < η / 2 := hdist t (x, s) ⟨hxW t, hst⟩
      have d3 : dist (g (y, s)) (g (x, s)) < η :=
        lt_of_le_of_lt (dist_triangle_right _ _ _) (by linarith)
      simpa [Real.dist_eq] using d3
    obtain ⟨ty, hty⟩ := hbdd_top y
    obtain ⟨tx, htx⟩ := hbdd_top x
    have hsy : supG y = g (y, ty) := le_antisymm (ciSup_le hty)
      (le_ciSup ⟨g (y, ty), by rintro _ ⟨s, rfl⟩; exact hty s⟩ ty)
    have hsx : supG x = g (x, tx) := le_antisymm (ciSup_le htx)
      (le_ciSup ⟨g (x, tx), by rintro _ ⟨s, rfl⟩; exact htx s⟩ tx)
    change dist (supG y) (supG x) < η
    rw [Real.dist_eq, abs_lt, hsy, hsx]
    have h1 := (abs_lt.1 (hpt ty)).2
    have h2 := (abs_lt.1 (hpt tx)).1
    constructor <;> linarith [hty tx, htx ty]
  have hinf_cont : Continuous infG := by
    have heq : infG = fun x ↦ -(⨆ s : I, (-g) (x, s)) := by
      funext x
      obtain ⟨tx, htx⟩ := hbdd_bot x
      have h1 : infG x = g (x, tx) :=
        le_antisymm (ciInf_le ⟨g (x, tx), by rintro _ ⟨s, rfl⟩; exact htx s⟩ tx) (le_ciInf htx)
      have h2 : (⨆ s : I, -g (x, s)) = -g (x, tx) :=
        le_antisymm (ciSup_le fun s ↦ neg_le_neg (htx s))
          (le_ciSup ⟨-g (x, tx), by rintro _ ⟨s, rfl⟩; exact neg_le_neg (htx s)⟩ tx)
      simp [h1, h2]
    rw [heq]
    have hneg_cont : Continuous (fun x ↦ ⨆ s : I, (-g) (x, s)) := by
      rw [continuous_iff_continuousAt]
      intro x
      rw [Metric.continuousAt_iff']
      intro η hη
      have htube : ∀ s : I, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
          ∃ V : Set I, IsOpen V ∧ s ∈ V ∧
            ∀ p ∈ W ×ˢ V, dist ((-g) p) ((-g) (x, s)) < η / 2 := by
        intro s
        have hmem : (-g) ⁻¹' Metric.ball ((-g) (x, s)) (η / 2) ∈ 𝓝 (x, s) :=
          (-g).continuous.continuousAt (Metric.ball_mem_nhds _ (half_pos hη))
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
        obtain ⟨W₀, hW₀, V₀, hV₀, hsub⟩ := hmem
        obtain ⟨W, hWW₀, hWo, hxW⟩ := mem_nhds_iff.1 hW₀
        obtain ⟨V, hVV₀, hVo, hsV⟩ := mem_nhds_iff.1 hV₀
        exact ⟨W, hWo, hxW, V, hVo, hsV, fun p hp ↦ hsub ⟨hWW₀ hp.1, hVV₀ hp.2⟩⟩
      choose W hWo hxW V hVo hsV hdist using htube
      obtain ⟨F, hF⟩ :=
        isCompact_univ.elim_finite_subcover V hVo (fun s _ ↦ mem_iUnion.2 ⟨s, hsV s⟩)
      refine Filter.mem_of_superset
        ((isOpen_biInter_finset (s := F) fun s _ ↦ hWo s).mem_nhds
          (mem_iInter₂.2 fun s _ ↦ hxW s))
        fun y hy ↦ ?_
      have hpt : ∀ s : I, |(-g) (y, s) - (-g) (x, s)| < η := by
        intro s
        have hsF : s ∈ ⋃ t ∈ F, V t := hF (mem_univ s)
        simp only [mem_iUnion] at hsF
        obtain ⟨t, htF, hst⟩ := hsF
        have hyW : y ∈ W t := mem_iInter₂.1 hy t htF
        have d1 : dist ((-g) (y, s)) ((-g) (x, t)) < η / 2 := hdist t (y, s) ⟨hyW, hst⟩
        have d2 : dist ((-g) (x, s)) ((-g) (x, t)) < η / 2 := hdist t (x, s) ⟨hxW t, hst⟩
        have d3 : dist ((-g) (y, s)) ((-g) (x, s)) < η :=
          lt_of_le_of_lt (dist_triangle_right _ _ _) (by linarith)
        rw [Real.dist_eq] at d3
        exact d3
      obtain ⟨ty, hty⟩ := hbdd_bot y
      obtain ⟨tx, htx⟩ := hbdd_bot x
      have hsy : (⨆ s : I, (-g) (y, s)) = (-g) (y, ty) :=
        le_antisymm (ciSup_le fun s ↦ neg_le_neg (hty s))
          (le_ciSup ⟨(-g) (y, ty), by rintro _ ⟨s, rfl⟩; exact neg_le_neg (hty s)⟩ ty)
      have hsx : (⨆ s : I, (-g) (x, s)) = (-g) (x, tx) :=
        le_antisymm (ciSup_le fun s ↦ neg_le_neg (htx s))
          (le_ciSup ⟨(-g) (x, tx), by rintro _ ⟨s, rfl⟩; exact neg_le_neg (htx s)⟩ tx)
      change dist (⨆ s : I, (-g) (y, s)) (⨆ s : I, (-g) (x, s)) < η
      rw [Real.dist_eq, abs_lt, hsy, hsx]
      have h1 := (abs_lt.1 (hpt ty)).2
      have h2 := (abs_lt.1 (hpt tx)).1
      have hty' : (-g) (y, tx) ≤ (-g) (y, ty) := neg_le_neg (hty tx)
      have htx' : (-g) (x, ty) ≤ (-g) (x, tx) := neg_le_neg (htx ty)
      constructor <;> linarith
    exact hneg_cont.neg
  obtain ⟨M, hM⟩ := (hX.bddAbove_and_bddBelow_range ⟨supG, hsup_cont⟩).1
  obtain ⟨m, hm⟩ := (hX.bddAbove_and_bddBelow_range ⟨infG, hinf_cont⟩).2
  refine ⟨⟨max M (f UniformCone.apex + 1), ?_⟩, ⟨min m (f UniformCone.apex - 1), ?_⟩⟩
  · rintro _ ⟨z, rfl⟩
    cases z with
    | none =>
      change f UniformCone.apex ≤ max M (f UniformCone.apex + 1)
      exact le_trans (by linarith) (le_max_right _ _)
    | some p =>
      change f (UniformCone.of p) ≤ max M (f UniformCone.apex + 1)
      by_cases hp : p.2.val < ε
      · have hdist : dist (f (UniformCone.of p)) (f UniformCone.apex) < 1 := hUf (hstrip p hp)
        rw [Real.dist_eq, abs_lt] at hdist
        exact le_trans (by linarith) (le_max_right _ _)
      · have hge : δ ≤ p.2.val := le_trans hδlt.le (not_lt.1 hp)
        let s : I := ⟨p.2.val, hge, p.2.property.2⟩
        have hle1 : f (UniformCone.of p) ≤ supG p.1 := by
          obtain ⟨t, ht⟩ := hbdd_top p.1
          exact le_ciSup ⟨g (p.1, t), by rintro _ ⟨u, rfl⟩; exact ht u⟩ s
        exact le_trans (hle1.trans (hM ⟨p.1, rfl⟩)) (le_max_left _ _)
  · rintro _ ⟨z, rfl⟩
    cases z with
    | none =>
      change min m (f UniformCone.apex - 1) ≤ f UniformCone.apex
      exact le_trans (min_le_right _ _) (by linarith)
    | some p =>
      change min m (f UniformCone.apex - 1) ≤ f (UniformCone.of p)
      by_cases hp : p.2.val < ε
      · have hdist : dist (f (UniformCone.of p)) (f UniformCone.apex) < 1 := hUf (hstrip p hp)
        rw [Real.dist_eq, abs_lt] at hdist
        exact le_trans (min_le_right _ _) (by linarith)
      · have hge : δ ≤ p.2.val := le_trans hδlt.le (not_lt.1 hp)
        let s : I := ⟨p.2.val, hge, p.2.property.2⟩
        have hle1 : infG p.1 ≤ f (UniformCone.of p) := by
          obtain ⟨t, ht⟩ := hbdd_bot p.1
          exact ciInf_le ⟨g (p.1, t), by rintro _ ⟨u, rfl⟩; exact ht u⟩ s
        exact le_trans (min_le_left _ _) ((hm ⟨p.1, rfl⟩).trans hle1)

end TopologyByExample
