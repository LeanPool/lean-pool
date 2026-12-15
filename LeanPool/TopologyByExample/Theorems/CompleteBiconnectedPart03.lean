/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sequences
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart02
public import LeanPool.TopologyByExample.Theorems.MillerCHRecursion
public import LeanPool.TopologyByExample.Theorems.MillerGlobalSeparator
public import LeanPool.TopologyByExample.Theorems.MillerStageCurves

/-!
# Complete metric biconnected space theorems (part 3)

Consolidated module combining the following components:
- `CompleteBiconnectedFreshResidual`: Fresh separator points outside meager saturated sets
- `CompleteBiconnectedCHCarrierTools`: Dense independent seeds and compact coloring witnesses
- `CompleteBiconnectedCHCarrierGeometry`: Closed obstacles in the carrier recursion
- `CompleteBiconnectedCHCarrierStep`: Cantor witnesses at a carrier construction stage
- `CompleteBiconnectedCHCarrierStage`: The simultaneous Cantor and graph stage
- `CompleteBiconnectedCHCarrierEnumeration`: Enumerating the carrier requirements under CH
- `CompleteBiconnectedCHCarrierRecursion`: The transfinite carrier construction
- `CompleteBiconnectedCHCarrierConnected`: Connectedness and core intersection of the
  constructed carrier
- `CompleteBiconnectedCHCarrier`: The constructed CH carrier with compact coloring witnesses

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Fresh separator points outside meager saturated sets -/

noncomputable section
open Set Topology Filter

namespace TopologyByExample.MillerPlane

/-- A carrier subset contains the entire composant of each of its points. -/
def ComposantSaturated (A : Set carrier) : Prop :=
  ∀ ⦃p q : carrier⦄, p ∈ A → q ∈ composant p → q ∈ A

/-- A saturated set contains a whole vertical fiber whenever it contains one point. -/
theorem ComposantSaturated.vertical {A : Set carrier} (hA : ComposantSaturated A)
    {x : cantorSet} {y : VerticalHeight} (hy : verticalPoint x y ∈ A)
    (z : VerticalHeight) : verticalPoint x z ∈ A :=
  hA hy (verticalPoint_mem_composant x y z)

/-- Compact subsets of a meager saturated set have nowhere-dense strip projections. -/
theorem isNowhereDense_stripProjection_of_subset_saturated {A C : Set carrier}
    (hA : ComposantSaturated A) (hAm : IsMeagre A) (hC : IsCompact C) (hCA : C ⊆ A) :
    IsNowhereDense (stripProjection C) := by
  rw [IsNowhereDense, (isCompact_stripProjection hC).isClosed.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let O : Set carrier := (fun q : cantorSet × VerticalHeight ↦ verticalPoint q.1 q.2) ''
    (interior (stripProjection C) ×ˢ {y : VerticalHeight | (y : ℝ) ∈ Ioo (-1 : ℝ) 1})
  have hOo : IsOpen O := isOpen_verticalStrip isOpen_interior
  have hOne : O.Nonempty := by
    refine ⟨verticalPoint x ⟨0, by norm_num⟩, ?_⟩
    exact ⟨(x, ⟨0, by norm_num⟩), ⟨hx, by norm_num⟩, rfl⟩
  have hOA : O ⊆ A := by
    rintro z ⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩
    obtain ⟨⟨s, t⟩, hst, hsu⟩ := interior_subset hu
    change s = u at hsu
    subst s
    exact hA.vertical (hCA hst) v
  exact not_isMeagre_of_isOpen hOo hOne (hAm.mono hOA)

/-- A meager sigma-compact saturated set has meager horizontal projection. -/
theorem isMeagre_stripProjection_of_saturated {A : Set carrier}
    (hA : ComposantSaturated A) (hAm : IsMeagre A) (hAc : IsSigmaCompact A) :
    IsMeagre (stripProjection A) := by
  obtain ⟨C, hC, hCA⟩ := hAc
  rw [← hCA, stripProjection_iUnion]
  apply isMeagre_iUnion
  intro n
  exact (isNowhereDense_stripProjection_of_subset_saturated hA hAm (hC n)
    (hCA ▸ subset_iUnion C n)).isMeagre

/-- A separator meets a composant outside any meager saturated set. -/
theorem exists_separator_point_avoiding_saturated {A : Set carrier}
    (hA : ComposantSaturated A) (hAm : IsMeagre A) {B : Set (ℝ × ℝ)}
    (hB : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B)) :
    ∃ p : carrier, p.val ∈ B ∧ p ∉ A := by
  obtain ⟨q, hq⟩ := (dense_of_mem_residual hAm).nonempty
  obtain ⟨p, hpB, hpq⟩ := hB.inter_nonempty (MillerTheory.isPreconnected_composant q)
    (dense_composant q)
  exact ⟨p, hpB, fun hp ↦ hq (hA hp (mem_composant_symm hpq))⟩

/-- A horizontal window supplies a fresh point outside a meager projected set. -/
theorem exists_fresh_point_over_window_saturated {ι : Type*} [Countable ι]
    {B : Set (ℝ × ℝ)} {J : ι → Set (ℝ × ℝ)}
    (hJ : ∀ n, IsMeagre {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ J n ∩ B})
    {A : Set carrier} (hA : IsMeagre (stripProjection A))
    {R : Set (ℝ × ℝ)} (hRB : R ⊆ B)
    (hRy : ∀ p ∈ R, p.2 ∈ Icc (-1 : ℝ) 1)
    {U : Set cantorSet} (hU : IsOpen U) (hUne : U.Nonempty)
    (hUR : ∀ x ∈ U, (x : ℝ) ∈ Prod.fst '' R) :
    ∃ p : carrier, p.val ∈ B ∧ (∀ n, p.val ∉ J n) ∧ p ∉ A := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hm := (isMeagre_iUnion hJ).union hA
  obtain ⟨x, hx, hxU⟩ := (dense_of_mem_residual hm).exists_mem_open hU hUne
  obtain ⟨p, hpR, hpx⟩ := hUR x hxU
  have hpK : p ∈ carrier := by
    have h := mem_carrier_vertical x ⟨p.2, hRy p hpR⟩
    simpa [← hpx] using h
  refine ⟨⟨p, hpK⟩, hRB hpR, ?_, ?_⟩
  · intro n hpn
    exact hx (Or.inl (mem_iUnion.mpr ⟨n, p.2, by simpa [← hpx] using hpn, by
      simpa [← hpx] using hRB hpR⟩))
  · intro hpA
    apply hx
    right
    refine ⟨(x, ⟨p.2, hRy p hpR⟩), ?_, rfl⟩
    have he : verticalPoint x ⟨p.2, hRy p hpR⟩ = ⟨p, hpK⟩ := by
      apply Subtype.ext
      simp [verticalPoint, ← hpx]
    change verticalPoint x ⟨p.2, hRy p hpR⟩ ∈ A
    exact he.symm ▸ hpA

/-- A nontrivial vertical piece in a fresh composant avoids countably many thin curves. -/
theorem exists_fresh_point_vertical_saturated {ι : Type*} [Countable ι]
    {A : Set carrier} (hA : ComposantSaturated A)
    {x : cantorSet} {y : VerticalHeight} (hyA : verticalPoint x y ∉ A)
    {R : Set (ℝ × ℝ)} (hRc : IsPreconnected R) (hRn : ¬R.Subsingleton)
    (hRx : ∀ p ∈ R, p.1 = (x : ℝ)) (hRy : ∀ p ∈ R, p.2 ∈ Icc (-1 : ℝ) 1)
    {J : ι → Set (ℝ × ℝ)} (hJ : ∀ n, {t : ℝ | ((x : ℝ), t) ∈ J n}.Countable) :
    ∃ p : carrier, p.val ∈ R ∧ (∀ n, p.val ∉ J n) ∧ p ∉ A := by
  obtain ⟨p, hpR, hpJ, _⟩ := exists_fresh_point_vertical (D := ∅)
    (x := x) (y := y) (by simp) hRc hRn hRx hRy hJ
  refine ⟨p, hpR, hpJ, ?_⟩
  intro hpA
  have he : p = verticalPoint x ⟨p.val.2, hRy p.val hpR⟩ := by
    apply Subtype.ext
    exact Prod.ext (hRx p.val hpR) rfl
  exact hyA (hA.vertical (he ▸ hpA) y)

/-- The Miller fresh-point argument with a meager sigma-compact saturated occupied set. -/
theorem exists_fresh_point_avoiding_saturated {ι : Type*} [Countable ι]
    {A : Set carrier} (hA : ComposantSaturated A) (hAm : IsMeagre A)
    (hAc : IsSigmaCompact A)
    (hAE : ∀ x ∈ exceptionalCoordinates, verticalPoint x ⟨0, by norm_num⟩ ∈ A)
    {B : Set (ℝ × ℝ)} (hBc : IsClosed B) (hBp : IsPreconnected B)
    (hBs : MillerTheory.SeparatingSet ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' B))
    {J : ι → Set (ℝ × ℝ)}
    (hJy : ∀ n p, p ∈ J n → p.2 ∈ Ioo (-1 : ℝ) 1)
    (hJf : ∀ n (x : cantorSet), {y : ℝ | ((x : ℝ), y) ∈ J n}.Countable)
    (hJb : ∀ n, IsMeagre {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ J n ∩ B}) :
    ∃ p : carrier, p.val ∈ B ∧ (∀ n, p.val ∉ J n) ∧ p ∉ A := by
  obtain ⟨p, hpB, hpA⟩ := exists_separator_point_avoiding_saturated hA hAm hBs
  by_cases hpy : p.val.2 ∈ Ioo (-1 : ℝ) 1
  swap
  · exact ⟨p, hpB, fun n hn ↦ hpy (hJy n p.val hn), hpA⟩
  let x : cantorSet := ⟨p.val.1, fst_mem_cantorSet p.property ⟨hpy.1.le, hpy.2.le⟩⟩
  let y : VerticalHeight := ⟨p.val.2, hpy.1.le, hpy.2.le⟩
  have hpxy : p = verticalPoint x y := Subtype.ext (Prod.eta p.val).symm
  have hx : x ∉ exceptionalCoordinates := by
    intro hxE
    exact hpA (hpxy.symm ▸ hA.vertical (hAE x hxE) y)
  obtain ⟨R, hpR, hRB, _, hRc, hRn⟩ := MillerTheory.exists_local_subcontinuum hBc hBp
    (not_subsingleton_of_separating_carrier hBs) hpB
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hpy)
  have hRy : ∀ z ∈ R, z.2 ∈ Icc (-1 : ℝ) 1 :=
    fun z hz ↦ ⟨(hRB hz).2.1.le, (hRB hz).2.2.le⟩
  by_cases hRx : ∀ z ∈ R, z.1 = (x : ℝ)
  · obtain ⟨q, hqR, hqJ, hqA⟩ := exists_fresh_point_vertical_saturated hA
      (x := x) (y := y) (hpxy ▸ hpA) hRc hRn hRx hRy (fun n ↦ hJf n x)
    exact ⟨q, (hRB hqR).1, hqJ, hqA⟩
  push Not at hRx
  obtain ⟨q, hqR, hqx⟩ := hRx
  have hi := (hRc.image Prod.fst continuous_fst.continuousOn).ordConnected
  have hxR : (x : ℝ) ∈ Prod.fst '' R := mem_image_of_mem _ hpR
  have hAp := isMeagre_stripProjection_of_saturated hA hAm hAc
  rcases lt_or_gt_of_ne hqx with hqx | hxq
  · obtain ⟨z, hz⟩ := exists_cantor_between_left hx hqx
    apply exists_fresh_point_over_window_saturated hJb hAp
      (fun z hz ↦ (hRB hz).1) hRy
      (isOpen_Ioo.preimage continuous_subtype_val) ⟨z, hz⟩
    intro z hz
    exact hi.out (mem_image_of_mem _ hqR) hxR ⟨hz.1.le, hz.2.le⟩
  · obtain ⟨z, hz⟩ := exists_cantor_between_right hx hxq
    apply exists_fresh_point_over_window_saturated hJb hAp
      (fun z hz ↦ (hRB hz).1) hRy
      (isOpen_Ioo.preimage continuous_subtype_val) ⟨z, hz⟩
    intro z hz
    exact hi.out hxR (mem_image_of_mem _ hqR) ⟨hz.1.le, hz.2.le⟩

/-- Exterior-endpoint Cantor windows have no isolated points. -/
theorem perfectSpace_cantorWindow {a b : ℝ} (ha : a ∉ cantorSet) (hb : b ∉ cantorSet) :
    PerfectSpace (cantorWindow a b) := by
  rw [perfectSpace_iff_forall_not_isolated]
  intro x
  refine ⟨fun hx ↦ ?_⟩
  have ho := (isOpen_singleton_iff_punctured_nhds x).mpr hx
  let j : cantorWindow a b → cantorSet := fun y ↦ ⟨y, y.property.1⟩
  have hjo : IsOpen (j '' {x}) := (isOpenEmbedding_cantorWindow ha hb).isOpenMap _ ho
  have hc := cardinal_open_cantor hjo (singleton_nonempty x |>.image j)
  simp only [image_singleton, Cardinal.mk_singleton] at hc
  exact (ne_of_lt (lt_of_lt_of_le Cardinal.one_lt_aleph0 Cardinal.aleph0_le_continuum)) hc

/-- Dense trace on a local graph survives removal of finitely many plane points. -/
theorem LocalCurve.dense_trace_sdiff_finite {Δ : Set (ℝ × ℝ)} (J : LocalCurve Δ)
    (g : C(ℝ, ℝ)) (hg : Dense {x : cantorWindow J.left J.right | ((x : ℝ), g x) ∈ Δ})
    {P : Set (ℝ × ℝ)} (hP : P.Finite) :
    Dense {x : cantorWindow J.left J.right | ((x : ℝ), g x) ∈ Δ \ P} := by
  let : PerfectSpace (cantorWindow J.left J.right) :=
    perfectSpace_cantorWindow J.leftOutside J.rightOutside
  have hi : Function.Injective
      (fun x : cantorWindow J.left J.right ↦ ((x : ℝ), g x)) := by
    intro x y h
    exact Subtype.ext (congrArg Prod.fst h)
  exact hg.sdiff_finite (hP.preimage hi.injOn)

/-- Reinterpret the same local curve using the trace left after finitely many deletions. -/
def LocalCurve.sdiffFinite {Δ : Set (ℝ × ℝ)} (J : LocalCurve Δ)
    {P : Set (ℝ × ℝ)} (hP : P.Finite) : LocalCurve (Δ \ P) where
  left := J.left
  right := J.right
  lower := J.lower
  upper := J.upper
  separated := J.separated
  leftOutside := J.leftOutside
  rightOutside := J.rightOutside
  windowNonempty := J.windowNonempty
  height := J.height
  lowerTrace := J.dense_trace_sdiff_finite J.lower J.lowerTrace hP
  upperTrace := J.dense_trace_sdiff_finite J.upper J.upperTrace hP

/-- Removing finitely many trace points does not change the curve itself. -/
@[simp] theorem LocalCurve.curve_sdiffFinite {Δ : Set (ℝ × ℝ)} (J : LocalCurve Δ)
    {P : Set (ℝ × ℝ)} (hP : P.Finite) : (J.sdiffFinite hP).curve = J.curve := rfl

/-- Connected residual carrier after deleting finitely many points of its dense core. -/
theorem isPreconnected_residual_of_saturated {ι : Type*} [Countable ι]
    {D A : Set carrier} (hA : ComposantSaturated A) (hAm : IsMeagre A)
    (hAc : IsSigmaCompact A)
    (hAE : ∀ x ∈ exceptionalCoordinates, verticalPoint x ⟨0, by norm_num⟩ ∈ A)
    (J : ι → LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' D))
    {P : Set carrier} (hP : P.Finite) :
    IsPreconnected ((D \ P) ∪
      {p : carrier | p ∉ A ∧ ∀ n, p.val ∉ (J n).curve}) := by
  apply isPreconnected_of_inter_closed_connected_separators isCompact_carrier
  intro B hBc hBp hBs
  by_cases hdis : Disjoint B ((Subtype.val : carrier → ℝ × ℝ) '' (D \ P))
  · have hfin : ((Subtype.val : carrier → ℝ × ℝ) '' P).Finite := hP.image _
    have he : ((Subtype.val : carrier → ℝ × ℝ) '' D) \
        ((Subtype.val : carrier → ℝ × ℝ) '' P) =
        (Subtype.val : carrier → ℝ × ℝ) '' (D \ P) :=
      (image_sdiff Subtype.val_injective D P).symm
    have hproj (n : ι) :
        IsMeagre {x : cantorSet | ∃ y : ℝ, ((x : ℝ), y) ∈ (J n).curve ∩ B} := by
      have h := ((J n).sdiffFinite hfin).nowhereDense_projection hBc
        (by simpa only [he] using hdis)
      exact h.isMeagre
    obtain ⟨p, hpB, hpJ, hpA⟩ := exists_fresh_point_avoiding_saturated hA hAm hAc hAE
      hBc hBp hBs (fun n ↦ (J n).height) (fun n ↦ (J n).countable_fibre) hproj
    exact ⟨p, Or.inr ⟨hpA, hpJ⟩, hpB⟩
  · obtain ⟨p, hpB, q, hq, rfl⟩ := Set.not_disjoint_iff.mp hdis
    exact ⟨q, Or.inl hq, hpB⟩

end TopologyByExample.MillerPlane
end

/-! ## Dense independent seeds and compact coloring witnesses -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5Carrier

variable {X : Type*} [TopologicalSpace X]

/-- A set meets each composant in at most one point. -/
def ComposantIndependent (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, y ∈ composant x → x = y

/-- Independence is inherited by subsets. -/
theorem ComposantIndependent.mono {D E : Set X} (hD : ComposantIndependent D)
    (hED : E ⊆ D) : ComposantIndependent E :=
  fun x hx y hy ↦ hD x (hED hx) y (hED hy)

variable [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [PreconnectedSpace X] [Nonempty X]

/-- There is a countable dense transversal avoiding any countable set of composants. -/
theorem exists_countable_dense_independent (hX : IndecomposableSpace X)
    {E : Set X} (hE : E.Countable) :
    ∃ D : Set X, D.Countable ∧ Dense D ∧ ComposantIndependent D ∧
      ∀ x ∈ D, ∀ y ∈ E, x ∉ composant y := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨U, hU, _, _⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    (mem_univ x) isOpen_univ
  have : Nonempty (countableBasis X) := ⟨⟨U, hU⟩⟩
  obtain ⟨b, hb⟩ := exists_surjective_nat (countableBasis X)
  have step (n : ℕ) (old : ∀ m, m < n → X) :
      ∃ p ∈ (b n).val, (∀ y ∈ E, p ∉ composant y) ∧
        ∀ m (hm : m < n), p ∉ composant (old m hm) := by
    obtain ⟨p, hp, hf⟩ := hX.exists_new_composant
      (hE.union (countable_range (fun m : Iio n ↦ old m.val m.property)))
      (isOpen_of_mem_countableBasis (b n).property)
      (nonempty_of_mem_countableBasis (b n).property)
    exact ⟨p, hp, fun y hy ↦ hf y (Or.inl hy),
      fun m hm ↦ hf _ (Or.inr ⟨⟨m, hm⟩, rfl⟩)⟩
  let f : ℕ → X := Nat.lt_wfRel.wf.fix fun n old ↦ (step n old).choose
  have hf (n : ℕ) : f n ∈ (b n).val ∧ (∀ y ∈ E, f n ∉ composant y) ∧
      ∀ m < n, f n ∉ composant (f m) := by
    have he : f n = (step n (fun m _ ↦ f m)).choose := WellFounded.fix_eq _ _ n
    rw [he]
    exact (step n (fun m _ ↦ f m)).choose_spec
  refine ⟨range f, countable_range f, ?_, ?_, ?_⟩
  · apply (isBasis_countableBasis X).dense_iff.mpr
    intro V hV _
    obtain ⟨n, hn⟩ := hb ⟨V, hV⟩
    exact ⟨f n, by simpa only [hn] using (hf n).1, mem_range_self n⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hmn
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact False.elim ((hf n).2.2 m hlt hmn)
    · rfl
    · exact False.elim ((hf m).2.2 n hlt (mem_composant_symm hmn))
  · rintro _ ⟨n, rfl⟩
    exact (hf n).2.1

end Conj5Carrier

namespace Conj5Carrier

variable {X : Type*} [TopologicalSpace X] [FrechetUrysohnSpace X]

/-- Two nonempty colors dense together in a connected subspace have a compact countable witness. -/
theorem exists_compact_color_witness {H D₀ D₁ : Set X} (hH : IsPreconnected H)
    (h₀ : D₀ ⊆ H) (h₁ : D₁ ⊆ H) (h₀n : D₀.Nonempty) (h₁n : D₁.Nonempty)
    (hd : H ⊆ closure (D₀ ∪ D₁)) :
    ∃ (r : X) (a b : ℕ → X), r ∈ H ∧ (∀ n, a n ∈ D₀) ∧
      (∀ n, b n ∈ D₁) ∧ Tendsto a atTop (𝓝 r) ∧ Tendsto b atTop (𝓝 r) ∧
      IsCompact (insert r (range a ∪ range b)) ∧
      (insert r (range a ∪ range b)).Countable ∧
      insert r (range a ∪ range b) ⊆ H := by
  obtain ⟨x, hx⟩ := h₀n
  obtain ⟨y, hy⟩ := h₁n
  rw [closure_union] at hd
  obtain ⟨r, hrH, hr₀, hr₁⟩ := isPreconnected_closed_iff.mp hH
    (closure D₀) (closure D₁) isClosed_closure isClosed_closure hd
    ⟨x, h₀ hx, subset_closure hx⟩ ⟨y, h₁ hy, subset_closure hy⟩
  obtain ⟨a, ha, har⟩ := mem_closure_iff_seq_limit.mp hr₀
  obtain ⟨b, hb, hbr⟩ := mem_closure_iff_seq_limit.mp hr₁
  refine ⟨r, a, b, hrH, ha, hb, har, hbr, ?_,
    ((countable_range a).union (countable_range b)).insert r, ?_⟩
  · simpa only [insert_union, union_insert, insert_idem] using
      har.isCompact_insert_range.union hbr.isCompact_insert_range
  · rintro z (rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact hrH
    · exact h₀ (ha n)
    · exact h₁ (hb n)

end Conj5Carrier

namespace Conj5Carrier

open MillerPlane MillerCH

/-- Any two-colouring of a dense set has at least one colour locally dense in a strip rectangle. -/
theorem exists_locallyDense_of_dense_partition {D : Set carrier} (hD : Dense D)
    (D₁ : Set carrier) (hD₁ : D₁ ⊆ D) :
    IsLocallyDenseInStrip D₁ ∨ IsLocallyDenseInStrip (D \ D₁) := by
  have hunion : closure D₁ ∪ closure (D \ D₁) = Set.univ := by
    rw [← closure_union, union_sdiff_cancel hD₁, hD.closure_eq]
  let W : Set carrier := {p : carrier | p.val.2 ∈ Ioo (-1 : ℝ) 1}
  have hWopen : IsOpen W :=
    isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  by_cases hW : W ⊆ closure D₁
  · left
    refine ⟨⟨0, zero_mem_cantorSet⟩, -1, 1, -1, 1, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, fun p hp ↦ hW hp.2⟩
  · right
    obtain ⟨q, hqW, hqnot⟩ := not_subset.mp hW
    have hVopen : IsOpen (W \ closure D₁) := hWopen.sdiff isClosed_closure
    obtain ⟨O, hOopen, hOeq⟩ := isOpen_induced_iff.mp hVopen
    have hqO : q.val ∈ O := by
      have : q ∈ Subtype.val ⁻¹' O := hOeq.symm ▸ ⟨hqW, hqnot⟩
      exact this
    obtain ⟨ε₀, hε₀, hε₀O⟩ := Metric.isOpen_iff.mp hOopen q.val hqO
    set ε : ℝ := min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) / 2
    have hq1 : -1 < q.val.2 := hqW.1
    have hq2 : q.val.2 < 1 := hqW.2
    have hε_pos : 0 < ε := by
      have : 0 < min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) :=
        lt_min hε₀ (lt_min (by linarith) (by linarith))
      dsimp [ε]
      linarith
    have hε_lt : ε < ε₀ := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ ε₀ := min_le_left _ _
      dsimp [ε]
      linarith
    have hε_lo : -1 ≤ q.val.2 - ε := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ q.val.2 - (-1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      dsimp [ε]
      linarith
    have hε_hi : q.val.2 + ε ≤ 1 := by
      have h1 : min ε₀ (min (q.val.2 - (-1)) (1 - q.val.2)) ≤ 1 - q.val.2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      dsimp [ε]
      linarith
    let x : cantorSet := ⟨q.val.1, fst_mem_cantorSet q.property ⟨hq1.le, hq2.le⟩⟩
    refine ⟨x, q.val.1 - ε, q.val.1 + ε, q.val.2 - ε, q.val.2 + ε,
      by dsimp [x]; linarith, by dsimp [x]; linarith, hε_lo, by linarith, hε_hi, ?_⟩
    intro p hp
    have hpball : p.val ∈ Metric.ball q.val ε₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.1.1, hp.1.2]
      · rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hp.2.1, hp.2.2]
    have hpV : p ∈ W \ closure D₁ := hOeq ▸ hε₀O hpball
    have hmem : p ∈ closure D₁ ∪ closure (D \ D₁) := hunion ▸ mem_univ p
    exact hmem.resolve_left hpV.2

end Conj5Carrier

end TopologyByExample
end

/-! ## Closed obstacles in the carrier recursion -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- The union of composants meeting a set. -/
def saturation (S : Set carrier) : Set carrier := ⋃ x ∈ S, composant x

/-- Each set is contained in its composant saturation. -/
theorem subset_saturation (S : Set carrier) : S ⊆ saturation S :=
  fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_composant_self x⟩

/-- Composant saturations are saturated. -/
theorem saturation_saturated (S : Set carrier) : ComposantSaturated (saturation S) := by
  intro x y hx hy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨z, hz, indecomposable_carrier.mem_composant_trans hxz hy⟩

/-- Countable sets have meager composant saturations. -/
theorem isMeagre_saturation_countable {S : Set carrier} (hS : S.Countable) :
    IsMeagre (saturation S) :=
  isMeagre_biUnion hS fun x _ ↦ indecomposable_carrier.isMeagre_composant x

/-- Countable sets have sigma-compact composant saturations. -/
theorem isSigmaCompact_saturation_countable {S : Set carrier} (hS : S.Countable) :
    IsSigmaCompact (saturation S) :=
  isSigmaCompact_biUnion hS fun x _ ↦ isSigmaCompact_composant x

/-- Compact sets have sigma-compact composant saturations. -/
theorem isSigmaCompact_saturation_compact {S : Set carrier} (hS : IsCompact S) :
    IsSigmaCompact (saturation S) := by
  rw [saturation, Conj5Cantor.composantSaturation_eq_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun U ↦
    Conj5Cantor.isCompact_relationImage
      (Conj5Cantor.isClosed_componentRelation
        (isOpen_of_mem_countableBasis U.property).isClosed_compl) hS

/-- Sigma-compact subsets of the carrier have G-delta complements. -/
theorem isGδ_compl_of_isSigmaCompact {S : Set carrier} (hS : IsSigmaCompact S) :
    IsGδ Sᶜ := by
  obtain ⟨K, hK, rfl⟩ := hS
  rw [compl_iUnion]
  exact IsGδ.iInter fun n ↦ (hK n).isClosed.isOpen_compl.isGδ

/-- In the compact carrier, a set with G-delta complement is sigma compact. -/
theorem isSigmaCompact_of_isGδ_compl {S : Set carrier} (hS : IsGδ Sᶜ) :
    IsSigmaCompact S := by
  obtain ⟨U, hU, he⟩ := hS.eq_iInter_nat
  have hS' : S = ⋃ n, (U n)ᶜ := by
    rw [← compl_compl S, he, compl_iInter]
  rw [hS']
  exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (hU n).isClosed_compl.isCompact

/-- Adjoining one point outside all occupied composants preserves independence. -/
theorem ComposantIndependent.insert {D : Set carrier} (hD : ComposantIndependent D)
    {r : carrier} (hr : ∀ x ∈ D, r ∉ composant x) : ComposantIndependent (insert r D) := by
  rintro x (rfl | hx) y (rfl | hy) hxy
  · rfl
  · exact False.elim (hr y hy (mem_composant_symm hxy))
  · exact False.elim (hr x hx hxy)
  · exact hD x hx y hy hxy

/-- Two transversals combine if their shared composants contain only shared points. -/
theorem ComposantIndependent.union_of_saturation {E C : Set carrier}
    (hE : ComposantIndependent E) (hC : ComposantIndependent C)
    (hCE : C ∩ saturation E ⊆ E) : ComposantIndependent (E ∪ C) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hE x hx y hy hxy
  · exact hE x hx y (hCE ⟨hy, mem_iUnion₂.mpr ⟨x, hx, hxy⟩⟩) hxy
  · exact hE x (hCE ⟨hx, mem_iUnion₂.mpr ⟨y, hy, mem_composant_symm hxy⟩⟩) y hy hxy
  · exact hC x hx y hy hxy

/-- A local graph curve has a closed trace on the carrier. -/
theorem isClosed_curveTrace {Δ : Set (ℝ × ℝ)} (J : LocalCurve Δ) :
    IsClosed ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve) :=
  J.isCompact_curve.isClosed.preimage continuous_subtype_val

/-- The trace of a local graph curve is nowhere dense in the carrier. -/
theorem isNowhereDense_curveTrace {Δ : Set (ℝ × ℝ)} (J : LocalCurve Δ) :
    IsNowhereDense ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve) := by
  apply (isClosed_curveTrace J).isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hpJ := interior_subset hp
  have hpy := J.height p.val hpJ
  let x : cantorSet := ⟨p.val.1, fst_mem_cantorSet p.property ⟨hpy.1.le, hpy.2.le⟩⟩
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := (Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve))
  have hpO : p.val ∈ O := by
    change p ∈ Subtype.val ⁻¹' O
    rw [hOeq]
    exact hp
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO p.val hpO
  let lo : ℝ := max (-1) (p.val.2 - ε)
  let hi : ℝ := min 1 (p.val.2 + ε)
  have hlo : lo < p.val.2 := max_lt hpy.1 (by linarith)
  have hhi : p.val.2 < hi := lt_min hpy.2 (by linarith)
  obtain ⟨y, hyJ, hy⟩ := ((J.countable_fibre x).dense_compl (𝕜 := ℝ)).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr (hlo.trans hhi))
  have hylo : -1 < y := (le_max_left _ _).trans_lt hy.1
  have hyhi : y < 1 := hy.2.trans_le (min_le_left _ _)
  let q := verticalPoint x ⟨y, hylo.le, hyhi.le⟩
  have hqball : q.val ∈ Metric.ball p.val ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · simpa [q, verticalPoint, x] using hε
    · rw [Real.dist_eq, abs_lt]
      have ha : p.val.2 - ε < y := (le_max_right _ _).trans_lt hy.1
      have hb : y < p.val.2 + ε := hy.2.trans_le (min_le_right _ _)
      change -ε < y - p.val.2 ∧ y - p.val.2 < ε
      constructor <;> linarith
  have hq : q ∈ interior ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve) :=
    hOeq ▸ hεO hqball
  apply hyJ
  have hqJ : q ∈ (Subtype.val : carrier → ℝ × ℝ) ⁻¹' J.curve := interior_subset hq
  exact hqJ

/-- A compact composant transversal has nowhere-dense sections in the retained band. -/
theorem isNowhereDense_verticalSection {S : Set carrier} (hSc : IsCompact S)
    (hSi : ComposantIndependent S) (x : cantorSet) :
    IsNowhereDense {y : ℝ | ((x : ℝ), y) ∈
      ((Subtype.val : carrier → ℝ × ℝ) '' S) ∩ (univ ×ˢ Icc (-1 : ℝ) 1)} := by
  let F := {y : ℝ | ((x : ℝ), y) ∈
    ((Subtype.val : carrier → ℝ × ℝ) '' S) ∩ (univ ×ˢ Icc (-1 : ℝ) 1)}
  have hFc : IsClosed F :=
    ((hSc.image continuous_subtype_val).isClosed.inter (isClosed_univ.prod isClosed_Icc)).preimage
      (continuous_const.prodMk continuous_id)
  have hFs : F.Subsingleton := by
    intro y hy z hz
    obtain ⟨⟨p, hp, hpe⟩, _, hyband⟩ := hy
    obtain ⟨⟨q, hq, hqe⟩, _, hzband⟩ := hz
    have hpv : p = verticalPoint x ⟨y, hyband⟩ := Subtype.ext hpe
    have hqv : q = verticalPoint x ⟨z, hzband⟩ := Subtype.ext hqe
    have he := hSi p hp q hq (by
      rw [hpv, hqv]
      exact verticalPoint_mem_composant x _ _)
    exact congrArg Prod.snd (hpe.symm.trans ((congrArg Subtype.val he).trans hqe))
  exact hFc.isNowhereDense_iff.mpr
    (interior_eq_empty_iff_dense_compl.mpr (hFs.countable.dense_compl (𝕜 := ℝ)))

end TopologyByExample.Conj5Carrier
end

/-! ## Cantor witnesses at a carrier construction stage -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- Base points of the countably many exceptional vertical composants. -/
def exceptionalSeed : Set carrier :=
  (fun x : cantorSet ↦ verticalPoint x ⟨0, by norm_num⟩) '' exceptionalCoordinates

/-- The exceptional seed is countable. -/
theorem countable_exceptionalSeed : exceptionalSeed.Countable :=
  countable_exceptionalCoordinates.image _

/-- The countable dense transversal used throughout the recursion. -/
structure Core where
  /-- The literal set of core points. -/
  points : Set carrier
  /-- The core is countable. -/
  countable : points.Countable
  /-- The core is dense in the continuum. -/
  dense : Dense points
  /-- Distinct core points belong to distinct composants. -/
  independent : ComposantIndependent points
  /-- Core points avoid all exceptional composants. -/
  avoids : ∀ x ∈ points, ∀ y ∈ exceptionalSeed, x ∉ composant y

/-- Such a core is actually obtained by countable choice in the open basis. -/
theorem nonempty_core : Nonempty Core := by
  obtain ⟨D, hDc, hDd, hDi, hDE⟩ :=
    exists_countable_dense_independent indecomposable_carrier countable_exceptionalSeed
  exact ⟨⟨D, hDc, hDd, hDi, hDE⟩⟩

/-- A nonconstant coloring after deleting finitely many core points. -/
structure Coloring (D : Set carrier) where
  /-- The deleted finite set. -/
  deleted : Set carrier
  /-- Deletion is finite. -/
  finite : deleted.Finite
  /-- Only core points are deleted. -/
  deleted_subset : deleted ⊆ D
  /-- The first color. -/
  red : Set carrier
  /-- The first color consists of surviving core points. -/
  red_subset : red ⊆ D \ deleted
  /-- Both colors occur. -/
  red_nonempty : red.Nonempty
  /-- The second color occurs. -/
  blue_nonempty : (D \ (deleted ∪ red)).Nonempty

/-- The second color of a finite-puncture coloring. -/
def Coloring.blue {D : Set carrier} (c : Coloring D) : Set carrier :=
  D \ (c.deleted ∪ c.red)

/-- The two colors together are exactly the surviving core. -/
theorem Coloring.colors_union {D : Set carrier} (c : Coloring D) :
    c.red ∪ c.blue = D \ c.deleted := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact c.red_subset hx
    · exact ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  · intro hx
    by_cases hr : x ∈ c.red
    · exact Or.inl hr
    · exact Or.inr ⟨hx.1, fun h ↦ h.elim hx.2 hr⟩

/-- A compact perfect transversal retained by the recursion. -/
structure CantorPiece (D : Set carrier) where
  /-- The underlying compact set. -/
  points : Set carrier
  /-- The set is nonempty. -/
  nonempty : points.Nonempty
  /-- The set is compact. -/
  compact : IsCompact points
  /-- The set has no isolated points. -/
  perfect : Perfect points
  /-- The set is totally disconnected. -/
  disconnected : IsTotallyDisconnected points
  /-- Its core trace is dense in it. -/
  dense_trace : points ⊆ closure (D ∩ points)
  /-- Its union with the core remains a composant transversal. -/
  independent : ComposantIndependent (D ∪ points)
  /-- Its composant saturation is meager. -/
  meagre : IsMeagre (saturation points)

/-- Two sequences of opposite colors converge to a point in the witness set. -/
def ColorWitness {D : Set carrier} (c : Coloring D) (C : Set carrier) : Prop :=
  ∃ (r : carrier) (a b : ℕ → carrier), r ∈ C ∧
    (∀ n, a n ∈ c.red ∩ C) ∧ (∀ n, b n ∈ c.blue ∩ C) ∧
    Tendsto a atTop (𝓝 r) ∧ Tendsto b atTop (𝓝 r)

/-- Construct a Cantor coloring witness avoiding the previous obstacles off the core. -/
theorem exists_cantor_witness {ι : Type*} [Countable ι]
    (D : Core) (c : Coloring D.points) {A : Set carrier}
    (hAs : ComposantSaturated A) (hAm : IsMeagre A) (hAc : IsSigmaCompact A)
    (hDA : saturation D.points ⊆ A) (hEA : exceptionalSeed ⊆ A)
    (J : ι → LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' D.points)) :
    ∃ C : CantorPiece D.points,
      Disjoint C.points c.deleted ∧ ColorWitness c C.points ∧
      C.points ∩ A ⊆ D.points ∧
      ∀ i, C.points ∩ ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (J i).curve) ⊆ D.points := by
  let H := (D.points \ c.deleted) ∪
    {p : carrier | p ∉ A ∧ ∀ i, p.val ∉ (J i).curve}
  have hH : IsPreconnected H := isPreconnected_residual_of_saturated hAs hAm hAc
    (fun x hx ↦ hEA ⟨x, hx, rfl⟩) J c.finite
  have hDsub : D.points ⊆ A := (subset_saturation D.points).trans hDA
  have hHP : Disjoint H c.deleted := by
    apply disjoint_left.mpr
    intro x hx hxP
    rcases hx with hx | hx
    · exact hx.2 hxP
    · exact hx.1 (hDsub (c.deleted_subset hxP))
  have hred : c.red ⊆ H := c.red_subset.trans subset_union_left
  have hblue : c.blue ⊆ H := by
    intro x hx
    exact Or.inl ⟨hx.1, fun h ↦ hx.2 (Or.inl h)⟩
  have hHd : H ⊆ closure (c.red ∪ c.blue) := by
    rw [c.colors_union, (D.dense.sdiff_finite c.finite).closure_eq]
    exact subset_univ H
  obtain ⟨r, a, b, hr, ha, hb, har, hbr, hTc, hTcnt, hTH⟩ :=
    exists_compact_color_witness hH hred hblue c.red_nonempty c.blue_nonempty hHd
  let T := insert r (range a ∪ range b)
  let B := A ∪ ⋃ i, (Subtype.val : carrier → ℝ × ℝ) ⁻¹' (J i).curve
  have hBσ : IsGδ Bᶜ := by
    rw [compl_union, compl_iUnion]
    exact (isGδ_compl_of_isSigmaCompact hAc).inter
      (IsGδ.iInter fun i ↦ (isClosed_curveTrace (J i)).isOpen_compl.isGδ)
  have hBm : IsMeagre B := hAm.union
    (isMeagre_iUnion fun i ↦ (isNowhereDense_curveTrace (J i)).isMeagre)
  have hTB : T ∩ B ⊆ D.points := by
    rintro x ⟨hx, hxB⟩
    rcases hTH hx with hx | hx
    · exact hx.1
    · rcases hxB with hxA | hxJ
      · exact False.elim (hx.1 hxA)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hxJ
        exact False.elim (hx.2 i hi)
  have hDT : D.points ∪ T ⊆ insert r D.points := by
    rintro x (hx | rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inr hx
    · exact mem_insert _ _
    · exact Or.inr (c.red_subset (ha n)).1
    · exact Or.inr (hb n).1
  have hInd : ComposantIndependent (D.points ∪ T) := by
    rcases hr with hr | hr
    · apply D.independent.mono
      intro x hx
      rcases hDT hx with rfl | hx
      · exact hr.1
      · exact hx
    · apply (D.independent.insert ?_).mono hDT
      intro x hx hrx
      exact hr.1 (hDA (mem_iUnion₂.mpr ⟨x, hx, hrx⟩))
  obtain ⟨C, hCn, hCc, hCp, hCt, hTC, hCU, hCD, hCi, hCB, hCm, _⟩ :=
    Conj5Cantor.exists_relative_composant_cantor indecomposable_carrier
      D.dense hTc hTcnt ⟨r, mem_insert r _⟩ c.finite.isClosed.isOpen_compl
      (fun x hx hxP ↦ hHP.notMem_of_mem_left (hTH hx) hxP) hBσ hBm hTB hInd
  have hCind : ComposantIndependent (D.points ∪ C) :=
    D.independent.union_of_saturation hCi
      (fun x hx ↦ hCB ⟨hx.1, Or.inl (hDA hx.2)⟩)
  refine ⟨⟨C, hCn, hCc, hCp, hCt, hCD, hCind, hCm⟩,
    disjoint_left.mpr (fun x hx ↦ hCU hx), ?_, ?_, ?_⟩
  · exact ⟨r, a, b, hTC (mem_insert r _),
      fun n ↦ ⟨ha n, hTC (Or.inr (Or.inl ⟨n, rfl⟩))⟩,
      fun n ↦ ⟨hb n, hTC (Or.inr (Or.inr ⟨n, rfl⟩))⟩, har, hbr⟩
  · exact fun x hx ↦ hCB ⟨hx.1, Or.inl hx.2⟩
  · exact fun i x hx ↦ hCB ⟨hx.1, Or.inr (mem_iUnion.mpr ⟨i, hx.2⟩)⟩

end TopologyByExample.Conj5Carrier
end

/-! ## The simultaneous Cantor and graph stage -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- A core subset locally dense in a retained strip rectangle. -/
def GoodTrace (D : Set carrier) : Type :=
  {δ : Set carrier // δ ⊆ D ∧ MillerCH.IsLocallyDenseInStrip δ}

/-- The constructed data retained at one ordinal stage. -/
structure StagePair (D : Set carrier) where
  /-- The compact coloring witness. -/
  cantor : CantorPiece D
  /-- The separating graph curve. -/
  curve : LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' D)

/-- One countable stage simultaneously constructs the coloring witness and the graph curve. -/
theorem exists_stage {ι : Type*} [Countable ι] (D : Core) (c : Coloring D.points)
    (δ : GoodTrace D.points) (old : ι → StagePair D.points) :
    ∃ out : StagePair D.points,
      Disjoint out.cantor.points c.deleted ∧ ColorWitness c out.cantor.points ∧
      (∀ i, out.cantor.points ∩ saturation (old i).cantor.points ⊆ D.points) ∧
      (∀ i, out.cantor.points ∩
        ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (old i).curve.curve) ⊆ D.points) ∧
      (out.curve.curve ∩ ((Subtype.val : carrier → ℝ × ℝ) '' out.cantor.points) ⊆
        (Subtype.val : carrier → ℝ × ℝ) '' δ.val) ∧
      (∀ i, out.curve.curve ∩ ((Subtype.val : carrier → ℝ × ℝ) '' (old i).cantor.points) ⊆
        (Subtype.val : carrier → ℝ × ℝ) '' δ.val) ∧
      Disjoint out.curve.curve ((Subtype.val : carrier → ℝ × ℝ) '' (D.points \ δ.val)) := by
  classical
  let base := saturation (D.points ∪ exceptionalSeed)
  let A := base ∪ ⋃ i, saturation (old i).cantor.points
  have hbasec : IsSigmaCompact base :=
    isSigmaCompact_saturation_countable (D.countable.union countable_exceptionalSeed)
  have hAs : ComposantSaturated A := by
    intro x y hx hy
    rcases hx with hx | hx
    · exact Or.inl (saturation_saturated _ hx hy)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨i, saturation_saturated _ hi hy⟩)
  have hAm : IsMeagre A :=
    (isMeagre_saturation_countable (D.countable.union countable_exceptionalSeed)).union
      (isMeagre_iUnion fun i ↦ (old i).cantor.meagre)
  have hAc : IsSigmaCompact A := by
    apply isSigmaCompact_of_isGδ_compl
    rw [compl_union, compl_iUnion]
    exact (isGδ_compl_of_isSigmaCompact hbasec).inter
      (IsGδ.iInter fun i ↦ isGδ_compl_of_isSigmaCompact
        (isSigmaCompact_saturation_compact (old i).cantor.compact))
  have hDA : saturation D.points ⊆ A := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact Or.inl (mem_iUnion₂.mpr ⟨y, Or.inl hy, hxy⟩)
  have hEA : exceptionalSeed ⊆ A := fun x hx ↦
    Or.inl (subset_saturation _ (Or.inr hx))
  obtain ⟨C, hCP, hCw, hCA, hCJ⟩ :=
    exists_cantor_witness D c hAs hAm hAc hDA hEA (fun i ↦ (old i).curve)
  let allC : Option ι → CantorPiece D.points := fun i ↦ i.elim C (fun i ↦ (old i).cantor)
  obtain ⟨e, he⟩ := exists_surjective_nat (Option ι)
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦
    ((Subtype.val : carrier → ℝ × ℝ) '' (allC (e n)).points) ∩ (univ ×ˢ Icc (-1 : ℝ) 1)
  have hKc (n : ℕ) : IsClosed (K n) :=
    ((allC (e n)).compact.image continuous_subtype_val).isClosed.inter
      (isClosed_univ.prod isClosed_Icc)
  have hKK (n : ℕ) : K n ⊆ carrier := by
    rintro x ⟨⟨y, _, rfl⟩, _⟩
    exact y.property
  have hthin (n : ℕ) (x : cantorSet) :
      IsNowhereDense {y : ℝ | ((x : ℝ), y) ∈ K n} :=
    isNowhereDense_verticalSection (allC (e n)).compact
      ((allC (e n)).independent.mono subset_union_right) x
  let H := (Subtype.val : carrier → ℝ × ℝ) '' (D.points \ δ.val)
  have hδH : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ.val) H := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    exact hq.2 (Subtype.val_injective heq ▸ hp)
  obtain ⟨x, l, r, lo, hi, hl, hr, hlo, hlt, hhi, hdense⟩ := δ.property.2
  obtain ⟨J, hJH, _, hJK⟩ := exists_localCurve_compact
    (D.countable.mono δ.property.1) ((D.countable.mono sdiff_subset).image _)
    hδH K hKc hKK hthin x hl hr hlo hlt hhi hdense
  have hJC (i : Option ι) :
      J.curve ∩ ((Subtype.val : carrier → ℝ × ℝ) '' (allC i).points) ⊆
        (Subtype.val : carrier → ℝ × ℝ) '' δ.val := by
    obtain ⟨n, hn⟩ := he i
    intro p hp
    apply (hJK n).2
    refine ⟨hp.1, ?_⟩
    change p ∈ ((Subtype.val : carrier → ℝ × ℝ) '' (allC (e n)).points) ∩ _
    rw [hn]
    exact ⟨hp.2, trivial, (J.height _ hp.1).1.le, (J.height _ hp.1).2.le⟩
  refine ⟨⟨C, J.mono (image_mono δ.property.1)⟩, hCP, hCw, ?_, hCJ,
    hJC none, (fun i ↦ hJC (some i)), hJH⟩
  intro i p hp
  exact hCA ⟨hp.1, Or.inr (mem_iUnion.mpr ⟨i, hp.2⟩)⟩

end TopologyByExample.Conj5Carrier
end

/-! ## Enumerating the carrier requirements under CH -/

noncomputable section
open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- The type of all subsets of the countable core, viewed in the ambient continuum. -/
def Core.Subsets (D : Core) : Type := {S : Set carrier // S ⊆ D.points}

/-- There are at most continuum many core subsets. -/
theorem Core.cardinal_subsets (D : Core) : #D.Subsets ≤ 𝔠 := by
  have : Countable D.points := D.countable.to_subtype
  let code : D.Subsets → Set D.points := fun S ↦ Subtype.val ⁻¹' S.val
  have hi : Function.Injective code := by
    intro S T he
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hh : (⟨x, S.property hx⟩ : D.points) ∈ code S := hx
      rw [he] at hh
      exact hh
    · intro hx
      have hh : (⟨x, T.property hx⟩ : D.points) ∈ code T := hx
      rw [← he] at hh
      exact hh
  calc
    #D.Subsets ≤ #(Set D.points) := Cardinal.mk_le_of_injective hi
    _ = 2 ^ #D.points := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero Cardinal.mk_le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

/-- There are at most continuum many finite-puncture coloring requirements. -/
theorem cardinal_coloring (D : Core) : #(Coloring D.points) ≤ 𝔠 := by
  let code : Coloring D.points → D.Subsets × D.Subsets := fun c ↦
    (⟨c.deleted, c.deleted_subset⟩, ⟨c.red, c.red_subset.trans sdiff_subset⟩)
  have hi : Function.Injective code := by
    intro c d he
    have h₁ : c.deleted = d.deleted := congrArg (fun q : D.Subsets × D.Subsets ↦ q.1.val) he
    have h₂ : c.red = d.red := congrArg (fun q : D.Subsets × D.Subsets ↦ q.2.val) he
    cases c
    cases d
    cases h₁
    cases h₂
    rfl
  calc
    #(Coloring D.points) ≤ #(D.Subsets × D.Subsets) := Cardinal.mk_le_of_injective hi
    _ = #D.Subsets * #D.Subsets := by simp only [Cardinal.mk_prod, Cardinal.lift_id]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' D.cardinal_subsets D.cardinal_subsets
    _ = 𝔠 := continuum_mul_self

/-- There are at most continuum many trace requirements. -/
theorem cardinal_trace (D : Core) : #(GoodTrace D.points) ≤ 𝔠 := by
  let f : GoodTrace D.points → D.Subsets := fun δ ↦ ⟨δ.val, δ.property.1⟩
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun S : D.Subsets ↦ S.val) he)
  exact (Cardinal.mk_le_of_injective hi).trans D.cardinal_subsets

/-- Every dense core has a nonconstant coloring. -/
theorem nonempty_coloring (D : Core) : Nonempty (Coloring D.points) := by
  have hn : ¬D.points.Subsingleton := by
    intro hs
    have hu : (univ : Set carrier).Subsingleton := D.dense.closure_eq ▸ hs.closure
    obtain ⟨x, y, hxy⟩ := exists_pair_ne carrier
    exact hxy (hu (mem_univ x) (mem_univ y))
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hn
  refine ⟨⟨∅, finite_empty, empty_subset _, {x}, ?_, singleton_nonempty x, ?_⟩⟩
  · rintro z rfl
    exact ⟨hx, notMem_empty _⟩
  · exact ⟨y, hy, fun h ↦ h.elim (notMem_empty y) (fun he ↦ hxy he.symm)⟩

/-- The entire core is locally dense in a retained strip rectangle. -/
theorem nonempty_trace (D : Core) : Nonempty (GoodTrace D.points) := by
  refine ⟨⟨D.points, subset_rfl, ⟨0, zero_mem_cantorSet⟩, -1, 1, -1, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  exact fun p _ ↦ D.dense p

/-- Under CH, every nonempty type of cardinal at most continuum has an ordinal enumeration. -/
theorem exists_omegaOne_enumeration {Y : Type} [Nonempty Y] (hY : #Y ≤ 𝔠)
    (hCH : continuum.{0} = aleph 1) : ∃ f : OmegaOne → Y, Function.Surjective f := by
  have hc : #Y ≤ #OmegaOne := by
    rw [OrdinalCardinalities.omegaOne, ← hCH]
    exact hY
  obtain ⟨e⟩ := hc
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- CH supplies the coloring enumeration required by the recursion. -/
theorem exists_color_enumeration (D : Core) (hCH : continuum.{0} = aleph 1) :
    ∃ f : OmegaOne → Coloring D.points, Function.Surjective f := by
  have := nonempty_coloring D
  exact exists_omegaOne_enumeration (cardinal_coloring D) hCH

/-- CH supplies the trace enumeration required by the recursion. -/
theorem exists_trace_enumeration (D : Core) (hCH : continuum.{0} = aleph 1) :
    ∃ f : OmegaOne → GoodTrace D.points, Function.Surjective f := by
  have := nonempty_trace D
  exact exists_omegaOne_enumeration (cardinal_trace D) hCH

end TopologyByExample.Conj5Carrier
end

/-! ## The transfinite carrier construction -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- The compatibility conditions imposed at one stage. -/
structure StageValid {ι : Type*} {D : Set carrier} (c : Coloring D) (δ : GoodTrace D)
    (old : ι → StagePair D) (out : StagePair D) : Prop where
  /-- The new Cantor avoids the deleted core points. -/
  avoids_deleted : Disjoint out.cantor.points c.deleted
  /-- The new Cantor detects the requested coloring. -/
  witness : ColorWitness c out.cantor.points
  /-- New noncore points avoid all previously occupied composants. -/
  avoids_composants : ∀ i, out.cantor.points ∩ saturation (old i).cantor.points ⊆ D
  /-- New noncore points avoid all previous curves. -/
  avoids_curves : ∀ i, out.cantor.points ∩
    ((Subtype.val : carrier → ℝ × ℝ) ⁻¹' (old i).curve.curve) ⊆ D
  /-- The new curve has the required trace on the new Cantor. -/
  trace_self : out.curve.curve ∩ ((Subtype.val : carrier → ℝ × ℝ) '' out.cantor.points) ⊆
    (Subtype.val : carrier → ℝ × ℝ) '' δ.val
  /-- The new curve has the required trace on previous Cantors. -/
  trace_old : ∀ i, out.curve.curve ∩ ((Subtype.val : carrier → ℝ × ℝ) '' (old i).cantor.points) ⊆
    (Subtype.val : carrier → ℝ × ℝ) '' δ.val
  /-- No unwanted core point lies on the curve. -/
  avoids_core : Disjoint out.curve.curve ((Subtype.val : carrier → ℝ × ℝ) '' (D \ δ.val))

/-- The valid next stage exists for any countable history. -/
theorem exists_valid_stage {ι : Type*} [Countable ι] (D : Core) (c : Coloring D.points)
    (δ : GoodTrace D.points) (old : ι → StagePair D.points) :
    ∃ out, StageValid c δ old out := by
  obtain ⟨out, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_stage D c δ old
  exact ⟨out, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- A valid stage exists after all predecessors of any countable ordinal. -/
theorem exists_ordinal_stage (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (a : OmegaOne)
    (old : ∀ b, b < a → StagePair D.points) :
    ∃ out, StageValid (colors a) (traces a) (fun b : Iio a ↦ old b.val b.property) out := by
  have : Countable (Iio a) := (OmegaOne.countable_Iio a).to_subtype
  exact exists_valid_stage D (colors a) (traces a) _

/-- The actual transfinite sequence of Cantor pieces and curves. -/
def stages (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) : OmegaOne → StagePair D.points :=
  wellFounded_lt.fix fun a old ↦ (exists_ordinal_stage D colors traces a old).choose

/-- Every constructed stage satisfies its compatibility conditions. -/
theorem stages_spec (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (a : OmegaOne) :
    StageValid (colors a) (traces a)
      (fun b : Iio a ↦ stages D colors traces b.val) (stages D colors traces a) := by
  rw [stages, WellFounded.fix_eq]
  exact (exists_ordinal_stage D colors traces a (fun b _ ↦ stages D colors traces b)).choose_spec

/-- The planar carrier built by the recursion. -/
def carrierSet (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) : Set carrier :=
  D.points ∪ ⋃ a, (stages D colors traces a).cantor.points

/-- The final carrier is dense in the ambient continuum. -/
theorem dense_carrierSet (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) : Dense (carrierSet D colors traces) :=
  D.dense.mono subset_union_left

/-- Every Cantor piece is contained in the final carrier. -/
theorem stage_subset_carrierSet (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (a : OmegaOne) :
    (stages D colors traces a).cantor.points ⊆ carrierSet D colors traces :=
  fun _ hx ↦ Or.inr (mem_iUnion.mpr ⟨a, hx⟩)

/-- A later and an earlier Cantor remain jointly independent with the core. -/
theorem independent_pair (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) {a b : OmegaOne} (hab : a < b) :
    ComposantIndependent
      ((D.points ∪ (stages D colors traces a).cantor.points) ∪
        (stages D colors traces b).cantor.points) := by
  apply (stages D colors traces a).cantor.independent.union_of_saturation
    ((stages D colors traces b).cantor.independent.mono subset_union_right)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx.2
  rcases hy with hy | hy
  · left
    have he := (stages D colors traces b).cantor.independent y (Or.inl hy) x
      (Or.inr hx.1) hxy
    exact he ▸ hy
  · left
    exact (stages_spec D colors traces b).avoids_composants ⟨a, hab⟩
      ⟨hx.1, mem_iUnion₂.mpr ⟨y, hy, hxy⟩⟩

/-- The entire final carrier meets each composant at most once. -/
theorem independent_carrierSet (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) :
    ComposantIndependent (carrierSet D colors traces) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact D.independent x hx y hy hxy
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    exact (stages D colors traces b).cantor.independent x (Or.inl hx) y (Or.inr hb) hxy
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    exact (stages D colors traces a).cantor.independent x (Or.inr ha) y (Or.inl hy) hxy
  · obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact independent_pair D colors traces hab x (Or.inl (Or.inr ha)) y (Or.inr hb) hxy
    · exact (stages D colors traces a).cantor.independent x (Or.inr ha) y (Or.inr hb) hxy
    · exact independent_pair D colors traces hba x (Or.inr ha) y (Or.inl (Or.inr hb)) hxy

/-- Every constructed curve meets the core only in its prescribed trace subset. -/
theorem core_mem_of_mem_curve (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (a : OmegaOne) {p : carrier}
    (hpD : p ∈ D.points) (hpJ : p.val ∈ (stages D colors traces a).curve.curve) :
    p ∈ (traces a).val := by
  by_contra hp
  exact (stages_spec D colors traces a).avoids_core.notMem_of_mem_left hpJ
    (mem_image_of_mem _ ⟨hpD, hp⟩)

/-- Every constructed curve meets the final carrier only in its prescribed trace subset. -/
theorem carrier_mem_of_mem_curve (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (a : OmegaOne) {p : carrier}
    (hpM : p ∈ carrierSet D colors traces)
    (hpJ : p.val ∈ (stages D colors traces a).curve.curve) : p ∈ (traces a).val := by
  rcases hpM with hpD | hpM
  · exact core_mem_of_mem_curve D colors traces a hpD hpJ
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hpM
    rcases lt_trichotomy b a with hba | rfl | hab
    · obtain ⟨q, hq, he⟩ := (stages_spec D colors traces a).trace_old ⟨b, hba⟩
        ⟨hpJ, mem_image_of_mem _ hb⟩
      exact Subtype.val_injective he ▸ hq
    · obtain ⟨q, hq, he⟩ := (stages_spec D colors traces b).trace_self
        ⟨hpJ, mem_image_of_mem _ hb⟩
      exact Subtype.val_injective he ▸ hq
    · exact core_mem_of_mem_curve D colors traces a
        ((stages_spec D colors traces b).avoids_curves ⟨a, hab⟩ ⟨hb, hpJ⟩) hpJ

end TopologyByExample.Conj5Carrier
end

/-! ## Connectedness and core intersection of the constructed carrier -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.Conj5Carrier

open MillerPlane

/-- Every coloring requirement has its witness in the final carrier. -/
theorem exists_witness_in_carrier (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (hcolors : Function.Surjective colors)
    (c : Coloring D.points) :
    ∃ C : CantorPiece D.points, C.points ⊆ carrierSet D colors traces ∧
      Disjoint C.points c.deleted ∧ ColorWitness c C.points := by
  obtain ⟨a, ha⟩ := hcolors c
  refine ⟨(stages D colors traces a).cantor, stage_subset_carrierSet D colors traces a, ?_, ?_⟩
  · simpa only [ha] using (stages_spec D colors traces a).avoids_deleted
  · simpa only [ha] using (stages_spec D colors traces a).witness

/-- Finite deletion from the core leaves the final carrier connected. -/
theorem isPreconnected_carrier_sdiff (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (hcolors : Function.Surjective colors)
    {P : Set carrier} (hP : P.Finite) (hPD : P ⊆ D.points) :
    IsPreconnected (carrierSet D colors traces \ P) := by
  intro U V hU hV hcover hUne hVne
  by_contra hdis
  have hDP : Dense (D.points \ P) := D.dense.sdiff_finite hP
  obtain ⟨x, hxD, hxU⟩ := hDP.exists_mem_open hU (hUne.mono inter_subset_right)
  obtain ⟨y, hyD, hyV⟩ := hDP.exists_mem_open hV (hVne.mono inter_subset_right)
  let R := (D.points \ P) ∩ U
  have hR : R ⊆ D.points \ P := inter_subset_left
  have hblue : (D.points \ (P ∪ R)).Nonempty := by
    refine ⟨y, hyD.1, ?_⟩
    rintro (hyP | hyR)
    · exact hyD.2 hyP
    · exact hdis ⟨y, ⟨Or.inl hyD.1, hyD.2⟩, hyR.2, hyV⟩
  let c : Coloring D.points := ⟨P, hP, hPD, R, hR, ⟨x, hxD, hxU⟩, hblue⟩
  obtain ⟨C, hCM, hCP, r, a, b, hrC, ha, hb, har, hbr⟩ :=
    exists_witness_in_carrier D colors traces hcolors c
  have hCS : C.points ⊆ carrierSet D colors traces \ P :=
    fun z hz ↦ ⟨hCM hz, hCP.notMem_of_mem_left hz⟩
  have haU (n : ℕ) : a n ∈ U := (ha n).1.2
  have hbV (n : ℕ) : b n ∈ V := by
    apply (hcover (hCS (hb n).2)).resolve_left
    intro hnU
    exact (hb n).1.2 (Or.inr ⟨⟨(hb n).1.1,
      fun hnP ↦ (hb n).1.2 (Or.inl hnP)⟩, hnU⟩)
  rcases hcover (hCS hrC) with hrU | hrV
  · obtain ⟨n, hn⟩ := (hbr.eventually (hU.mem_nhds hrU)).exists
    exact hdis ⟨b n, hCS (hb n).2, hn, hbV n⟩
  · obtain ⟨n, hn⟩ := (har.eventually (hV.mem_nhds hrV)).exists
    exact hdis ⟨a n, hCS (ha n).2, haU n, hn⟩

/-- The final carrier is connected when every coloring is handled. -/
theorem isPreconnected_carrierSet (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (hcolors : Function.Surjective colors) :
    IsPreconnected (carrierSet D colors traces) := by
  simpa only [sdiff_empty] using
    isPreconnected_carrier_sdiff D colors traces hcolors finite_empty (empty_subset _)

/-- Each composant intersection with the carrier is countable. -/
theorem countable_composant_inter (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (q : carrier) :
    (carrierSet D colors traces ∩ composant q).Countable := by
  apply Set.Subsingleton.countable
  intro x hx y hy
  exact independent_carrierSet D colors traces x hx.1 y hy.1
    (indecomposable_carrier.mem_composant_trans (mem_composant_symm hx.2) hy.2)

/-- Every nondegenerate connected carrier subset is dense in the ambient continuum. -/
theorem dense_connected_subset (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) {S : Set carrier}
    (hSM : S ⊆ carrierSet D colors traces) (hS : IsPreconnected S)
    (hSn : ¬S.Subsingleton) : Dense S :=
  dense_of_countable_composant_intersections (countable_composant_inter D colors traces)
    hSM hS hSn

/-- Two nondegenerate connected carrier subsets intersect in the core. -/
theorem connected_sets_intersect_core (D : Core) (colors : OmegaOne → Coloring D.points)
    (traces : OmegaOne → GoodTrace D.points) (htraces : Function.Surjective traces)
    {S T : Set carrier} (hSM : S ⊆ carrierSet D colors traces)
    (hTM : T ⊆ carrierSet D colors traces) (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSn : ¬S.Subsingleton) (hTn : ¬T.Subsingleton) : (S ∩ T ∩ D.points).Nonempty := by
  have hSd := dense_connected_subset D colors traces hSM hS hSn
  have hTd := dense_connected_subset D colors traces hTM hT hTn
  let R := S ∩ D.points
  rcases exists_locallyDense_of_dense_partition D.dense R inter_subset_right with hR | hB
  · obtain ⟨a, ha⟩ := htraces ⟨R, inter_subset_right, hR⟩
    obtain ⟨p, hpJ, hpT⟩ :=
      (stages D colors traces a).curve.separating_carrier.inter_nonempty hT hTd
    have hpR := carrier_mem_of_mem_curve D colors traces a (hTM hpT) hpJ
    change p ∈ (traces a).val at hpR
    rw [ha] at hpR
    exact ⟨p, ⟨hpR.1, hpT⟩, hpR.2⟩
  · obtain ⟨a, ha⟩ := htraces ⟨D.points \ R, sdiff_subset, hB⟩
    obtain ⟨p, hpJ, hpS⟩ :=
      (stages D colors traces a).curve.separating_carrier.inter_nonempty hS hSd
    have hpB := carrier_mem_of_mem_curve D colors traces a (hSM hpS) hpJ
    change p ∈ (traces a).val at hpB
    rw [ha] at hpB
    exact False.elim (hpB.2 ⟨hpS, hpB.1⟩)

/-- The core-intersection property expressed for subsets of the carrier subtype. -/
theorem subtype_connected_sets_intersect_core (D : Core)
    (colors : OmegaOne → Coloring D.points) (traces : OmegaOne → GoodTrace D.points)
    (htraces : Function.Surjective traces)
    (S T : Set (carrierSet D colors traces)) (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSn : ¬S.Subsingleton) (hTn : ¬T.Subsingleton) :
    (S ∩ T ∩ ((Subtype.val : carrierSet D colors traces → carrier) ⁻¹' D.points)).Nonempty := by
  have hSm : (Subtype.val '' S : Set carrier) ⊆ carrierSet D colors traces := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hTm : (Subtype.val '' T : Set carrier) ⊆ carrierSet D colors traces := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hSi : ¬(Subtype.val '' S : Set carrier).Subsingleton := by
    intro h
    exact hSn fun x hx y hy ↦ Subtype.ext (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  have hTi : ¬(Subtype.val '' T : Set carrier).Subsingleton := by
    intro h
    exact hTn fun x hx y hy ↦ Subtype.ext (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  obtain ⟨p, ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩, hpD⟩ :=
    connected_sets_intersect_core D colors traces htraces hSm hTm
      (hS.image Subtype.val continuous_subtype_val.continuousOn)
      (hT.image Subtype.val continuous_subtype_val.continuousOn) hSi hTi
  have hxy : x = y := Subtype.ext (hxp.trans hyp.symm)
  refine ⟨x, ⟨hx, hxy ▸ hy⟩, ?_⟩
  change x.val ∈ D.points
  rw [hxp]
  exact hpD

end TopologyByExample.Conj5Carrier
end

/-! ## The constructed CH carrier with compact coloring witnesses -/

noncomputable section
open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample.Conj5Carrier

open MillerPlane

namespace CantorPiece

variable {D : Set carrier} (C : CantorPiece D)

instance : Nonempty C.points := C.nonempty.to_subtype

instance : CompactSpace C.points := isCompact_iff_compactSpace.mp C.compact

instance : TotallyDisconnectedSpace C.points :=
  totallyDisconnectedSpace_subtype_iff.mpr C.disconnected

instance : PerfectSpace C.points := by
  constructor
  rw [preperfect_iff_nhds]
  intro x _ U hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype C.points x U).mp hU
  obtain ⟨y, ⟨hyV, hyC⟩, hyx⟩ :=
    preperfect_iff_nhds.mp C.perfect.acc x.val x.property V hV
  exact ⟨⟨y, hyC⟩, ⟨hVU hyV, mem_univ _⟩, fun he ↦ hyx (congrArg Subtype.val he)⟩

/-- The core points within the Cantor piece. -/
def coreTrace : Set C.points := (Subtype.val : C.points → carrier) ⁻¹' D

/-- The core trace is dense in the Cantor piece. -/
theorem dense_coreTrace : Dense C.coreTrace := by
  apply IsInducing.subtypeVal.dense_iff.mpr
  intro x
  have he : (Subtype.val : C.points → carrier) '' C.coreTrace = D ∩ C.points := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.property⟩
    · intro hp
      exact ⟨⟨p, hp.2⟩, hp.1, rfl⟩
  rw [he]
  exact C.dense_trace x.property

/-- The core trace is countable whenever the core is countable. -/
theorem countable_coreTrace (hD : D.Countable) : C.coreTrace.Countable :=
  hD.preimage Subtype.val_injective

end CantorPiece

/-- A fixed actual choice of the countable dense independent core. -/
def core : Core := Classical.choice nonempty_core

/-- The coloring enumeration supplied by CH. -/
def colorEnumeration (hCH : continuum.{0} = aleph 1) : OmegaOne → Coloring core.points :=
  (exists_color_enumeration core hCH).choose

/-- The trace enumeration supplied by CH. -/
def traceEnumeration (hCH : continuum.{0} = aleph 1) : OmegaOne → GoodTrace core.points :=
  (exists_trace_enumeration core hCH).choose

/-- The actual planar carrier produced under CH. -/
def constructedSet (hCH : continuum.{0} = aleph 1) : Set carrier :=
  carrierSet core (colorEnumeration hCH) (traceEnumeration hCH)

/-- The fixed core is contained in the constructed carrier. -/
theorem core_subset_constructedSet (hCH : continuum.{0} = aleph 1) :
    core.points ⊆ constructedSet hCH := subset_union_left

/-- The constructed carrier is dense in the ambient continuum. -/
theorem dense_constructedSet (hCH : continuum.{0} = aleph 1) : Dense (constructedSet hCH) :=
  dense_carrierSet core _ _

/-- The constructed carrier meets every composant at most once. -/
theorem independent_constructedSet (hCH : continuum.{0} = aleph 1) :
    ComposantIndependent (constructedSet hCH) := independent_carrierSet core _ _

/-- The constructed carrier is connected. -/
theorem isPreconnected_constructedSet (hCH : continuum.{0} = aleph 1) :
    IsPreconnected (constructedSet hCH) :=
  isPreconnected_carrierSet core _ _ (exists_color_enumeration core hCH).choose_spec

/-- The constructed carrier remains connected after finite core deletion. -/
theorem isPreconnected_constructedSet_sdiff (hCH : continuum.{0} = aleph 1)
    {P : Set carrier} (hP : P.Finite) (hPD : P ⊆ core.points) :
    IsPreconnected (constructedSet hCH \ P) :=
  isPreconnected_carrier_sdiff core _ _ (exists_color_enumeration core hCH).choose_spec hP hPD

/-- Every nonconstant finite-puncture coloring has an actual compact witness in the carrier. -/
theorem exists_constructed_witness (hCH : continuum.{0} = aleph 1)
    (c : Coloring core.points) :
    ∃ C : CantorPiece core.points, C.points ⊆ constructedSet hCH ∧
      Disjoint C.points c.deleted ∧ ColorWitness c C.points :=
  exists_witness_in_carrier core _ _ (exists_color_enumeration core hCH).choose_spec c

/-- Connected nondegenerate subsets of the actual carrier meet in the core. -/
theorem constructed_core_intersection (hCH : continuum.{0} = aleph 1)
    (S T : Set (constructedSet hCH)) (hS : IsPreconnected S) (hT : IsPreconnected T)
    (hSn : ¬S.Subsingleton) (hTn : ¬T.Subsingleton) :
    (S ∩ T ∩ ((Subtype.val : constructedSet hCH → carrier) ⁻¹' core.points)).Nonempty :=
  subtype_connected_sets_intersect_core core _ _
    (exists_trace_enumeration core hCH).choose_spec S T hS hT hSn hTn

end TopologyByExample.Conj5Carrier
end
