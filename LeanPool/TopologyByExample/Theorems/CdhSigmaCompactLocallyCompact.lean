/-
Copyright (c) 2026 David R. MacIver, Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver, Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupCore
public import LeanPool.TopologyByExample.Theorems.PolishSpacesCore

/-!
# TBE-OP-4921: σ-compact second-countable Hausdorff CDH spaces are locally compact

We prove `FrontierMined.SharpnessSigmaCompactSecondCountableT2CdhLocallyCompactNoBaire`: every
σ-compact, second-countable Hausdorff space `X` which is countable dense homogeneous is locally
compact. No Baire hypothesis is needed.

The argument works with the orbits of the homeomorphism group of `X`.

* Every orbit `O` is open, hence clopen. If `O` had empty interior, a countable set `D` dense in
  the complement of `O` would be dense in `X`, and a homeomorphism carrying `D` onto `D ∪ {p}`
  (with `p ∈ O`) would carry a point outside `O` to `p`.
* Countable sets `A, B ⊆ O` dense in `O` can be matched by a homeomorphism: add a fixed countable
  set dense in the complement of `O` to both, and use that homeomorphisms preserve `O`.
* If some compact set has interior meeting the orbit of `x`, transporting it by a homeomorphism
  gives a compact neighbourhood of `x`. So it suffices to rule out an orbit `O` meeting the
  interior of no compact set. Such an `O` has no isolated points and is uncountable. Using a
  countable basis and the compact covering `Kₙ` of `O`, pick a countable `D` dense in `O` with
  each `D ∩ Kₙ` finite; then `O \ D` is an `F_σ` set. By the Cantor–Bendixson theorem some `Kₙ`
  contains a nonempty perfect compact set `P`; let `E` be `D` together with a countable dense
  subset of `P`. A homeomorphism carries `D` onto `E`, so `O \ E` is also `F_σ`, and then the
  dense `G_δ` subsets `P ∖ (O \ E)` and `P \ E` of the compact Hausdorff (hence Baire) space `P`
  are disjoint, a contradiction.

The argument adapts the two-dense-sets technique of M. Hrušák and B. Zamora Avilés, *Countable
dense homogeneity of definable spaces* (arXiv:math/0402442): Lemma 2.1 there (after Fitzpatrick
and Zhou), the decomposition Lemma 2.2 and Theorem 2.3, all stated for separable metric spaces,
were read. The adaptation to Hausdorff σ-compact spaces (compact covering together with the
Cantor–Bendixson theorem, instead of metrizability of `X`) was proposed by an AI model (OpenAI's
Codex, GPT-6.2 Astra) asked for help on this problem, and checked by the agents and by Lean. No
published source stating the result for Hausdorff spaces that are not assumed metrizable was
found. It is not claimed as new, and has not been checked by a human. The result removes the
Baire hypothesis from
`TopologyByExample.PolishSpaces.sigmaCompact_secondCountable_t2_baire_cdh_locallyCompact`.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Topology TopologicalSpace Set Filter

namespace TopologyByExample.CdhLocallyCompact

variable {X : Type*} [TopologicalSpace X]

/-- The orbit of `p` under the homeomorphism group of `X`. -/
def orbit (p : X) : Set X := {x | ∃ h : X ≃ₜ X, h p = x}

/-- A point lies in its own orbit. -/
theorem mem_orbit_self (p : X) : p ∈ orbit p := ⟨Homeomorph.refl X, rfl⟩

/-- Homeomorphisms preserve orbits. -/
theorem map_mem_orbit (h : X ≃ₜ X) {p x : X} (hx : x ∈ orbit p) : h x ∈ orbit p := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g.trans h, rfl⟩

/-- A point lies in an orbit iff its image under a homeomorphism does. -/
theorem map_mem_orbit_iff (h : X ≃ₜ X) {p x : X} : h x ∈ orbit p ↔ x ∈ orbit p :=
  ⟨fun hx => by simpa using map_mem_orbit h.symm hx, map_mem_orbit h⟩

/-- Any two points of an orbit are related by a homeomorphism. -/
theorem exists_map_eq {p x y : X} (hx : x ∈ orbit p) (hy : y ∈ orbit p) :
    ∃ h : X ≃ₜ X, h x = y := by
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g.symm.trans g', by simp⟩

/-- Orbits that meet coincide: if `y` is in the orbits of `x` and `p`, then `x` is in the
orbit of `p`. -/
theorem mem_orbit_of_mem_orbit {p x y : X} (hy : y ∈ orbit x) (hyp : y ∈ orbit p) :
    x ∈ orbit p := by
  obtain ⟨g, rfl⟩ := hy
  exact (map_mem_orbit_iff g).1 hyp

/-- In a second-countable space every set has a countable subset whose closure contains it. -/
theorem exists_countable_subset_closure [SecondCountableTopology X] (S : Set X) :
    ∃ C ⊆ S, C.Countable ∧ S ⊆ closure C := by
  obtain ⟨T, hTc, hTd⟩ := exists_countable_dense S
  refine ⟨Subtype.val '' T, image_subset_iff.2 fun x _ => x.property, hTc.image _, fun x hx => ?_⟩
  have : (⟨x, hx⟩ : S) ∈ closure T := hTd.closure_eq ▸ mem_univ _
  exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, this, rfl⟩

variable [SecondCountableTopology X] [CountableDenseHomogeneousSpace X]

/-- In a second-countable CDH space, two countable subsets of an orbit, each with closure
containing the orbit, are matched by a homeomorphism. -/
theorem exists_homeomorph_image_eq {p : X} {A B : Set X} (hA : A ⊆ orbit p) (hB : B ⊆ orbit p)
    (hAc : A.Countable) (hBc : B.Countable) (hAd : orbit p ⊆ closure A)
    (hBd : orbit p ⊆ closure B) : ∃ h : X ≃ₜ X, h '' A = B := by
  obtain ⟨C, hCO, hCc, hCd⟩ := exists_countable_subset_closure (orbit p)ᶜ
  have hdense : ∀ S : Set X, orbit p ⊆ closure S → Dense (S ∪ C) := fun S hS x => by
    by_cases hx : x ∈ orbit p
    · exact closure_mono subset_union_left (hS hx)
    · exact closure_mono subset_union_right (hCd hx)
  obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out (A ∪ C) (B ∪ C) (hAc.union hCc)
    (hdense A hAd) (hBc.union hCc) (hdense B hBd)
  refine ⟨h, Subset.antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    have : h a ∈ B ∪ C := hh ▸ ⟨a, Or.inl ha, rfl⟩
    rcases this with hb | hc
    · exact hb
    · exact absurd ((map_mem_orbit_iff h).2 (hA ha)) (hCO hc)
  · have : y ∈ h '' (A ∪ C) := hh ▸ Or.inl hy
    obtain ⟨z, hz | hz, rfl⟩ := this
    · exact ⟨z, hz, rfl⟩
    · exact absurd ((map_mem_orbit_iff h).1 (hB hy)) (hCO hz)

/-- In a second-countable CDH space every orbit of the homeomorphism group is open. -/
theorem isOpen_orbit (p : X) : IsOpen (orbit p) := by
  have hne : (interior (orbit p)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, interior_eq_empty_iff_dense_compl] at hemp
    obtain ⟨D, hDO, hDc, hDd⟩ := exists_countable_subset_closure (orbit p)ᶜ
    have hD : Dense D := dense_closure.1 (hemp.mono hDd)
    obtain ⟨h, hh⟩ := CountableDenseHomogeneousSpace.out D (insert p D) hDc hD
      (hDc.insert p) (hD.mono (subset_insert _ _))
    have : p ∈ h '' D := hh ▸ mem_insert _ _
    obtain ⟨d, hd, hdp⟩ := this
    exact hDO hd ((map_mem_orbit_iff h).1 (hdp ▸ mem_orbit_self p))
  obtain ⟨q, hq⟩ := hne
  rw [isOpen_iff_mem_nhds]
  intro r hr
  obtain ⟨h, rfl⟩ := exists_map_eq (interior_subset hq) hr
  have hsub : h '' interior (orbit p) ⊆ orbit p := by
    rintro _ ⟨y, hy, rfl⟩
    exact map_mem_orbit h (interior_subset hy)
  exact mem_of_superset ((h.isOpenMap _ isOpen_interior).mem_nhds ⟨q, hq, rfl⟩) hsub

/-- In a second-countable CDH space every orbit of the homeomorphism group is closed. -/
theorem isClosed_orbit (p : X) : IsClosed (orbit p) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  exact mem_of_superset ((isOpen_orbit x).mem_nhds (mem_orbit_self x))
    fun y hy hyp => hx (mem_orbit_of_mem_orbit hy hyp)

variable [T2Space X] [SigmaCompactSpace X]

/-- In a σ-compact, second-countable Hausdorff CDH space, every orbit meets the interior of some
compact set. -/
theorem exists_isCompact_interior_inter_orbit (p : X) :
    ∃ K, IsCompact K ∧ (interior K ∩ orbit p).Nonempty := by
  by_contra H
  simp only [not_exists, not_and, not_nonempty_iff_eq_empty] at H
  set O := orbit p with hO
  have hOo : IsOpen O := isOpen_orbit p
  have hOc : IsClosed O := isClosed_orbit p
  have hsub : ∀ K U : Set X, IsCompact K → IsOpen U → U.Nonempty → U ⊆ O → ¬U ⊆ K := by
    intro K U hK hU ⟨u, hu⟩ hUO hUK
    exact (H K hK).subset (⟨interior_maximal hUK hU hu, hUO hu⟩ : u ∈ interior K ∩ O)
  -- No point of `O` is isolated.
  have hiso : ∀ x ∈ O, {x} ∉ 𝓝 x := fun x hx hn =>
    hsub {x} (interior {x}) isCompact_singleton isOpen_interior
      ⟨x, mem_interior_iff_mem_nhds.2 hn⟩ (interior_subset.trans (singleton_subset_iff.2 hx))
      interior_subset
  -- `O` is uncountable.
  have hunc : ¬O.Countable := by
    intro hc
    have hd : O ⊆ closure (O \ {p}) := by
      intro x hx
      rw [mem_closure_iff_nhds]
      intro U hU
      by_cases hxp : x = p
      · subst hxp
        by_contra hne
        refine hiso x hx (mem_of_superset (inter_mem hU (hOo.mem_nhds hx)) ?_)
        rintro y ⟨hyU, hyO⟩
        by_contra hyx
        exact hne ⟨y, hyU, hyO, hyx⟩
      · exact ⟨x, mem_of_mem_nhds hU, hx, hxp⟩
    obtain ⟨h, hh⟩ := exists_homeomorph_image_eq subset_rfl sdiff_subset hc
      (hc.mono sdiff_subset) subset_closure hd
    have hp : p ∈ h '' O := ⟨h.symm p, map_mem_orbit h.symm (mem_orbit_self p), by simp⟩
    rw [hh] at hp
    exact hp.2 rfl
  -- The compact covering of `O`.
  set K : ℕ → Set X := fun n => compactCovering X n ∩ O with hK
  have hKc : ∀ n, IsCompact (K n) := fun n => (isCompact_compactCovering X n).inter_right hOc
  have hKmono : ∀ {m n}, m ≤ n → K m ⊆ K n := fun h =>
    inter_subset_inter_left _ (compactCovering_subset X h)
  have hKU : O ⊆ ⋃ n, K n := fun x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (iUnion_compactCovering X ▸ mem_univ x)
    exact mem_iUnion.2 ⟨n, hn, hx⟩
  -- A countable set `D`, dense in `O`, meeting each `K n` in a finite set.
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  let S : Set (Set X) := {U ∈ b | U ⊆ O ∧ U.Nonempty}
  have hSne : S.Nonempty := by
    obtain ⟨U, hUb, hpU, hUO⟩ := hb.exists_subset_of_mem_open (mem_orbit_self p) hOo
    exact ⟨U, hUb, hUO, p, hpU⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Set X, S = range f :=
    (hbc.mono (sep_subset _ _)).exists_eq_range hSne
  have hfS : ∀ n, f n ∈ S := fun n => hf ▸ mem_range_self n
  have hx : ∀ n, ∃ x, x ∈ f n ∧ x ∉ K n := fun n => by
    obtain ⟨hb', hO', hne⟩ := hfS n
    by_contra! hall
    exact hsub (K n) (f n) (hKc n) (hb.isOpen hb') hne hO' hall
  choose x hxf hxK using hx
  set D := range x with hD
  have hDO : D ⊆ O := range_subset_iff.2 fun n => (hfS n).2.1 (hxf n)
  have hDc : D.Countable := countable_range x
  have hDd : O ⊆ closure D := by
    intro y hy
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨V, hVb, hyV, hVU⟩ := hb.mem_nhds_iff.1 (inter_mem hU (hOo.mem_nhds hy))
    have hVS : V ∈ S := ⟨hVb, hVU.trans inter_subset_right, y, hyV⟩
    rw [hf] at hVS
    obtain ⟨n, rfl⟩ := hVS
    exact ⟨x n, (hVU (hxf n)).1, n, rfl⟩
  have hDK : ∀ n, (D ∩ K n).Finite := fun n => by
    refine ((finite_lt_nat n).image x).subset ?_
    rintro _ ⟨⟨m, rfl⟩, hm⟩
    refine ⟨m, ?_, rfl⟩
    by_contra hmn
    exact hxK m (hKmono (not_lt.1 hmn) hm)
  -- `O \ D` is `F_σ`.
  have hG : IsGδ (O \ D)ᶜ := by
    have : (O \ D)ᶜ = ⋂ n, ((K n)ᶜ ∪ (D ∩ K n)) := by
      ext y
      simp only [mem_compl_iff, Set.mem_sdiff, mem_iInter, mem_union, mem_inter_iff, not_and,
        not_not]
      constructor
      · intro hy n
        by_cases hyK : y ∈ K n
        · exact Or.inr ⟨hy hyK.2, hyK⟩
        · exact Or.inl hyK
      · intro hy hyO
        obtain ⟨n, hn⟩ := mem_iUnion.1 (hKU hyO)
        rcases hy n with h | h
        · exact absurd hn h
        · exact h.1
    rw [this]
    exact IsGδ.iInter fun n => (hKc n).isClosed.isOpen_compl.isGδ.union (hDK n).isGδ
  -- A nonempty perfect compact set `P ⊆ O`.
  obtain ⟨m, hm⟩ : ∃ m, ¬(K m).Countable := by
    by_contra! hall
    exact hunc ((countable_iUnion hall).mono hKU)
  obtain ⟨P, hPperf, hPne, hPK⟩ :=
    exists_perfect_nonempty_of_isClosed_of_not_countable (hKc m).isClosed hm
  have hPO : P ⊆ O := hPK.trans inter_subset_right
  have : CompactSpace P :=
    isCompact_iff_compactSpace.1 ((hKc m).of_isClosed_subset hPperf.isClosed hPK)
  have : Nonempty P := hPne.to_subtype
  obtain ⟨T, hTc, hTd⟩ := exists_countable_dense P
  set E := Subtype.val '' T ∪ D with hE
  have hEO : E ⊆ O := union_subset (image_subset_iff.2 fun y _ => hPO y.property) hDO
  have hEc : E.Countable := (hTc.image _).union hDc
  have hEd : O ⊆ closure E := hDd.trans (closure_mono subset_union_right)
  -- A homeomorphism carries `D` onto `E`, so `O \ E` is `F_σ`.
  obtain ⟨h, hh⟩ := exists_homeomorph_image_eq hDO hEO hDc hEc hDd hEd
  have hG' : IsGδ (O \ E)ᶜ := by
    have hDE : ∀ y, h.symm y ∈ D ↔ y ∈ E := fun y => by
      rw [← hh]
      constructor
      · intro hd
        exact ⟨_, hd, h.apply_symm_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    have : (O \ E)ᶜ = h.symm ⁻¹' (O \ D)ᶜ := by
      ext y
      simp only [mem_compl_iff, mem_preimage, Set.mem_sdiff, hO, map_mem_orbit_iff, hDE]
    rw [this]
    exact hG.preimage h.symm.continuous
  -- Two disjoint dense `G_δ` subsets of the Baire space `P`.
  have hEP : (Subtype.val ⁻¹' E : Set P).Countable := hEc.preimage Subtype.val_injective
  have hG1 : IsGδ (Subtype.val ⁻¹' (O \ E)ᶜ : Set P) := hG'.preimage continuous_subtypeVal
  have hG1d : Dense (Subtype.val ⁻¹' (O \ E)ᶜ : Set P) :=
    hTd.mono fun y hy hyOE => hyOE.2 (Or.inl ⟨y, hy, rfl⟩)
  have hG2d : Dense (Subtype.val ⁻¹' E : Set P)ᶜ := by
    have : (Subtype.val ⁻¹' E : Set P)ᶜ = ⋂ e ∈ (Subtype.val ⁻¹' E : Set P), ({e}ᶜ : Set P) := by
      ext y
      simp only [mem_compl_iff, mem_preimage, mem_iInter, mem_singleton_iff]
      exact ⟨fun hy e he hye => hy (hye ▸ he), fun hy hyE => hy y hyE rfl⟩
    rw [this]
    refine dense_biInter_of_isOpen (fun e _ => isOpen_compl_singleton) hEP fun e _ => ?_
    rw [dense_compl_singleton_iff_not_open]
    intro ho
    obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 ho
    have heU : (e : X) ∈ U := by
      have : e ∈ Subtype.val ⁻¹' U := hUe ▸ rfl
      exact this
    obtain ⟨z, ⟨hzU, hzP⟩, hze⟩ :=
      preperfect_iff_nhds.1 hPperf.preperfect e e.property U (hU.mem_nhds heU)
    have : (⟨z, hzP⟩ : P) ∈ Subtype.val ⁻¹' U := hzU
    rw [hUe] at this
    exact hze (congrArg Subtype.val this)
  obtain ⟨y, hy1, hy2⟩ := (Dense.inter_of_Gδ hG1 hEP.isGδ_compl hG1d hG2d).nonempty
  exact hy1 ⟨hPO y.property, hy2⟩

/-- Every σ-compact, second-countable Hausdorff countable dense homogeneous space is locally
compact. -/
theorem locallyCompactSpace : LocallyCompactSpace X := by
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨K, hK, q, hqK, hqO⟩ := exists_isCompact_interior_inter_orbit x
    obtain ⟨h, rfl⟩ := hqO
    exact ⟨h ⁻¹' K, h.isCompact_preimage.2 hK,
      h.continuous.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hqK)⟩⟩
  infer_instance

end TopologyByExample.CdhLocallyCompact
