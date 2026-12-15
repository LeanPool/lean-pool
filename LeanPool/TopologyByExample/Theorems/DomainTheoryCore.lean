/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.DomainTheoryProperties
public import LeanPool.TopologyByExample.Theorems.UniqueSequentialLimits

/-!
# Core ZFC implications for non-Hausdorff topology and domain theory

This file proves the core ZFC implication and collapse theorems relating the twenty-three
properties of the non-Hausdorff topology and domain theory study under ambient $T_0$:

* Separation and sobriety ladders (`t2 → sober`, `kc → well-filtered`, `kc → coherent`,
  `t1 → t-d`, `t1 → d-space`, `sober → well-filtered`, `well-filtered → d-space`).
* Order and local-compactness ladders (`alexandrov → b-space`, `alexandrov ∧ t0 → t-d`,
  `b-space → c-space`, `b-space → prespectral`, `c-space → locally-compact`,
  `locally-compact → core-compact`).
* Collapse theorems (`well-filtered ∧ locally-compact ∧ t0 → sober`, Hofmann–Lawson
  `sober ∧ core-compact → locally-compact`, continuous dcpo `c-space ∧ d-space → sober ∧ scott`,
  Erné's `t-d ∧ c-space ∧ t0 → alexandrov`, `t-d ∧ scott ∧ t0 → alexandrov`,
  Stone/Hausdorff collapse `t1 ∧ well-filtered ∧ coherent ∧ locally-compact → t2`,
  `kc ∧ prespectral → zero-dimensional`, `zero-dimensional ∧ locally-compact → prespectral`).
* Noetherian, Baire, finite, and countability theorems (`noetherian → coherent`,
  `noetherian ∧ c-space ∧ t0 → b-space`, `noetherian ∧ kc → finite`,
  `noetherian ∧ alexandrov ∧ d-space → finite`, `locally-compact ∧ well-filtered → baire`,
  `finite ∧ t0 → sober ∧ scott`, `countable ∧ c-space → second-countable`,
  `noetherian ∧ second-countable ∧ t0 → countable`,
  `countable ∧ locally-compact ∧ t2 → second-countable ∧ zero-dimensional`,
  `countable ∧ t1 ∧ noetherian ∧ baire → finite`).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u

section SeparationSobriety

variable {X : Type u} [TopologicalSpace X]

/-- Every Hausdorff space is sober. -/
theorem soberSpace_of_t2Space [T2Space X] : SoberSpace X where
  toQuasiSober := inferInstance
  toT0Space := inferInstance

/-- Every KC space (compact subsets are closed) is well-filtered. -/
theorem wellFilteredSpace_of_kcSpace [KCSpace X] : WellFilteredSpace X where
  exists_subset_of_sInter_subset := fun 𝒦 ⟨K₀, hK₀⟩ hdir h𝒦 U hU hsub ↦ by
    by_contra h
    push Not at h
    have hne : ∀ K ∈ 𝒦, (K ∩ Uᶜ).Nonempty := fun K hK ↦ by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact h K hK (sdiff_eq_empty.1 hempty)
    have hK₀_comp : IsCompact K₀ := (h𝒦 K₀ hK₀).1
    have hclosed : ∀ K : 𝒦, IsClosed (K.val ∩ Uᶜ) := fun K ↦
      (KCSpace.isClosed_of_isCompact K.val (h𝒦 K.val K.property).1).inter hU.isClosed_compl
    have hfip : ∀ t : Finset 𝒦, (K₀ ∩ ⋂ K ∈ t, (K.val ∩ Uᶜ)).Nonempty := by
      intro t
      have hfin_bound : ∀ s : Finset 𝒦, ∃ M ∈ 𝒦, M ⊆ K₀ ∧ ∀ K ∈ s, M ⊆ K.val := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨K₀, hK₀, subset_rfl, by simp⟩
        | @insert a s _ ih =>
          obtain ⟨M, hM, hMK₀, hMs⟩ := ih
          obtain ⟨M', hM', hM'M, hM'a⟩ := hdir M hM a.val a.property
          refine ⟨M', hM', hM'M.trans hMK₀, fun K hK ↦ ?_⟩
          rcases Finset.mem_insert.1 hK with rfl | hKs
          · exact hM'a
          · exact hM'M.trans (hMs K hKs)
      obtain ⟨M, hM, hMK₀, hMt⟩ := hfin_bound t
      obtain ⟨x, hxM, hxU⟩ := hne M hM
      refine ⟨x, hMK₀ hxM, mem_iInter₂.2 fun K hK ↦ ⟨hMt K hK hxM, hxU⟩⟩
    obtain ⟨x, _, hxInter⟩ := hK₀_comp.inter_iInter_nonempty (fun K : 𝒦 ↦ K.val ∩ Uᶜ) hclosed hfip
    have hxU : x ∉ U := (mem_iInter.1 hxInter ⟨K₀, hK₀⟩).2
    have hxK : x ∈ ⋂₀ 𝒦 := fun K hK ↦ (mem_iInter.1 hxInter ⟨K, hK⟩).1
    exact hxU (hsub hxK)

/-- Every KC space is coherent. -/
theorem coherentSpace_of_kcSpace [KCSpace X] : CoherentSpace X where
  isCompact_inter _ K₂ hK₁ _ hK₂ _ :=
    hK₁.inter_right (KCSpace.isClosed_of_isCompact K₂ hK₂)

/-- Every $T_D$ space is $T_0$. -/
theorem t0Space_of_tdSpace [TDSpace X] : T0Space X := by
  refine (t0Space_iff_inseparable X).2 fun x y hxy ↦ ?_
  obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton x
  have hxUF : x ∈ U ∩ F := hEq.symm ▸ mem_singleton x
  have hyx : SpecLE y x := specLE_iff_specializes.2 hxy.specializes
  have hxy' : SpecLE x y := specLE_iff_specializes.2 hxy.symm.specializes
  have hyU : y ∈ U := specLE_iff_forall_isOpen.1 hxy' U hU hxUF.1
  have hyF : y ∈ F := closure_minimal (singleton_subset_iff.2 hxUF.2) hF hyx
  exact (mem_singleton_iff.1 (hEq ▸ ⟨hyU, hyF⟩)).symm

/-- Every $d$-space is $T_0$. -/
theorem t0Space_of_dSpace [DSpace X] : T0Space X := DSpace.t0

/-- Every $T_1$ space is $T_D$. -/
theorem tdSpace_of_t1Space [T1Space X] : TDSpace X where
  isLocallyClosed_singleton x := (isClosed_singleton (x := x)).isLocallyClosed

/-- Every $T_1$ space is a $d$-space. -/
theorem dSpace_of_t1Space [T1Space X] : DSpace X where
  t0 := inferInstance
  exists_lub_and_mem_closure := fun D ⟨x, hx⟩ hdir ↦ by
    have hD : D = {x} := by
      ext y
      constructor
      · intro hy
        obtain ⟨z, _, hxz, hyz⟩ := hdir x hx y hy
        have h1 : x = z := by simpa [SpecLE] using hxz
        have h2 : y = z := by simpa [SpecLE] using hyz
        exact h2.trans h1.symm
      · rintro rfl
        exact hx
    refine ⟨x, ⟨fun d hd ↦ ?_, fun u hu ↦ hu x hx⟩, subset_closure hx⟩
    rw [hD] at hd
    rw [mem_singleton_iff.1 hd]
    exact specLE_refl x

/-- Rudin/Zorn minimality lemma: if `𝒦` is a nonempty filtered family of compact saturated sets
and `F` is a closed set meeting every `K ∈ 𝒦`, then there exists a minimal closed subset `A ⊆ F`
meeting every `K ∈ 𝒦`, and `A` is irreducible. -/
theorem exists_irreducible_closed_inter_nonempty
    {𝒦 : Set (Set X)} (h𝒦ne : 𝒦.Nonempty) (h𝒦dir : DirectedOn (· ⊇ ·) 𝒦)
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K)
    {F : Set X} (hF : IsClosed F) (hmeet : ∀ K ∈ 𝒦, (K ∩ F).Nonempty) :
    ∃ A : Set X, A ⊆ F ∧ IsClosed A ∧ IsIrreducible A ∧ ∀ K ∈ 𝒦, (K ∩ A).Nonempty := by
  let P : Set (Set X) := {A : Set X | A ⊆ F ∧ IsClosed A ∧ ∀ K ∈ 𝒦, (K ∩ A).Nonempty}
  have hFP : F ∈ P := ⟨subset_rfl, hF, hmeet⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊇ ·) c → ∃ lb ∈ P, ∀ A ∈ c, lb ⊆ A := by
    intro c hc hch
    by_cases hcne : c.Nonempty
    · refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun A hA ↦ (hc hA).2.1, fun K hK ↦ ?_⟩,
        fun A hA ↦ sInter_subset_of_mem hA⟩
      · obtain ⟨A₀, hA₀⟩ := hcne
        exact (sInter_subset_of_mem hA₀).trans (hc hA₀).1
      · have hKcomp : IsCompact K := (h𝒦 K hK).1
        have hfip : ∀ t : Finset c, (K ∩ ⋂ A ∈ t, A.val).Nonempty := by
          intro t
          by_cases ht : t.Nonempty
          · have hmin : ∀ s : Finset c, s.Nonempty → ∃ A ∈ s, ∀ B ∈ s, A.val ⊆ B.val := by
              intro s
              induction s using Finset.induction_on with
              | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
              | @insert a s _ ih =>
                intro _
                by_cases hs : s.Nonempty
                · obtain ⟨m, hms, hmle⟩ := ih hs
                  rcases hch.total a.property m.property with ham | hma
                  · refine ⟨m, Finset.mem_insert_of_mem hms, fun b hb ↦ ?_⟩
                    rcases Finset.mem_insert.1 hb with rfl | hbs
                    · exact ham
                    · exact hmle b hbs
                  · refine ⟨a, Finset.mem_insert_self a s, fun b hb ↦ ?_⟩
                    rcases Finset.mem_insert.1 hb with rfl | hbs
                    · exact subset_rfl
                    · exact hma.trans (hmle b hbs)
                · rw [Finset.not_nonempty_iff_eq_empty] at hs
                  subst hs
                  exact ⟨a, Finset.mem_singleton_self a, fun b hb ↦
                    (Finset.mem_singleton.1 hb) ▸ subset_rfl⟩
            obtain ⟨A_min, _, hAmin_le⟩ := hmin t ht
            obtain ⟨x, hxK, hxA⟩ := (hc A_min.property).2.2 K hK
            exact ⟨x, hxK, mem_iInter₂.2 fun B hB ↦ hAmin_le B hB hxA⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at ht
            obtain ⟨A₀, hA₀⟩ := hcne
            obtain ⟨x, hxK, _⟩ := (hc hA₀).2.2 K hK
            exact ⟨x, hxK, by simp [ht]⟩
        obtain ⟨x, hxK, hxInter⟩ :=
          hKcomp.inter_iInter_nonempty (fun A : c ↦ A.val) (fun A ↦ (hc A.property).2.1) hfip
        exact ⟨x, hxK, fun A hA ↦ mem_iInter.1 hxInter ⟨A, hA⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hcne
      exact ⟨F, hFP, by simp [hcne]⟩
  obtain ⟨A, _, hAmin⟩ := zorn_superset_nonempty P (fun c hc hch _ ↦ hchain c hc hch.symm) F hFP
  have hAP : A ∈ P := hAmin.prop
  refine ⟨A, hAP.1, hAP.2.1, ⟨?_, ?_⟩, hAP.2.2⟩
  · obtain ⟨K₀, hK₀⟩ := h𝒦ne
    obtain ⟨x, _, hxA⟩ := hAP.2.2 K₀ hK₀
    exact ⟨x, hxA⟩
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ hZ₁ hZ₂ hcov
    by_contra h
    push Not at h
    have h1 : A ∩ Z₁ ∉ P := fun hmem ↦ by
      have hEq : A ∩ Z₁ = A := (hAmin.eq_of_ge hmem inter_subset_left).symm
      exact h.1 (hEq ▸ inter_subset_right)
    have h2 : A ∩ Z₂ ∉ P := fun hmem ↦ by
      have hEq : A ∩ Z₂ = A := (hAmin.eq_of_ge hmem inter_subset_left).symm
      exact h.2 (hEq ▸ inter_subset_right)
    have hK1 : ∃ K₁ ∈ 𝒦, ¬ (K₁ ∩ (A ∩ Z₁)).Nonempty := by
      by_contra hall
      push Not at hall
      exact h1 ⟨inter_subset_left.trans hAP.1, hAP.2.1.inter hZ₁, hall⟩
    have hK2 : ∃ K₂ ∈ 𝒦, ¬ (K₂ ∩ (A ∩ Z₂)).Nonempty := by
      by_contra hall
      push Not at hall
      exact h2 ⟨inter_subset_left.trans hAP.1, hAP.2.1.inter hZ₂, hall⟩
    obtain ⟨K₁, hK₁, hne1⟩ := hK1
    obtain ⟨K₂, hK₂, hne2⟩ := hK2
    obtain ⟨K₃, hK₃, h31, h32⟩ := h𝒦dir K₁ hK₁ K₂ hK₂
    obtain ⟨x, hxK₃, hxA⟩ := hAP.2.2 K₃ hK₃
    rcases hcov hxA with hxZ₁ | hxZ₂
    · exact hne1 ⟨x, h31 hxK₃, hxA, hxZ₁⟩
    · exact hne2 ⟨x, h32 hxK₃, hxA, hxZ₂⟩

/-- Every sober space is well-filtered. -/
theorem wellFilteredSpace_of_soberSpace [SoberSpace X] : WellFilteredSpace X where
  exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦 U hU hsub := by
    by_contra h
    push Not at h
    have hmeet : ∀ K ∈ 𝒦, (K ∩ Uᶜ).Nonempty := fun K hK ↦ by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact h K hK (sdiff_eq_empty.1 hempty)
    obtain ⟨A, hAU, hAcl, hAirr, hAmeet⟩ :=
      exists_irreducible_closed_inter_nonempty h𝒦ne h𝒦dir h𝒦 hU.isClosed_compl hmeet
    obtain ⟨x, hxgen⟩ := QuasiSober.sober hAirr hAcl
    have hxU : x ∉ U := hAU hxgen.mem
    have hxInter : x ∈ ⋂₀ 𝒦 := fun K hK ↦ by
      obtain ⟨y, hyK, hyA⟩ := hAmeet K hK
      have hyx : SpecLE y x := by
        rw [SpecLE, hxgen.def]
        exact hyA
      exact isSaturated_iff_forall_specLE.1 (h𝒦 K hK).2 y hyK x hyx
    exact hxU (hsub hxInter)

/-- Every well-filtered $T_0$ space is a $d$-space. -/
theorem dSpace_of_wellFilteredSpace [T0Space X] [WellFilteredSpace X] : DSpace X where
  t0 := inferInstance
  exists_lub_and_mem_closure D hDne hDdir := by
    let 𝒦 : Set (Set X) := (fun d : X ↦ saturation ({d} : Set X)) '' D
    have h𝒦ne : 𝒦.Nonempty := hDne.image _
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      refine ⟨saturation ({c} : Set X), ⟨c, hc, rfl⟩, ?_, ?_⟩
      · intro z hz
        simp only [saturation_singleton_eq, mem_ofPred_eq] at hz ⊢
        exact hac.trans hz
      · intro z hz
        simp only [saturation_singleton_eq, mem_ofPred_eq] at hz ⊢
        exact hbc.trans hz
    have h𝒦prop : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K := by
      rintro _ ⟨d, _, rfl⟩
      exact ⟨isCompact_saturation_singleton d, isSaturated_saturation {d}⟩
    have hnot : ¬ (⋂₀ 𝒦 ⊆ (closure D)ᶜ) := by
      intro hsub
      obtain ⟨_, ⟨d, hd, rfl⟩, hdsub⟩ :=
        WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦prop (closure D)ᶜ
          isClosed_closure.isOpen_compl hsub
      exact hdsub (mem_saturation_singleton d) (subset_closure hd)
    rw [not_subset] at hnot
    obtain ⟨s, hsInter, hscl⟩ := hnot
    rw [mem_compl_iff, not_not] at hscl
    refine ⟨s, ⟨fun d hd ↦ ?_, fun u hu ↦ ?_⟩, hscl⟩
    · have hsmem := hsInter (saturation ({d} : Set X)) ⟨d, hd, rfl⟩
      simpa [saturation_singleton_eq] using hsmem
    · have hsub : D ⊆ closure ({u} : Set X) := fun d hd ↦ hu d hd
      exact closure_minimal hsub isClosed_closure hscl

end SeparationSobriety

/-! ### Order and local-compactness ladders -/

section OrderLocalCompact

variable {X : Type u} [TopologicalSpace X]

/-- Every Alexandrov space is a $B$-space. -/
theorem bSpace_of_alexandrovDiscrete [AlexandrovDiscrete X] : BSpace X where
  exists_open_saturation _ _ x hx :=
    ⟨x, hx, isOpen_sInter fun _ hW ↦ hW.1, mem_saturation_singleton x⟩

/-- Every $T_0$ Alexandrov space is $T_D$. -/
theorem tdSpace_of_alexandrovDiscrete [T0Space X] [AlexandrovDiscrete X] : TDSpace X where
  isLocallyClosed_singleton x := by
    have hopen : IsOpen (saturation ({x} : Set X)) := isOpen_sInter fun _ hW ↦ hW.1
    have hEq : ({x} : Set X) = saturation ({x} : Set X) ∩ closure ({x} : Set X) := by
      ext y
      simp only [mem_singleton_iff, mem_inter_iff, saturation_singleton_eq, mem_ofPred_eq]
      exact ⟨fun h ↦ h ▸ ⟨specLE_refl y, subset_closure rfl⟩,
        fun ⟨hxy, hyx⟩ ↦ SpecLE.antisymm (show SpecLE y x from hyx) hxy⟩
    rw [hEq]
    exact hopen.isLocallyClosed.inter isClosed_closure.isLocallyClosed

/-- Every $B$-space is a $C$-space. -/
theorem cSpace_of_bSpace [BSpace X] : CSpace X where
  exists_mem_interior_saturation U hU x hx := by
    obtain ⟨y, hyU, hopen, hxy⟩ := BSpace.exists_open_saturation U hU x hx
    exact ⟨y, hyU, hopen.interior_eq.symm ▸ hxy⟩

/-- Every $B$-space has a basis of compact open sets (`PrespectralSpace`). -/
theorem prespectralSpace_of_bSpace [BSpace X] : PrespectralSpace X where
  isTopologicalBasis := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_
    obtain ⟨y, hyU, hopen, hxy⟩ := BSpace.exists_open_saturation U hU x hx
    refine ⟨saturation ({y} : Set X), ⟨hopen, isCompact_saturation_singleton y⟩, hxy, ?_⟩
    intro z hz
    have hyz : SpecLE y z := by simpa [saturation_singleton_eq] using hz
    exact specLE_iff_forall_isOpen.1 hyz U hU hyU

/-- Every $C$-space is locally compact. -/
theorem locallyCompactSpace_of_cSpace [CSpace X] : LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    obtain ⟨y, hyU, hxint⟩ := CSpace.exists_mem_interior_saturation U hU x hxU
    refine ⟨saturation ({y} : Set X), mem_interior_iff_mem_nhds.1 hxint, ?_,
      isCompact_saturation_singleton y⟩
    intro z hz
    have hyz : SpecLE y z := by simpa [saturation_singleton_eq] using hz
    exact hUn (specLE_iff_forall_isOpen.1 hyz U hU hyU)

/-- Every locally compact space is core-compact. -/
theorem coreCompactSpace_of_locallyCompactSpace [LocallyCompactSpace X] : CoreCompactSpace X where
  exists_wayBelowOpen U hU x hx := by
    obtain ⟨K, hKnhds, hKU, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds x U (hU.mem_nhds hx)
    obtain ⟨V, hVK, hV, hxV⟩ := mem_nhds_iff.1 hKnhds
    refine ⟨V, hV, hxV, hVK.trans hKU, fun 𝒰 h𝒰 hcov ↦ ?_⟩
    have hKcov : K ⊆ ⋃ W ∈ 𝒰, W := by
      simpa [sUnion_eq_biUnion] using hKU.trans hcov
    obtain ⟨ℱ, hℱsub, hℱfin, hKsub⟩ :=
      hKcomp.elim_finite_subcover_image (fun W hW ↦ h𝒰 W hW) hKcov
    refine ⟨ℱ, hℱsub, hℱfin, ?_⟩
    simpa [sUnion_eq_biUnion] using hVK.trans hKsub

end OrderLocalCompact

/-! ### Collapse theorems and Hofmann–Lawson -/

section CollapseTheorems

variable {X : Type u} [TopologicalSpace X]

/-- Every locally compact well-filtered $T_0$ space is sober. -/
theorem soberSpace_of_wellFiltered_of_locallyCompact [T0Space X] [WellFilteredSpace X]
    [LocallyCompactSpace X] : SoberSpace X where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    let 𝒦 : Set (Set X) :=
      {K : Set X | IsCompact K ∧ IsSaturated K ∧ (interior K ∩ F).Nonempty}
    have h𝒦ne : 𝒦.Nonempty := by
      obtain ⟨p, hpF⟩ := hFirr.nonempty
      obtain ⟨K, hKnhds, _, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds p univ Filter.univ_mem
      refine ⟨saturation K, IsCompact.saturation hKcomp, isSaturated_saturation K, p,
        interior_mono (subset_saturation K) (mem_interior_iff_mem_nhds.2 hKnhds), hpF⟩
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      intro K₁ hK₁ K₂ hK₂
      have hinter : (interior K₁ ∩ interior K₂ ∩ F).Nonempty := by
        have h := hFirr.isPreirreducible (interior K₁) (interior K₂) isOpen_interior isOpen_interior
          (by simpa [inter_comm] using hK₁.2.2) (by simpa [inter_comm] using hK₂.2.2)
        obtain ⟨p, hpF, hp1, hp2⟩ := h
        exact ⟨p, ⟨hp1, hp2⟩, hpF⟩
      obtain ⟨p, ⟨hp1, hp2⟩, hpF⟩ := hinter
      have hopen : IsOpen (interior K₁ ∩ interior K₂) := isOpen_interior.inter isOpen_interior
      obtain ⟨C, hCnhds, hCsub, hCcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds p _ (hopen.mem_nhds ⟨hp1, hp2⟩)
      have hsat_sub : saturation C ⊆ interior K₁ ∩ interior K₂ := by
        rw [← IsOpen.isSaturated hopen]
        exact fun z hz U ⟨hU, hsub⟩ ↦ hz U ⟨hU, hCsub.trans hsub⟩
      refine ⟨saturation C, ⟨IsCompact.saturation hCcomp, isSaturated_saturation C, p,
        interior_mono (subset_saturation C) (mem_interior_iff_mem_nhds.2 hCnhds), hpF⟩,
        hsat_sub.trans (inter_subset_left.trans interior_subset),
        hsat_sub.trans (inter_subset_right.trans interior_subset)⟩
    have hnot : ¬ (⋂₀ 𝒦 ⊆ Fᶜ) := by
      intro hsub
      obtain ⟨K, hK, hKF⟩ :=
        WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir
          (fun K hK ↦ ⟨hK.1, hK.2.1⟩) Fᶜ hFcl.isOpen_compl hsub
      obtain ⟨p, hpint, hpF⟩ := hK.2.2
      exact hKF (interior_subset hpint) hpF
    rw [not_subset] at hnot
    obtain ⟨x, hxInter, hxF⟩ := hnot
    rw [mem_compl_iff, not_not] at hxF
    refine ⟨x, subset_antisymm (closure_minimal (singleton_subset_iff.2 hxF) hFcl) ?_⟩
    intro y hyF
    rw [mem_closure_iff]
    intro U hU hyU
    obtain ⟨C, hCnhds, hCU, hCcomp⟩ := LocallyCompactSpace.local_compact_nhds y U (hU.mem_nhds hyU)
    have hsat_sub : saturation C ⊆ U := by
      rw [← IsOpen.isSaturated hU]
      exact fun z hz W ⟨hW, hUW⟩ ↦ hz W ⟨hW, hCU.trans hUW⟩
    have hKmem : saturation C ∈ 𝒦 :=
      ⟨IsCompact.saturation hCcomp, isSaturated_saturation C, y,
        interior_mono (subset_saturation C) (mem_interior_iff_mem_nhds.2 hCnhds), hyF⟩
    exact ⟨x, hsat_sub (hxInter _ hKmem), rfl⟩

/-- Way-below open relation is transitive / monotone in both arguments. -/
theorem WayBelowOpen.mono {V' V U U' : Set X} (hV : V' ⊆ V) (h : WayBelowOpen V U) (hU : U ⊆ U') :
    WayBelowOpen V' U' :=
  ⟨hV.trans (h.1.trans hU), fun 𝒰 h𝒰 hcov ↦ by
    obtain ⟨ℱ, hℱsub, hℱfin, hVcov⟩ := h.2 𝒰 h𝒰 (hU.trans hcov)
    exact ⟨ℱ, hℱsub, hℱfin, hV.trans hVcov⟩⟩

/-- Finite unions preserve the way-below open relation. -/
theorem wayBelowOpen_biUnion {ι : Type*} {s : Finset ι} {V U : ι → Set X}
    (h : ∀ i ∈ s, WayBelowOpen (V i) (U i)) :
    WayBelowOpen (⋃ i ∈ s, V i) (⋃ i ∈ s, U i) := by
  classical
  refine ⟨biUnion_mono Subset.rfl fun i hi ↦ (h i hi).1, fun 𝒰 h𝒰 hcov ↦ ?_⟩
  have hstep : ∀ i ∈ s, ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ V i ⊆ ⋃₀ ℱ := fun i hi ↦
    (h i hi).2 𝒰 h𝒰 ((subset_biUnion_of_mem hi).trans hcov)
  choose ℱ hℱsub hℱfin hVcov using hstep
  refine ⟨⋃ i : s, ℱ i.val i.property, ?_, finite_iUnion fun i ↦ hℱfin i.val i.property, ?_⟩
  · intro W hW
    obtain ⟨i, hi⟩ := mem_iUnion.1 hW
    exact hℱsub i.val i.property hi
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
    obtain ⟨W, hW, hxW⟩ := mem_sUnion.1 (hVcov i hi hxi)
    exact mem_sUnion.2 ⟨W, mem_iUnion.2 ⟨⟨i, hi⟩, hW⟩, hxW⟩

/-- Interpolation of `WayBelowOpen` in a core-compact space. -/
theorem CoreCompactSpace.interpolate [CoreCompactSpace X] {V U : Set X}
    (hU : IsOpen U) (hVU : WayBelowOpen V U) :
    ∃ W : Set X, IsOpen W ∧ WayBelowOpen V W ∧ WayBelowOpen W U := by
  let 𝒰 : Set (Set X) :=
    {A : Set X | IsOpen A ∧ ∃ B : Set X, IsOpen B ∧ WayBelowOpen A B ∧ WayBelowOpen B U}
  have h𝒰open : ∀ A ∈ 𝒰, IsOpen A := fun _ hA ↦ hA.1
  have hcov : U ⊆ ⋃₀ 𝒰 := by
    intro y hyU
    obtain ⟨B, hB, hyB, hBU⟩ := CoreCompactSpace.exists_wayBelowOpen U hU y hyU
    obtain ⟨A, hA, hyA, hAB⟩ := CoreCompactSpace.exists_wayBelowOpen B hB y hyB
    exact mem_sUnion.2 ⟨A, ⟨hA, B, hB, hAB, hBU⟩, hyA⟩
  obtain ⟨ℱ, hℱsub, hℱfin, hVcov⟩ := hVU.2 𝒰 h𝒰open hcov
  have hchoose : ∀ A : ℱ, ∃ B : Set X, IsOpen B ∧ WayBelowOpen A.val B ∧ WayBelowOpen B U :=
    fun A ↦ (hℱsub A.property).2
  choose B hBopen hAB hBU using hchoose
  let s : Finset ℱ := hℱfin.toFinset.attach.image fun x ↦ ⟨x.val, hℱfin.mem_toFinset.1 x.property⟩
  let W : Set X := ⋃ A ∈ s, B A
  have hWopen : IsOpen W := isOpen_biUnion fun A _ ↦ hBopen A
  have hVW : WayBelowOpen V W := by
    have h1 := wayBelowOpen_biUnion (s := s) (V := fun A : ℱ ↦ A.val) (U := B) (fun A _ ↦ hAB A)
    refine h1.mono ?_ subset_rfl
    intro x hxV
    obtain ⟨A, hAℱ, hxA⟩ := mem_sUnion.1 (hVcov hxV)
    refine mem_iUnion₂.2 ⟨⟨A, hAℱ⟩, ?_, hxA⟩
    exact Finset.mem_image.2 ⟨⟨A, hℱfin.mem_toFinset.2 hAℱ⟩, Finset.mem_attach _ _, rfl⟩
  have hWU : WayBelowOpen W U := by
    have h2 := wayBelowOpen_biUnion (s := s) (V := B) (U := fun _ : ℱ ↦ U) (fun A _ ↦ hBU A)
    exact h2.mono subset_rfl (iUnion₂_subset fun _ _ ↦ subset_rfl)
  exact ⟨W, hWopen, hVW, hWU⟩

/-- Hofmann–Mislove core lemma: in a sober space, the intersection of any Scott-open filter of
open sets is compact (and saturated), and every open superset of the intersection belongs to the
filter. -/
theorem hofmannMislove_sInter_compact_and_mem [SoberSpace X]
    {ℱ : Set (Set X)} (hℱopen : ∀ U ∈ ℱ, IsOpen U) (hℱne : ℱ.Nonempty)
    (hℱup : ∀ U ∈ ℱ, ∀ V : Set X, IsOpen V → U ⊆ V → V ∈ ℱ)
    (hℱinter : ∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∩ V ∈ ℱ)
    (hℱscott : ∀ 𝒟 : Set (Set X), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 →
      (∀ D ∈ 𝒟, IsOpen D) → ⋃₀ 𝒟 ∈ ℱ → ∃ D ∈ 𝒟, D ∈ ℱ) :
    IsCompact (⋂₀ ℱ) ∧ IsSaturated (⋂₀ ℱ) ∧
      ∀ U : Set X, IsOpen U → ⋂₀ ℱ ⊆ U → U ∈ ℱ := by
  have hsat : IsSaturated (⋂₀ ℱ) := isSaturated_sInter fun U hU ↦ IsOpen.isSaturated (hℱopen U hU)
  have hmem : ∀ U : Set X, IsOpen U → ⋂₀ ℱ ⊆ U → U ∈ ℱ := by
    intro U hU hsub
    by_contra hUℱ
    let P : Set (Set X) := {W : Set X | IsOpen W ∧ U ⊆ W ∧ W ∉ ℱ}
    have hUP : U ∈ P := ⟨hU, subset_rfl, hUℱ⟩
    have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ W ∈ c, W ⊆ ub := by
      intro c hc hch
      by_cases hcne : c.Nonempty
      · refine ⟨⋃₀ c, ⟨isOpen_sUnion fun W hW ↦ (hc hW).1, ?_, ?_⟩,
          fun W hW ↦ subset_sUnion_of_mem hW⟩
        · obtain ⟨W₀, hW₀⟩ := hcne
          exact (hc hW₀).2.1.trans (subset_sUnion_of_mem hW₀)
        · intro hmemℱ
          obtain ⟨W, hWc, hWℱ⟩ := hℱscott c hcne hch.directedOn (fun W hW ↦ (hc hW).1) hmemℱ
          exact (hc hWc).2.2 hWℱ
      · rw [Set.not_nonempty_iff_eq_empty] at hcne
        exact ⟨U, hUP, by simp [hcne]⟩
    obtain ⟨M, _, hMmax⟩ := zorn_subset_nonempty P (fun c hc hch _ ↦ hchain c hc hch) U hUP
    have hMP : M ∈ P := hMmax.prop
    have hM_ne : Mᶜ.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      obtain ⟨U₀, hU₀⟩ := hℱne
      exact hMP.2.2 (hempty ▸ hℱup U₀ hU₀ univ isOpen_univ (subset_univ _))
    have hMirr : IsIrreducible Mᶜ := by
      refine ⟨hM_ne, ?_⟩
      rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro Z₁ Z₂ hZ₁ hZ₂ hcov
      by_contra h
      push Not at h
      have hW1_strict : M ⊂ M ∪ Z₁ᶜ := by
        refine ssubset_iff_subset_ne.2 ⟨subset_union_left, fun hEq ↦ h.1 ?_⟩
        intro x hxM
        by_contra hxZ₁
        have : x ∈ M ∪ Z₁ᶜ := Or.inr hxZ₁
        rw [← hEq] at this
        exact hxM this
      have hW2_strict : M ⊂ M ∪ Z₂ᶜ := by
        refine ssubset_iff_subset_ne.2 ⟨subset_union_left, fun hEq ↦ h.2 ?_⟩
        intro x hxM
        by_contra hxZ₂
        have : x ∈ M ∪ Z₂ᶜ := Or.inr hxZ₂
        rw [← hEq] at this
        exact hxM this
      have hW1ℱ : M ∪ Z₁ᶜ ∈ ℱ := by
        by_contra hnot
        have hmem : M ∪ Z₁ᶜ ∈ P :=
          ⟨hMP.1.union hZ₁.isOpen_compl, hMP.2.1.trans subset_union_left, hnot⟩
        exact hW1_strict.ne (hMmax.eq_of_le hmem subset_union_left)
      have hW2ℱ : M ∪ Z₂ᶜ ∈ ℱ := by
        by_contra hnot
        have hmem : M ∪ Z₂ᶜ ∈ P :=
          ⟨hMP.1.union hZ₂.isOpen_compl, hMP.2.1.trans subset_union_left, hnot⟩
        exact hW2_strict.ne (hMmax.eq_of_le hmem subset_union_left)
      have hInt : (M ∪ Z₁ᶜ) ∩ (M ∪ Z₂ᶜ) ⊆ M := by
        intro x ⟨h1, h2⟩
        by_contra hxM
        have hx1 : x ∈ Z₁ᶜ := h1.resolve_left hxM
        have hx2 : x ∈ Z₂ᶜ := h2.resolve_left hxM
        rcases hcov hxM with hZ1 | hZ2
        · exact hx1 hZ1
        · exact hx2 hZ2
      exact hMP.2.2 (hℱup _ (hℱinter _ hW1ℱ _ hW2ℱ) M hMP.1 hInt)
    obtain ⟨x, hxgen⟩ := QuasiSober.sober hMirr hMP.1.isClosed_compl
    have hxM : x ∉ M := hxgen.mem
    have hxInter : x ∈ ⋂₀ ℱ := fun W hWℱ ↦ by
      by_contra hxW
      have hsubWM : Mᶜ ⊆ Wᶜ := by
        rw [← hxgen.def]
        exact closure_minimal (singleton_subset_iff.2 hxW) (hℱopen W hWℱ).isClosed_compl
      have hWM : W ⊆ M := compl_subset_compl.1 hsubWM
      exact hMP.2.2 (hℱup W hWℱ M hMP.1 hWM)
    exact hxM (hMP.2.1 (hsub hxInter))
  refine ⟨?_, hsat, hmem⟩
  refine isCompact_iff_finite_subcover.2 fun {ι} U hU hcov ↦ ?_
  let 𝒟 : Set (Set X) := {W : Set X | ∃ t : Finset ι, W = ⋃ i ∈ t, U i}
  have h𝒟ne : 𝒟.Nonempty := ⟨∅, ∅, by simp⟩
  have h𝒟dir : DirectedOn (· ⊆ ·) 𝒟 := by
    classical
    rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    refine ⟨⋃ i ∈ t₁ ∪ t₂, U i, ⟨t₁ ∪ t₂, rfl⟩, ?_, ?_⟩
    · exact biUnion_mono Finset.subset_union_left fun _ _ ↦ subset_rfl
    · exact biUnion_mono Finset.subset_union_right fun _ _ ↦ subset_rfl
  have h𝒟open : ∀ D ∈ 𝒟, IsOpen D := by
    rintro _ ⟨t, rfl⟩
    exact isOpen_biUnion fun i _ ↦ hU i
  have hsUnion : ⋃₀ 𝒟 = ⋃ i, U i := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, hx⟩
      obtain ⟨i, _, hxi⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨i, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact ⟨U i, ⟨{i}, by simp⟩, hxi⟩
  have hUmem : ⋃₀ 𝒟 ∈ ℱ := hmem _ (isOpen_sUnion h𝒟open) (hsUnion.symm ▸ hcov)
  obtain ⟨_, ⟨t, rfl⟩, htℱ⟩ := hℱscott 𝒟 h𝒟ne h𝒟dir h𝒟open hUmem
  exact ⟨t, sInter_subset_of_mem htℱ⟩

/-- Hofmann–Lawson theorem: every sober core-compact space is locally compact. -/
theorem locallyCompactSpace_of_sober_of_coreCompact [SoberSpace X] [CoreCompactSpace X] :
    LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    obtain ⟨V₀, hV₀, hxV₀, hV₀U⟩ := CoreCompactSpace.exists_wayBelowOpen U hU x hxU
    let step : ∀ W : {W : Set X // IsOpen W ∧ WayBelowOpen V₀ W},
        {W' : Set X // IsOpen W' ∧ WayBelowOpen V₀ W' ∧ WayBelowOpen W' W.val} := fun W ↦
      let h := CoreCompactSpace.interpolate W.property.1 W.property.2
      ⟨h.choose, h.choose_spec⟩
    let Wseq : ℕ → {W : Set X // IsOpen W ∧ WayBelowOpen V₀ W} :=
      Nat.rec ⟨U, hU, hV₀U⟩ fun _ prev ↦
        ⟨(step prev).val, (step prev).property.1, (step prev).property.2.1⟩
    have hstep_wb : ∀ n : ℕ, WayBelowOpen (Wseq (n + 1)).val (Wseq n).val :=
      fun n ↦ (step (Wseq n)).property.2.2
    have hanti : Antitone (fun n ↦ (Wseq n).val) :=
      antitone_nat_of_succ_le fun n ↦ (hstep_wb n).1
    let ℱ : Set (Set X) := {W : Set X | IsOpen W ∧ ∃ n : ℕ, (Wseq n).val ⊆ W}
    have hℱopen : ∀ W ∈ ℱ, IsOpen W := fun _ hW ↦ hW.1
    have hℱne : ℱ.Nonempty := ⟨U, hU, 0, subset_rfl⟩
    have hℱup : ∀ W ∈ ℱ, ∀ W' : Set X, IsOpen W' → W ⊆ W' → W' ∈ ℱ :=
      fun _ ⟨_, n, hn⟩ W' hW' hsub ↦ ⟨hW', n, hn.trans hsub⟩
    have hℱinter : ∀ W₁ ∈ ℱ, ∀ W₂ ∈ ℱ, W₁ ∩ W₂ ∈ ℱ :=
      fun _ ⟨h1, n₁, hn₁⟩ _ ⟨h2, n₂, hn₂⟩ ↦
        ⟨h1.inter h2, max n₁ n₂,
          subset_inter ((hanti (le_max_left n₁ n₂)).trans hn₁)
            ((hanti (le_max_right n₁ n₂)).trans hn₂)⟩
    have hℱscott : ∀ 𝒟 : Set (Set X), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 →
        (∀ D ∈ 𝒟, IsOpen D) → ⋃₀ 𝒟 ∈ ℱ → ∃ D ∈ 𝒟, D ∈ ℱ := by
      intro 𝒟 h𝒟ne h𝒟dir h𝒟open ⟨_, n, hn⟩
      obtain ⟨𝒢, h𝒢sub, h𝒢fin, hcov⟩ := (hstep_wb n).2 𝒟 h𝒟open hn
      have hbound : ∃ D ∈ 𝒟, ∀ G ∈ 𝒢, G ⊆ D := by
        classical
        have hfin_bound : ∀ s : Finset (Set X), (s : Set (Set X)) ⊆ 𝒟 →
            ∃ D ∈ 𝒟, ∀ G ∈ s, G ⊆ D := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            obtain ⟨D₀, hD₀⟩ := h𝒟ne
            exact ⟨D₀, hD₀, by simp⟩
          | @insert G s _ ih =>
            intro hs
            obtain ⟨D₁, hD₁, hS⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert G s)).trans hs)
            obtain ⟨D₂, hD₂, h1, h2⟩ := h𝒟dir D₁ hD₁ G (hs (Finset.mem_insert_self G s))
            refine ⟨D₂, hD₂, fun H hH ↦ ?_⟩
            rcases Finset.mem_insert.1 hH with rfl | hHs
            · exact h2
            · exact (hS H hHs).trans h1
        obtain ⟨D, hD, hsub⟩ :=
          hfin_bound h𝒢fin.toFinset (fun G hG ↦ h𝒢sub (h𝒢fin.mem_toFinset.1 hG))
        exact ⟨D, hD, fun G hG ↦ hsub G (h𝒢fin.mem_toFinset.2 hG)⟩
      obtain ⟨D, hD𝒟, hDbound⟩ := hbound
      refine ⟨D, hD𝒟, h𝒟open D hD𝒟, n + 1, hcov.trans ?_⟩
      exact sUnion_subset hDbound
    obtain ⟨hKcomp, _, _⟩ :=
      hofmannMislove_sInter_compact_and_mem hℱopen hℱne hℱup hℱinter hℱscott
    refine ⟨⋂₀ ℱ, ?_, ?_, hKcomp⟩
    · refine mem_nhds_iff.2 ⟨V₀, ?_, hV₀, hxV₀⟩
      intro y hyV₀ W ⟨_, n, hn⟩
      exact hn ((Wseq n).property.2.1 hyV₀)
    · exact (sInter_subset_of_mem (show U ∈ ℱ from ⟨hU, 0, subset_rfl⟩)).trans hUn

/-- Every $C$-space that is a $d$-space has the Scott topology of its specialisation order. -/
theorem scottTopologySpace_of_cSpace_of_dSpace [CSpace X] [DSpace X] : ScottTopologySpace X where
  isOpen_iff_isScottOpenSpec U := by
    have : T0Space X := DSpace.t0
    constructor
    · intro hU
      refine ⟨IsOpen.isSaturated hU, fun D hDne hDdir s hs hsU ↦ ?_⟩
      obtain ⟨s', hs', hs'cl⟩ := DSpace.exists_lub_and_mem_closure D hDne hDdir
      have hEq : s = s' := hs.eq hs'
      rw [hEq] at hsU
      obtain ⟨d, hdU, hdD⟩ := mem_closure_iff.1 hs'cl U hU hsU
      exact ⟨d, hdD, hdU⟩
    · rintro ⟨hsat, hdir⟩
      rw [isOpen_iff_forall_mem_open]
      intro x hxU
      let Dx : Set X := {y : X | x ∈ interior (saturation ({y} : Set X))}
      have hDxne : Dx.Nonempty := by
        obtain ⟨y, _, hy⟩ := CSpace.exists_mem_interior_saturation univ isOpen_univ x trivial
        exact ⟨y, hy⟩
      have hDxdir : DirectedOn SpecLE Dx := by
        intro y₁ hy₁ y₂ hy₂
        have hopen : IsOpen (interior (saturation ({y₁} : Set X)) ∩
            interior (saturation ({y₂} : Set X))) := isOpen_interior.inter isOpen_interior
        obtain ⟨z, ⟨hz1, hz2⟩, hzint⟩ :=
          CSpace.exists_mem_interior_saturation _ hopen x ⟨hy₁, hy₂⟩
        refine ⟨z, hzint, ?_, ?_⟩
        · have : z ∈ saturation ({y₁} : Set X) := interior_subset hz1
          simpa [saturation_singleton_eq] using this
        · have : z ∈ saturation ({y₂} : Set X) := interior_subset hz2
          simpa [saturation_singleton_eq] using this
      have hDxlub : IsSpecLUB Dx x := by
        refine ⟨fun y hy ↦ ?_, fun u hu ↦ ?_⟩
        · have : x ∈ saturation ({y} : Set X) := interior_subset hy
          simpa [saturation_singleton_eq] using this
        · by_contra hnot
          have hxopen : x ∈ (closure ({u} : Set X))ᶜ := hnot
          obtain ⟨y, hycomp, hyint⟩ :=
            CSpace.exists_mem_interior_saturation _ isClosed_closure.isOpen_compl x hxopen
          exact hycomp (hu y hyint)
      obtain ⟨y, hyDx, hyU⟩ := hdir Dx hDxne hDxdir x hDxlub hxU
      refine ⟨interior (saturation ({y} : Set X)), ?_, isOpen_interior, hyDx⟩
      intro z hz
      have hyz : SpecLE y z := by
        have : z ∈ saturation ({y} : Set X) := interior_subset hz
        simpa [saturation_singleton_eq] using this
      exact isSaturated_iff_forall_specLE.1 hsat y hyU z hyz

/-- Every $C$-space that is a $d$-space is sober (continuous dcpo sobriety). -/
theorem soberSpace_of_cSpace_of_dSpace [CSpace X] [DSpace X] : SoberSpace X where
  toT0Space := DSpace.t0
  sober {F} hFirr hFcl := by
    have : T0Space X := DSpace.t0
    let DF : Set X := {y : X | (interior (saturation ({y} : Set X)) ∩ F).Nonempty}
    have hDFne : DF.Nonempty := by
      obtain ⟨p, hpF⟩ := hFirr.nonempty
      obtain ⟨y, _, hyint⟩ := CSpace.exists_mem_interior_saturation univ isOpen_univ p trivial
      exact ⟨y, p, hyint, hpF⟩
    have hDFdir : DirectedOn SpecLE DF := by
      intro y₁ hy₁ y₂ hy₂
      have hinter := hFirr.isPreirreducible
        (interior (saturation ({y₁} : Set X))) (interior (saturation ({y₂} : Set X)))
        isOpen_interior isOpen_interior
        (by rw [inter_comm]; exact hy₁) (by rw [inter_comm]; exact hy₂)
      obtain ⟨p, hpF, hp1, hp2⟩ := hinter
      have hopen : IsOpen (interior (saturation ({y₁} : Set X)) ∩
          interior (saturation ({y₂} : Set X))) := isOpen_interior.inter isOpen_interior
      obtain ⟨z, ⟨hz1, hz2⟩, hzint⟩ :=
        CSpace.exists_mem_interior_saturation _ hopen p ⟨hp1, hp2⟩
      refine ⟨z, ⟨p, hzint, hpF⟩, ?_, ?_⟩
      · have : z ∈ saturation ({y₁} : Set X) := interior_subset hz1
        simpa [saturation_singleton_eq] using this
      · have : z ∈ saturation ({y₂} : Set X) := interior_subset hz2
        simpa [saturation_singleton_eq] using this
    obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure DF hDFne hDFdir
    have hDF_sub : DF ⊆ F := by
      intro y ⟨p, hpint, hpF⟩
      have hyp : SpecLE y p := by
        have : p ∈ saturation ({y} : Set X) := interior_subset hpint
        simpa [saturation_singleton_eq] using this
      exact hFcl.closure_subset_iff.2 (singleton_subset_iff.2 hpF) hyp
    have hsF : s ∈ F := closure_minimal hDF_sub hFcl hscl
    refine ⟨s, subset_antisymm (closure_minimal (singleton_subset_iff.2 hsF) hFcl) ?_⟩
    intro p hpF
    rw [mem_closure_iff]
    intro U hU hpU
    obtain ⟨y, hyU, hyint⟩ := CSpace.exists_mem_interior_saturation U hU p hpU
    have hyDF : y ∈ DF := ⟨p, hyint, hpF⟩
    have hys : SpecLE y s := hs.1 y hyDF
    exact ⟨s, specLE_iff_forall_isOpen.1 hys U hU hyU, rfl⟩

/-- Erné's equivalence: every $T_D$ $C$-space is Alexandrov. -/
theorem alexandrovDiscrete_of_tdSpace_of_cSpace [TDSpace X] [CSpace X] :
    AlexandrovDiscrete X := by
  refine ⟨fun S hS ↦ ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hopen_sat : IsOpen (saturation ({x} : Set X)) := by
    obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton x
    have hxUF : x ∈ U ∩ F := hEq.symm ▸ mem_singleton x
    have hxU : x ∈ U := hxUF.1
    have hxF : x ∈ F := hxUF.2
    obtain ⟨y, hyU, hxint⟩ := CSpace.exists_mem_interior_saturation U hU x hxU
    have hyx : SpecLE y x := by
      have : x ∈ saturation ({y} : Set X) := interior_subset hxint
      simpa [saturation_singleton_eq] using this
    have hyF : y ∈ F := closure_minimal (singleton_subset_iff.2 hxF) hF hyx
    have hy_eq : y = x := by
      have : y ∈ ({x} : Set X) := hEq ▸ ⟨hyU, hyF⟩
      exact mem_singleton_iff.1 this
    rw [hy_eq] at hxint
    have hsub : saturation ({x} : Set X) ⊆ interior (saturation ({x} : Set X)) := by
      intro z hz
      have hxz : SpecLE x z := by simpa [saturation_singleton_eq] using hz
      exact specLE_iff_forall_isOpen.1 hxz _ isOpen_interior hxint
    rw [← subset_antisymm interior_subset hsub]
    exact isOpen_interior
  refine ⟨saturation ({x} : Set X), fun z hz W hW ↦ ?_, hopen_sat, mem_saturation_singleton x⟩
  have hxz : SpecLE x z := by simpa [saturation_singleton_eq] using hz
  exact specLE_iff_forall_isOpen.1 hxz W (hS W hW) (hx W hW)

/-- Every $T_D$ space with the Scott topology is Alexandrov. -/
theorem alexandrovDiscrete_of_tdSpace_of_scott [TDSpace X] [ScottTopologySpace X] :
    AlexandrovDiscrete X := by
  refine ⟨fun S hS ↦ ?_⟩
  rw [ScottTopologySpace.isOpen_iff_isScottOpenSpec]
  refine ⟨isSaturated_sInter fun W hW ↦ IsOpen.isSaturated (hS W hW),
    fun D hDne hDdir s hs hsmem ↦ ?_⟩
  obtain ⟨U, F, hU, hF, hEq⟩ := TDSpace.isLocallyClosed_singleton s
  have hsUF : s ∈ U ∩ F := hEq.symm ▸ mem_singleton s
  have hsU : s ∈ U := hsUF.1
  have hsF : s ∈ F := hsUF.2
  have hUscott := (ScottTopologySpace.isOpen_iff_isScottOpenSpec U).1 hU
  obtain ⟨d, hdD, hdU⟩ := hUscott.2 D hDne hDdir s hs hsU
  have hdF : d ∈ F := closure_minimal (singleton_subset_iff.2 hsF) hF (hs.1 d hdD)
  have hds : d = s := mem_singleton_iff.1 (hEq ▸ ⟨hdU, hdF⟩)
  exact ⟨d, hdD, hds ▸ hsmem⟩

/-- Every $T_1$, well-filtered, coherent, locally compact space is Hausdorff. -/
theorem t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact
    [T1Space X] [WellFilteredSpace X] [CoherentSpace X] [LocallyCompactSpace X] : T2Space X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  have hsat : ∀ S : Set X, IsSaturated S := fun S ↦
    isSaturated_iff_forall_specLE.2 fun a ha b hab ↦ by
      have : a = b := by simpa [SpecLE] using hab
      exact this ▸ ha
  let 𝒦x : Set (Set X) := {K : Set X | IsCompact K ∧ K ∈ 𝓝 x}
  let 𝒦y : Set (Set X) := {K : Set X | IsCompact K ∧ K ∈ 𝓝 y}
  let 𝒦 : Set (Set X) := {C : Set X | ∃ Kx ∈ 𝒦x, ∃ Ky ∈ 𝒦y, C = Kx ∩ Ky}
  have h𝒦xne : 𝒦x.Nonempty := by
    obtain ⟨K, hKnhds, _, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds x univ Filter.univ_mem
    exact ⟨K, hKcomp, hKnhds⟩
  have h𝒦yne : 𝒦y.Nonempty := by
    obtain ⟨K, hKnhds, _, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds y univ Filter.univ_mem
    exact ⟨K, hKcomp, hKnhds⟩
  have h𝒦ne : 𝒦.Nonempty := by
    obtain ⟨Kx, hKx⟩ := h𝒦xne
    obtain ⟨Ky, hKy⟩ := h𝒦yne
    exact ⟨Kx ∩ Ky, Kx, hKx, Ky, hKy, rfl⟩
  have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
    rintro _ ⟨Kx₁, hKx₁, Ky₁, hKy₁, rfl⟩ _ ⟨Kx₂, hKx₂, Ky₂, hKy₂, rfl⟩
    refine ⟨(Kx₁ ∩ Kx₂) ∩ (Ky₁ ∩ Ky₂), ⟨Kx₁ ∩ Kx₂,
      ⟨CoherentSpace.isCompact_inter Kx₁ Kx₂ hKx₁.1 (hsat Kx₁) hKx₂.1 (hsat Kx₂),
        Filter.inter_mem hKx₁.2 hKx₂.2⟩,
      Ky₁ ∩ Ky₂,
      ⟨CoherentSpace.isCompact_inter Ky₁ Ky₂ hKy₁.1 (hsat Ky₁) hKy₂.1 (hsat Ky₂),
        Filter.inter_mem hKy₁.2 hKy₂.2⟩, rfl⟩,
      inter_subset_inter inter_subset_left inter_subset_left,
      inter_subset_inter inter_subset_right inter_subset_right⟩
  have h𝒦prop : ∀ C ∈ 𝒦, IsCompact C ∧ IsSaturated C := by
    rintro _ ⟨Kx, hKx, Ky, hKy, rfl⟩
    exact ⟨CoherentSpace.isCompact_inter Kx Ky hKx.1 (hsat Kx) hKy.1 (hsat Ky), hsat _⟩
  have hinter_empty : ⋂₀ 𝒦 ⊆ (∅ : Set X) := by
    intro z hz
    have hzx : z = x := by
      by_contra hne
      obtain ⟨Kx, hKxnhds, hKxsub, hKxcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds x ({z}ᶜ)
          (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
      obtain ⟨Ky, hKy⟩ := h𝒦yne
      have hzmem := hz (Kx ∩ Ky) ⟨Kx, ⟨hKxcomp, hKxnhds⟩, Ky, hKy, rfl⟩
      exact hKxsub hzmem.1 rfl
    have hzy : z = y := by
      by_contra hne
      obtain ⟨Ky, hKynhds, hKysub, hKycomp⟩ :=
        LocallyCompactSpace.local_compact_nhds y ({z}ᶜ)
          (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne))
      obtain ⟨Kx, hKx⟩ := h𝒦xne
      have hzmem := hz (Kx ∩ Ky) ⟨Kx, hKx, Ky, ⟨hKycomp, hKynhds⟩, rfl⟩
      exact hKysub hzmem.2 rfl
    exact hxy (hzx.symm.trans hzy)
  obtain ⟨_, ⟨Kx, hKx, Ky, hKy, rfl⟩, hdisj⟩ :=
    WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦prop ∅ isOpen_empty hinter_empty
  exact ⟨interior Kx, interior Ky, isOpen_interior, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hKx.2, mem_interior_iff_mem_nhds.2 hKy.2,
    Set.disjoint_iff_inter_eq_empty.2
      (subset_empty_iff.1 ((inter_subset_inter interior_subset interior_subset).trans hdisj))⟩

/-- Every KC space with a basis of compact open sets is zero-dimensional. -/
theorem zeroDimensionalSpace_of_kcSpace_of_prespectral [KCSpace X] [PrespectralSpace X] :
    ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun x U hx hU ↦ ?_
  obtain ⟨K, ⟨hKopen, hKcomp⟩, hxK, hKU⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hx hU
  exact ⟨K, ⟨KCSpace.isClosed_of_isCompact K hKcomp, hKopen⟩, hxK, hKU⟩

/-- Every zero-dimensional locally compact space has a basis of compact open sets. -/
theorem prespectralSpace_of_zeroDimensional_of_locallyCompact
    [ZeroDimensionalSpace X] [LocallyCompactSpace X] : PrespectralSpace X where
  isTopologicalBasis := by
    have hclopen := zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.1 ‹ZeroDimensionalSpace X›
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun x U hx hU ↦ ?_
    obtain ⟨K, hKnhds, hKU, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds x U (hU.mem_nhds hx)
    obtain ⟨V, hVK, hV, hxV⟩ := mem_nhds_iff.1 hKnhds
    obtain ⟨C, hCclopen, hxC, hCV⟩ := hclopen.exists_subset_of_mem_open hxV hV
    exact ⟨C, ⟨hCclopen.2, hKcomp.of_isClosed_subset hCclopen.1 (hCV.trans hVK)⟩, hxC,
      (hCV.trans hVK).trans hKU⟩

end CollapseTheorems

/-! ### Noetherian, Baire, finite, and countability theorems -/

section NoetherianBaireCountable

variable {X : Type u} [TopologicalSpace X]

/-- Every Noetherian space is coherent (since every subset is compact). -/
theorem coherentSpace_of_noetherianSpace [NoetherianSpace X] : CoherentSpace X where
  isCompact_inter K₁ K₂ _ _ _ _ := NoetherianSpace.isCompact (K₁ ∩ K₂)

/-- Every $T_0$ Noetherian $C$-space is a $B$-space. -/
theorem bSpace_of_noetherian_of_cSpace [T0Space X] [NoetherianSpace X] [CSpace X] : BSpace X where
  exists_open_saturation U hU x hx := by
    classical
    have hcov : U ⊆ ⋃ y ∈ U, interior (saturation ({y} : Set X)) := fun z hz ↦ by
      obtain ⟨y, hyU, hzint⟩ := CSpace.exists_mem_interior_saturation U hU z hz
      exact mem_iUnion₂.2 ⟨y, hyU, hzint⟩
    have hUcomp : IsCompact U := NoetherianSpace.isCompact U
    obtain ⟨Fset, hFsetU, hFsetFin, hFsetCov⟩ :=
      hUcomp.elim_finite_subcover_image (fun _ _ ↦ isOpen_interior) hcov
    let F : Finset X := hFsetFin.toFinset
    have hFU : ∀ y ∈ F, y ∈ U := fun y hy ↦ hFsetU (hFsetFin.mem_toFinset.1 hy)
    have hFcov : U ⊆ ⋃ y ∈ F, interior (saturation ({y} : Set X)) := by
      intro z hz
      obtain ⟨y, hyFset, hzy⟩ := mem_iUnion₂.1 (hFsetCov hz)
      exact mem_iUnion₂.2 ⟨y, hFsetFin.mem_toFinset.2 hyFset, hzy⟩
    let M : Finset X := F.filter fun m ↦ ∀ y ∈ F, SpecLE y m → y = m
    have hF_to_M : ∀ y ∈ F, ∃ m ∈ M, SpecLE m y := by
      have hcard : ∀ n : ℕ, ∀ S : Finset X, S.card = n → S ⊆ F → ∀ y ∈ S,
          ∃ m ∈ S, (∀ z ∈ S, SpecLE z m → z = m) ∧ SpecLE m y := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro S hScard hSF y hyS
          by_cases hmin : ∀ z ∈ S, SpecLE z y → z = y
          · exact ⟨y, hyS, hmin, specLE_refl y⟩
          · push Not at hmin
            obtain ⟨z, hzS, hzy, hzne⟩ := hmin
            let S' : Finset X := S.filter fun w ↦ SpecLE w z
            have hS'sub : S' ⊆ S := Finset.filter_subset _ S
            have hy_not : y ∉ S' := fun hy' ↦ hzne (SpecLE.antisymm hzy (Finset.mem_filter.1 hy').2)
            have hS'lt : S'.card < n := by
              rw [← hScard]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
                ⟨hS'sub, fun hEq ↦ hy_not (hEq ▸ hyS)⟩)
            have hzS' : z ∈ S' := Finset.mem_filter.2 ⟨hzS, specLE_refl z⟩
            obtain ⟨m, hmS', hmmin, hmz⟩ := ih S'.card hS'lt S' rfl (hS'sub.trans hSF) z hzS'
            refine ⟨m, hS'sub hmS', fun w hwS hwm ↦ ?_, hmz.trans hzy⟩
            exact hmmin w (Finset.mem_filter.2 ⟨hwS, hwm.trans hmz⟩) hwm
      intro y hy
      obtain ⟨m, hmF, hmmin, hmy⟩ := hcard F.card F rfl Finset.Subset.rfl y hy
      exact ⟨m, Finset.mem_filter.2 ⟨hmF, hmmin⟩, hmy⟩
    have hM_open : ∀ m ∈ M, IsOpen (saturation ({m} : Set X)) := by
      intro m hmM
      have hmF : m ∈ F := (Finset.mem_filter.1 hmM).1
      have hmmin : ∀ y ∈ F, SpecLE y m → y = m := (Finset.mem_filter.1 hmM).2
      have hmU : m ∈ U := hFU m hmF
      obtain ⟨y, hyF, hmint⟩ := mem_iUnion₂.1 (hFcov hmU)
      have hym : SpecLE y m := by
        have : m ∈ saturation ({y} : Set X) := interior_subset hmint
        simpa [saturation_singleton_eq] using this
      have hy_eq : y = m := hmmin y hyF hym
      rw [hy_eq] at hmint
      have hsub : saturation ({m} : Set X) ⊆ interior (saturation ({m} : Set X)) := fun z hz ↦ by
        have hmz : SpecLE m z := by simpa [saturation_singleton_eq] using hz
        exact specLE_iff_forall_isOpen.1 hmz _ isOpen_interior hmint
      rw [← subset_antisymm interior_subset hsub]
      exact isOpen_interior
    obtain ⟨y, hyF, hxint⟩ := mem_iUnion₂.1 (hFcov hx)
    obtain ⟨m, hmM, hmy⟩ := hF_to_M y hyF
    have hyx : SpecLE y x := by
      have : x ∈ saturation ({y} : Set X) := interior_subset hxint
      simpa [saturation_singleton_eq] using this
    exact ⟨m, hFU m (Finset.mem_filter.1 hmM).1, hM_open m hmM,
      by simpa [saturation_singleton_eq] using hmy.trans hyx⟩

/-- Every Noetherian KC space is finite. -/
theorem finite_of_noetherian_of_kcSpace [NoetherianSpace X] [KCSpace X] : Finite X := by
  have hdisc : DiscreteTopology X := discreteTopology_iff_forall_isClosed.2 fun s ↦
    KCSpace.isClosed_of_isCompact s (NoetherianSpace.isCompact s)
  exact Set.finite_univ_iff.1 (IsCompact.finite_of_discrete (s := univ) isCompact_univ)

/-- Every Noetherian Alexandrov $d$-space is finite. -/
theorem finite_of_noetherian_of_alexandrov_of_dSpace
    [NoetherianSpace X] [AlexandrovDiscrete X] [DSpace X] : Finite X := by
  have : T0Space X := DSpace.t0
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have hopen_sat : ∀ x : X, IsOpen (saturation ({x} : Set X)) := fun x ↦
    isOpen_sInter fun _ hW ↦ hW.1
  have hex_inf_cover : ∀ U : Set X, IsOpen U → U.Infinite →
      ∃ y ∈ U, (saturation ({y} : Set X)).Infinite := by
    intro U hU hUinf
    have hcov : U ⊆ ⋃ y ∈ U, saturation ({y} : Set X) :=
      fun y hy ↦ mem_iUnion₂.2 ⟨y, hy, mem_saturation_singleton y⟩
    obtain ⟨F, hFU, hFfin, hFcov⟩ :=
      (NoetherianSpace.isCompact U).elim_finite_subcover_image (fun y _ ↦ hopen_sat y) hcov
    by_contra hfin
    push Not at hfin
    have hUfin : U.Finite :=
      (hFfin.biUnion fun y hy ↦ hfin y (hFU hy)).subset hFcov
    exact hUinf hUfin
  have h0 : ∃ x : X, (saturation ({x} : Set X)).Infinite := by
    obtain ⟨x, _, hx⟩ := hex_inf_cover univ isOpen_univ infinite_univ
    exact ⟨x, hx⟩
  have hstep : ∀ x : {x : X // (saturation ({x} : Set X)).Infinite},
      ∃ y : {y : X // (saturation ({y} : Set X)).Infinite}, SpecLE x.val y.val ∧ x.val ≠ y.val := by
    intro ⟨x, hxinf⟩
    let S : Set X := saturation ({x} : Set X) ∩ (closure ({x} : Set X))ᶜ
    have hSopen : IsOpen S := (hopen_sat x).inter isClosed_closure.isOpen_compl
    have hSeq : S = saturation ({x} : Set X) \ {x} := by
      ext z
      simp only [S, mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff,
        saturation_singleton_eq, mem_ofPred_eq]
      exact ⟨fun ⟨hxz, hnzx⟩ ↦ ⟨hxz, fun h ↦ hnzx (h ▸ subset_closure rfl)⟩,
        fun ⟨hxz, hne⟩ ↦ ⟨hxz, fun hzx ↦ hne (SpecLE.antisymm hzx hxz)⟩⟩
    have hSinf : S.Infinite := by
      rw [hSeq]
      exact hxinf.sdiff (finite_singleton x)
    obtain ⟨y, hyS, hyinf⟩ := hex_inf_cover S hSopen hSinf
    rw [hSeq] at hyS
    exact ⟨⟨y, hyinf⟩, by simpa [saturation_singleton_eq] using hyS.1, fun h ↦ hyS.2 h.symm⟩
  let seq : ℕ → {x : X // (saturation ({x} : Set X)).Infinite} :=
    Nat.rec ⟨h0.choose, h0.choose_spec⟩ fun _ prev ↦ (hstep prev).choose
  have hseq_step :
      ∀ n : ℕ, SpecLE (seq n).val (seq (n + 1)).val ∧ (seq n).val ≠ (seq (n + 1)).val :=
    fun n ↦ (hstep (seq n)).choose_spec
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n → SpecLE (seq m).val (seq n).val := by
    intro m n hmn
    induction hmn with
    | refl => exact specLE_refl _
    | step _ ih => exact ih.trans (hseq_step _).1
  let D : Set X := range fun n ↦ (seq n).val
  have hDdir : DirectedOn SpecLE D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨(seq (max m n)).val, ⟨max m n, rfl⟩, hseq_mono (le_max_left m n),
      hseq_mono (le_max_right m n)⟩
  obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure D ⟨(seq 0).val, 0, rfl⟩ hDdir
  obtain ⟨_, hmem_sat, ⟨k, rfl⟩⟩ :=
    mem_closure_iff.1 hscl (saturation ({s} : Set X)) (hopen_sat s) (mem_saturation_singleton s)
  have hsk : SpecLE s (seq k).val := by simpa [saturation_singleton_eq] using hmem_sat
  have hk1s : SpecLE (seq (k + 1)).val s := hs.1 _ ⟨k + 1, rfl⟩
  have hEq : (seq (k + 1)).val = (seq k).val :=
    SpecLE.antisymm (hk1s.trans hsk) (hseq_step k).1
  exact (hseq_step k).2 hEq.symm

/-- Baire category theorem for locally compact well-filtered (in particular sober) spaces. -/
theorem baireSpace_of_locallyCompact_of_wellFiltered [LocallyCompactSpace X] [WellFilteredSpace X] :
    BaireSpace X where
  baire_property f hopen hdense := by
    rw [dense_iff_inter_open]
    intro U₀ hU₀ hU₀ne
    have hstep : ∀ (V : Set X), IsOpen V → V.Nonempty → ∀ n : ℕ,
        ∃ (V' K' : Set X), IsOpen V' ∧ V'.Nonempty ∧ IsCompact K' ∧ IsSaturated K' ∧
          V' ⊆ K' ∧ K' ⊆ V ∩ f n := by
      intro V hV hVne n
      have hne : (V ∩ f n).Nonempty := (dense_iff_inter_open.1 (hdense n)) V hV hVne
      obtain ⟨x, hx⟩ := hne
      have hVf : IsOpen (V ∩ f n) := hV.inter (hopen n)
      obtain ⟨C, hCnhds, hCsub, hCcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds x _ (hVf.mem_nhds hx)
      obtain ⟨V', hV'C, hV'open, hxV'⟩ := mem_nhds_iff.1 hCnhds
      have hsat_sub : saturation C ⊆ V ∩ f n := by
        rw [← IsOpen.isSaturated hVf]
        exact fun z hz W ⟨hW, hsub⟩ ↦ hz W ⟨hW, hCsub.trans hsub⟩
      exact ⟨V', saturation C, hV'open, ⟨x, hxV'⟩, IsCompact.saturation hCcomp,
        isSaturated_saturation C, hV'C.trans (subset_saturation C), hsat_sub⟩
    let St := {p : Set X × Set X // IsOpen p.1 ∧ p.1.Nonempty ∧ IsCompact p.2 ∧
      IsSaturated p.2 ∧ p.1 ⊆ p.2}
    have h0 := hstep U₀ hU₀ hU₀ne 0
    let seq : ℕ → St :=
      Nat.rec
        ⟨(h0.choose, h0.choose_spec.choose),
          h0.choose_spec.choose_spec.1, h0.choose_spec.choose_spec.2.1,
          h0.choose_spec.choose_spec.2.2.1, h0.choose_spec.choose_spec.2.2.2.1,
          h0.choose_spec.choose_spec.2.2.2.2.1⟩
        fun n prev ↦
          let h := hstep prev.val.1 prev.property.1 prev.property.2.1 (n + 1)
          ⟨(h.choose, h.choose_spec.choose),
            h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
            h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1,
            h.choose_spec.choose_spec.2.2.2.2.1⟩
    have hseq0_sub : (seq 0).val.2 ⊆ U₀ ∩ f 0 := h0.choose_spec.choose_spec.2.2.2.2.2
    have hseq_succ_sub : ∀ n : ℕ, (seq (n + 1)).val.2 ⊆ (seq n).val.1 ∩ f (n + 1) :=
      fun n ↦ (hstep (seq n).val.1 (seq n).property.1 (seq n).property.2.1
        (n + 1)).choose_spec.choose_spec.2.2.2.2.2
    have hanti : Antitone (fun n ↦ (seq n).val.2) :=
      antitone_nat_of_succ_le fun n ↦
        (hseq_succ_sub n).trans (inter_subset_left.trans (seq n).property.2.2.2.2)
    let 𝒦 : Set (Set X) := range fun n ↦ (seq n).val.2
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨(seq (max m n)).val.2, ⟨max m n, rfl⟩,
        hanti (le_max_left m n), hanti (le_max_right m n)⟩
    have h𝒦prop : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K := by
      rintro _ ⟨n, rfl⟩
      exact ⟨(seq n).property.2.2.1, (seq n).property.2.2.2.1⟩
    have hne_inter : (⋂₀ 𝒦).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨_, ⟨n, rfl⟩, hsub⟩ :=
        WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 ⟨(seq 0).val.2, 0, rfl⟩ h𝒦dir h𝒦prop
          ∅ isOpen_empty (hempty ▸ subset_rfl)
      obtain ⟨x, hxV⟩ := (seq n).property.2.1
      exact hsub ((seq n).property.2.2.2.2 hxV)
    obtain ⟨x, hx⟩ := hne_inter
    refine ⟨x, (hseq0_sub (hx _ ⟨0, rfl⟩)).1, mem_iInter.2 fun n ↦ ?_⟩
    cases n with
    | zero => exact (hseq0_sub (hx _ ⟨0, rfl⟩)).2
    | succ k => exact (hseq_succ_sub k (hx _ ⟨k + 1, rfl⟩)).2

/-- Every locally compact sober space is a Baire space. -/
theorem baireSpace_of_locallyCompact_of_sober [LocallyCompactSpace X] [SoberSpace X] :
    BaireSpace X :=
  have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
  baireSpace_of_locallyCompact_of_wellFiltered

/-- Every finite $T_0$ space is sober. -/
theorem soberSpace_of_finite_of_t0Space [Finite X] [T0Space X] : SoberSpace X where
  toT0Space := inferInstance
  sober {F} hFirr hFcl := by
    classical
    have hFfin : F.Finite := Set.toFinite F
    have hFne : F.Nonempty := hFirr.nonempty
    have hEq : F = ⋃ x ∈ F, closure ({x} : Set X) :=
      subset_antisymm (fun x hx ↦ mem_iUnion₂.2 ⟨x, hx, subset_closure rfl⟩)
        (iUnion₂_subset fun x hx ↦ closure_minimal (singleton_subset_iff.2 hx) hFcl)
    have hstep : ∀ S : Finset X, S.Nonempty → (S : Set X) ⊆ F →
        F ⊆ ⋃ x ∈ S, closure ({x} : Set X) → ∃ x ∈ S, F ⊆ closure ({x} : Set X) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
      | @insert a s _ ih =>
        intro _ hsub hcov
        by_cases hs : s.Nonempty
        · have hcov' : F ⊆ closure ({a} : Set X) ∪ ⋃ x ∈ s, closure ({x} : Set X) := by
            simpa [Finset.mem_insert] using hcov
          have hclosed : IsClosed (⋃ x ∈ s, closure ({x} : Set X)) :=
            s.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
          rcases (isPreirreducible_iff_isClosed_union_isClosed.1 hFirr.isPreirreducible)
            (closure ({a} : Set X)) (⋃ x ∈ s, closure ({x} : Set X))
            isClosed_closure hclosed hcov' with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a s, h1⟩
          · obtain ⟨x, hxs, hx⟩ :=
              ih hs ((Finset.coe_subset.2 (Finset.subset_insert a s)).trans hsub) h2
            exact ⟨x, Finset.mem_insert_of_mem hxs, hx⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          exact ⟨a, Finset.mem_singleton_self a, by simpa using hcov⟩
    obtain ⟨x, hxmem, hFsub⟩ :=
      hstep hFfin.toFinset (hFfin.toFinset_nonempty.2 hFne)
        (fun x hx ↦ hFfin.mem_toFinset.1 hx) (by simpa [hFfin.mem_toFinset] using hEq.subset)
    have hxF : x ∈ F := hFfin.mem_toFinset.1 hxmem
    exact ⟨x, subset_antisymm (closure_minimal (singleton_subset_iff.2 hxF) hFcl) hFsub⟩

/-- Every finite $T_0$ space has the Scott topology of its specialisation order. -/
theorem scottTopologySpace_of_finite_of_t0Space [Finite X] [T0Space X] : ScottTopologySpace X :=
  have : SoberSpace X := soberSpace_of_finite_of_t0Space
  have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
  have : DSpace X := dSpace_of_wellFilteredSpace
  have : AlexandrovDiscrete X := inferInstance
  have : BSpace X := bSpace_of_alexandrovDiscrete
  have : CSpace X := cSpace_of_bSpace
  scottTopologySpace_of_cSpace_of_dSpace

/-- Every countable $C$-space is second countable. -/
theorem secondCountableTopology_of_countable_of_cSpace [Countable X] [CSpace X] :
    SecondCountableTopology X := by
  let ℬ : Set (Set X) := range fun y : X ↦ interior (saturation ({y} : Set X))
  have hℬcnt : ℬ.Countable := countable_range _
  have hℬbasis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
    · rintro _ ⟨y, rfl⟩
      exact isOpen_interior
    · obtain ⟨y, hyU, hxint⟩ := CSpace.exists_mem_interior_saturation U hU x hx
      refine ⟨interior (saturation ({y} : Set X)), ⟨y, rfl⟩, hxint, ?_⟩
      intro z hz
      have hyz : SpecLE y z := by
        have : z ∈ saturation ({y} : Set X) := interior_subset hz
        simpa [saturation_singleton_eq] using this
      exact specLE_iff_forall_isOpen.1 hyz U hU hyU
  exact ⟨⟨ℬ, hℬcnt, hℬbasis.eq_generateFrom⟩⟩

/-- Every second countable Noetherian $T_0$ space is countable. -/
theorem countable_of_noetherian_of_secondCountable_of_t0
    [T0Space X] [NoetherianSpace X] [SecondCountableTopology X] : Countable X := by
  classical
  obtain ⟨ℬ, hℬcnt, _, hℬbasis⟩ := exists_countable_basis X
  have : Countable ℬ := hℬcnt.to_subtype
  have hsurj : ∀ U : Set X, IsOpen U → ∃ F : Finset ℬ, U = ⋃ B ∈ F, B.val := by
    intro U hU
    have hcov : U ⊆ ⋃ B ∈ {B : ℬ | B.val ⊆ U}, B.val := fun x hx ↦ by
      obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬbasis.exists_subset_of_mem_open hx hU
      exact mem_iUnion₂.2 ⟨⟨B, hBℬ⟩, hBU, hxB⟩
    obtain ⟨Fset, hFsetSub, hFsetFin, hFsetCov⟩ :=
      (NoetherianSpace.isCompact U).elim_finite_subcover_image
        (fun B _ ↦ hℬbasis.isOpen B.property) hcov
    refine ⟨hFsetFin.toFinset, subset_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨B, hBF, hxB⟩ := mem_iUnion₂.1 (hFsetCov hx)
      exact mem_iUnion₂.2 ⟨B, hFsetFin.mem_toFinset.2 hBF, hxB⟩
    · exact iUnion₂_subset fun B hB ↦ hFsetSub (hFsetFin.mem_toFinset.1 hB)
  let φ : X → Finset ℬ :=
    fun x ↦ (hsurj (closure ({x} : Set X))ᶜ isClosed_closure.isOpen_compl).choose
  have hφ_inj : Function.Injective φ := by
    intro x y hEq
    have hx := (hsurj (closure ({x} : Set X))ᶜ isClosed_closure.isOpen_compl).choose_spec
    have hy := (hsurj (closure ({y} : Set X))ᶜ isClosed_closure.isOpen_compl).choose_spec
    have hUeq : (closure ({x} : Set X))ᶜ = (closure ({y} : Set X))ᶜ := by
      rw [hx, hy]
      change (⋃ B ∈ φ x, B.val) = ⋃ B ∈ φ y, B.val
      rw [hEq]
    have hcl : closure ({x} : Set X) = closure ({y} : Set X) := compl_injective hUeq
    exact (inseparable_iff_closure_eq.2 hcl).eq
  exact Function.Injective.countable hφ_inj

/-- Every countable locally compact Hausdorff space is second countable. -/
theorem secondCountableTopology_of_countable_of_locallyCompact_of_t2
    [Countable X] [LocallyCompactSpace X] [T2Space X] : SecondCountableTopology X := by
  have hloc_fc : ∀ x : X, ∃ ℬx : Set (Set X), ℬx.Countable ∧ (∀ B ∈ ℬx, IsOpen B ∧ x ∈ B) ∧
      ∀ U : Set X, IsOpen U → x ∈ U → ∃ B ∈ ℬx, B ⊆ U := by
    intro x
    obtain ⟨K, hKnhds, _, hKcomp⟩ := LocallyCompactSpace.local_compact_nhds x univ Filter.univ_mem
    let Y := {y : X // y ∈ K ∧ y ≠ x}
    have : Countable Y := Subtype.countable
    let sep : ∀ y : Y, {p : Set X × Set X // IsOpen p.1 ∧ IsOpen p.2 ∧
        x ∈ p.1 ∧ y.val ∈ p.2 ∧ Disjoint p.1 p.2} := fun y ↦
      let h := t2_separation y.property.2.symm
      ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2.1,
        h.choose_spec.choose_spec.2.2.2.1, h.choose_spec.choose_spec.2.2.2.2⟩
    let ℬx : Set (Set X) := range fun F : Finset Y ↦ interior K ∩ ⋂ y ∈ F, (sep y).val.1
    refine ⟨ℬx, countable_range _, ?_, fun U hU hxU ↦ ?_⟩
    · rintro _ ⟨F, rfl⟩
      exact ⟨isOpen_interior.inter (isOpen_biInter_finset fun y _ ↦ (sep y).property.1),
        mem_interior_iff_mem_nhds.2 hKnhds, mem_iInter₂.2 fun y _ ↦ (sep y).property.2.2.1⟩
    · have hKWcomp : IsCompact (K ∩ Uᶜ) := hKcomp.inter_right hU.isClosed_compl
      have hcov : K ∩ Uᶜ ⊆ ⋃ y : Y, (sep y).val.2 := fun z ⟨hzK, hzU⟩ ↦
        mem_iUnion.2 ⟨⟨z, hzK, fun h ↦ hzU (h ▸ hxU)⟩, (sep _).property.2.2.2.1⟩
      obtain ⟨F, hFcov⟩ := hKWcomp.elim_finite_subcover (fun y : Y ↦ (sep y).val.2)
        (fun y ↦ (sep y).property.2.1) hcov
      refine ⟨interior K ∩ ⋂ y ∈ F, (sep y).val.1, ⟨F, rfl⟩, fun z ⟨hzK, hzU⟩ ↦ ?_⟩
      by_contra hznotU
      obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.1 (hFcov ⟨interior_subset hzK, hznotU⟩)
      exact Set.disjoint_left.1 (sep y).property.2.2.2.2 (mem_iInter₂.1 hzU y hyF) hzy
  choose ℬx hℬxcnt hℬxopen hℬxsub using hloc_fc
  let ℬ : Set (Set X) := ⋃ x : X, ℬx x
  have hℬcnt : ℬ.Countable := countable_iUnion hℬxcnt
  have hℬbasis : IsTopologicalBasis ℬ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU ↦ ?_
    · intro B hB
      obtain ⟨x, hxB⟩ := mem_iUnion.1 hB
      exact (hℬxopen x B hxB).1
    · obtain ⟨B, hB, hBU⟩ := hℬxsub x U hU hx
      exact ⟨B, mem_iUnion.2 ⟨x, hB⟩, (hℬxopen x B hB).2, hBU⟩
  exact ⟨⟨ℬ, hℬcnt, hℬbasis.eq_generateFrom⟩⟩

/-- Every countable locally compact Hausdorff space is zero-dimensional. -/
theorem zeroDimensionalSpace_of_countable_of_locallyCompact_of_t2
    [Countable X] [LocallyCompactSpace X] [T2Space X] : ZeroDimensionalSpace X := by
  have : RegularSpace X := inferInstance
  have : SecondCountableTopology X := secondCountableTopology_of_countable_of_locallyCompact_of_t2
  have : NormalSpace X := inferInstance
  rw [zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.2) fun x U hx hU ↦ ?_
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    hU.isClosed_compl (disjoint_singleton_left.2 (not_not.2 hx))
  have hcnt : (range f).Countable := countable_range f
  have hIoo_uncountable : ¬ (Ioo (0 : ℝ) 1).Countable := by
    intro h
    have hcard := Cardinal.mk_Ioo_real (show (0 : ℝ) < 1 by norm_num)
    have hle := h.le_aleph0
    rw [hcard] at hle
    exact Cardinal.aleph0_lt_continuum.not_ge hle
  obtain ⟨r, hrIoo, hrnot⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ∉ range f := by
    by_contra hall
    push Not at hall
    exact hIoo_uncountable (hcnt.mono hall)
  refine ⟨f ⁻¹' Iio r, ⟨?_, isOpen_Iio.preimage f.continuous⟩, ?_, ?_⟩
  · have hEq : f ⁻¹' Iio r = f ⁻¹' Iic r := by
      ext y
      simp only [mem_preimage, mem_Iio, mem_Iic]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ hrnot ⟨y, hEq⟩⟩
    rw [hEq]
    exact isClosed_Iic.preimage f.continuous
  · simpa [hf0 (mem_singleton x)] using hrIoo.1
  · intro y hy
    by_contra hyU
    have hy1 : f y = 1 := hf1 hyU
    have : (1 : ℝ) < r := hy1 ▸ hy
    exact (lt_asymm this hrIoo.2).elim

/-- Every countable $T_1$ Noetherian Baire space is finite. -/
theorem finite_of_countable_of_t1_of_noetherian_of_baire
    [Countable X] [T1Space X] [NoetherianSpace X] [BaireSpace X] : Finite X := by
  let I : Set X := {x : X | IsOpen ({x} : Set X)}
  have hIdense : Dense I := by
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have : BaireSpace U := hU.isOpenEmbedding_subtypeVal.baireSpace
    have hcomp_dense : ∀ x : U, Dense (({x} : Set U)ᶜ) := fun x ↦ by
      rw [dense_iff_inter_open]
      intro V hV hVne
      by_contra hsub
      rw [Set.not_nonempty_iff_eq_empty] at hsub
      have hVx : V = {x} := by
        ext y
        constructor
        · intro hy
          by_contra hyx
          exact (eq_empty_iff_forall_notMem.1 hsub y) ⟨hy, hyx⟩
        · intro hy
          rw [mem_singleton_iff] at hy
          subst hy
          obtain ⟨z, hz⟩ := hVne
          by_contra hzx
          have : z ≠ y := fun h ↦ hzx (h ▸ hz)
          exact (eq_empty_iff_forall_notMem.1 hsub z) ⟨hz, this⟩
      have hxopenU : IsOpen ({x} : Set U) := hVx ▸ hV
      have hxopenX : IsOpen ({x.val} : Set X) := by
        have := hU.isOpenEmbedding_subtypeVal.isOpenMap ({x} : Set U) hxopenU
        simpa [image_singleton] using this
      exact (eq_empty_iff_forall_notMem.1 hdisj x.val) ⟨x.property, hxopenX⟩
    have hInter_dense : Dense (⋂ a : U, ({a} : Set U)ᶜ) :=
      dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) hcomp_dense
    have hInter_empty : (⋂ a : U, ({a} : Set U)ᶜ) = ∅ := by
      ext z
      simp
    rw [hInter_empty] at hInter_dense
    obtain ⟨u, hu⟩ := hUne
    have : (⟨u, hu⟩ : U) ∈ closure (∅ : Set U) := hInter_dense ⟨u, hu⟩
    simp at this
  have hIdisc : DiscreteTopology I := discreteTopology_iff_forall_isOpen.2 fun s ↦ by
    have hopenX : IsOpen (Subtype.val '' s) := by
      rw [isOpen_iff_forall_mem_open]
      rintro _ ⟨x, hxs, rfl⟩
      exact ⟨{x.val}, singleton_subset_iff.2 ⟨x, hxs, rfl⟩, x.property, rfl⟩
    rw [← Set.preimage_image_eq s Subtype.val_injective]
    exact hopenX.preimage continuous_subtype_val
  have hIfin : I.Finite :=
    (isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact I)).isCompact_univ.finite_of_discrete
      |> fun h ↦ by
        have : Finite I := Set.finite_univ_iff.1 h
        exact Set.toFinite I
  have hIclosed : IsClosed I := hIfin.isClosed
  have hIuniv : I = univ := by
    rw [← hIclosed.closure_eq, hIdense.closure_eq]
  rw [← Set.finite_univ_iff, ← hIuniv]
  exact hIfin

end NoetherianBaireCountable

end TopologyByExample
