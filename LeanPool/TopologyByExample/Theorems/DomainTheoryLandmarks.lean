/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DomainTheoryCore

/-!
# Landmark theorems in non-Hausdorff topology and domain theory

This file formalises seven classical and modern landmark theorems in non-Hausdorff topology
and domain theory on top of `TopologyByExample.Theorems.DomainTheoryCore`:

1. **Hofmann–Mislove theorem** (`hofmannMisloveEquiv`): in a sober space, the compact
   saturated subsets are in order-reversing bijection with the Scott-open filters of open sets.
2. **Hofmann–Lawson & Xi–Lawson / Xu–Shen–Xi–Zhao (2020) theorems**
   (`sober_coreCompact_iff_sober_locallyCompact`,
   `locallyCompactSpace_of_wellFiltered_of_coreCompact`,
   `soberSpace_of_wellFiltered_of_coreCompact`): every well-filtered core-compact space is
   locally compact, and if $T_0$ it is sober.
3. **Continuous and algebraic domain characterisations (Erné / Lawson / Scott)**
   (`cSpace_dSpace_iff_continuousDcpo_scott`, `bSpace_dSpace_iff_algebraicDcpo_scott`):
   $C$-spaces (resp. $B$-spaces) that are $d$-spaces are precisely the continuous (resp.
   algebraic) dcpos equipped with their Scott topology.
4. **Erné's ABC and Alexandrov–Kripke equivalences**
   (`alexandrovDiscrete_iff_tdSpace_and_cSpace`, `alexandrov_dSpace_iff_noStrictAscChain`,
   `alexandrov_noetherian_iff_finite_minimals`, `finite_iff_alexandrov_noetherian_dSpace`).
5. **Day–Kelly / Isbell exponentiability theorem**
   (`continuous_eval_scottOpens_of_coreCompact`, `curryOpensEquiv`,
   `coreCompactSpace_of_exponentiable_sierpinski`,
   `coreCompactSpace_iff_exponentiable_sierpinski`): a space is core-compact iff the
   Sierpiński space is exponentiable by it (with the Scott topology on its open-set lattice).
6. **Patch topology, stably compact spaces, and spectral duality (Nachbin / Hochster)**
   (`patchTopology_compact_t2`, `patchTopology_zeroDimensional`, `spectralSpace_iff_study`,
   `spectral_t1_iff_stone`, `stablyCompact_t1_iff_compact_t2`).
7. **Kleene fixed-point theorem on $d$-spaces** (`kleene_leastFixedPoint`): every continuous
   self-map of a $d$-space with a bottom element has a least pre-fixed (hence least fixed)
   point given by the supremum of the iterates of the bottom element.

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

/-! ### Shared helper lemmas -/

section Helpers

/-- Every finite subset of a nonempty directed set under a transitive relation has an upper bound
in the set. -/
private theorem exists_upper_bound_of_directedOn {α : Type*} {r : α → α → Prop}
    (hr : ∀ {a b c : α}, r a b → r b c → r a c)
    {𝒟 : Set α} (h𝒟ne : 𝒟.Nonempty) (h𝒟dir : DirectedOn r 𝒟)
    {s : Set α} (hs : s ⊆ 𝒟) (hsfin : s.Finite) :
    ∃ d ∈ 𝒟, ∀ a ∈ s, r a d := by
  classical
  have hfin : ∀ t : Finset α, (t : Set α) ⊆ 𝒟 → ∃ d ∈ 𝒟, ∀ a ∈ t, r a d := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨d₀, hd₀⟩ := h𝒟ne
      exact ⟨d₀, hd₀, by simp⟩
    | @insert a t _ ih =>
      intro ht
      obtain ⟨d₁, hd₁, ht₁⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a t)).trans ht)
      obtain ⟨d₂, hd₂, h1, h2⟩ := h𝒟dir d₁ hd₁ a (ht (Finset.mem_insert_self a t))
      refine ⟨d₂, hd₂, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hbt
      · exact h2
      · exact hr (ht₁ b hbt) h1
  obtain ⟨d, hd, hbound⟩ := hfin hsfin.toFinset fun a ha ↦ hs (hsfin.mem_toFinset.1 ha)
  exact ⟨d, hd, fun a ha ↦ hbound a (hsfin.mem_toFinset.2 ha)⟩

/-- In a well-filtered space, the intersection of any nonempty filtered family of compact
saturated sets is compact and saturated. -/
theorem isCompact_and_isSaturated_sInter_of_wellFiltered {X : Type u} [TopologicalSpace X]
    [WellFilteredSpace X] {𝒦 : Set (Set X)} (h𝒦ne : 𝒦.Nonempty) (h𝒦dir : DirectedOn (· ⊇ ·) 𝒦)
    (h𝒦 : ∀ K ∈ 𝒦, IsCompact K ∧ IsSaturated K) :
    IsCompact (⋂₀ 𝒦) ∧ IsSaturated (⋂₀ 𝒦) := by
  refine ⟨isCompact_iff_finite_subcover.2 fun U hU hcov ↦ ?_,
    isSaturated_sInter fun K hK ↦ (h𝒦 K hK).2⟩
  obtain ⟨K, hK, hKU⟩ := WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir h𝒦
    (⋃ i, U i) (isOpen_iUnion hU) hcov
  obtain ⟨t, ht⟩ := (h𝒦 K hK).1.elim_finite_subcover U hU hKU
  exact ⟨t, (sInter_subset_of_mem hK).trans ht⟩

end Helpers

/-! ### 1. Hofmann–Mislove theorem -/

section HofmannMislove

variable {X : Type u} [TopologicalSpace X]

/-- Predicate characterising a Scott-open filter of open subsets of `X`. -/
def IsScottOpenOpenFilter (ℱ : Set (Set X)) : Prop :=
  (∀ U ∈ ℱ, IsOpen U) ∧
  ℱ.Nonempty ∧
  (∀ U ∈ ℱ, ∀ V : Set X, IsOpen V → U ⊆ V → V ∈ ℱ) ∧
  (∀ U ∈ ℱ, ∀ V ∈ ℱ, U ∩ V ∈ ℱ) ∧
  (∀ 𝒟 : Set (Set X), 𝒟.Nonempty → DirectedOn (· ⊆ ·) 𝒟 →
    (∀ D ∈ 𝒟, IsOpen D) → ⋃₀ 𝒟 ∈ ℱ → ∃ D ∈ 𝒟, D ∈ ℱ)

/-- The subtype of Scott-open filters of open subsets of `X`. -/
abbrev ScottOpenOpenFilter (X : Type u) [TopologicalSpace X] : Type u :=
  {ℱ : Set (Set X) // IsScottOpenOpenFilter ℱ}

/-- The subtype of compact saturated subsets of `X`. -/
abbrev CompactSaturated (X : Type u) [TopologicalSpace X] : Type u :=
  {K : Set X // IsCompact K ∧ IsSaturated K}

/-- The open-neighbourhood filter `{U | IsOpen U ∧ K ⊆ U}` of a compact saturated set is a
Scott-open filter of open sets. -/
theorem isScottOpenOpenFilter_nhdsOpens (K : CompactSaturated X) :
    IsScottOpenOpenFilter {U : Set X | IsOpen U ∧ K.val ⊆ U} := by
  refine ⟨fun _ hU ↦ hU.1, ⟨univ, isOpen_univ, subset_univ _⟩,
    fun _ hU _ hV hUV ↦ ⟨hV, hU.2.trans hUV⟩,
    fun _ hU _ hV ↦ ⟨hU.1.inter hV.1, subset_inter hU.2 hV.2⟩, ?_⟩
  intro 𝒟 h𝒟ne h𝒟dir h𝒟open hcov
  have hKcov : K.val ⊆ ⋃ D ∈ 𝒟, D := by
    simpa [sUnion_eq_biUnion] using hcov.2
  obtain ⟨𝒢, h𝒢sub, h𝒢fin, hKsub⟩ :=
    K.property.1.elim_finite_subcover_image (fun D hD ↦ h𝒟open D hD) hKcov
  obtain ⟨D, hD𝒟, hDbound⟩ :=
    exists_upper_bound_of_directedOn (fun h1 h2 ↦ h1.trans h2) h𝒟ne h𝒟dir h𝒢sub h𝒢fin
  refine ⟨D, hD𝒟, h𝒟open D hD𝒟, hKsub.trans (iUnion₂_subset hDbound)⟩

/-- **Hofmann–Mislove theorem**: in a sober space, `K ↦ {U | IsOpen U ∧ K.val ⊆ U}` and
`ℱ ↦ ⋂₀ ℱ.val` form a bijection between compact saturated subsets and Scott-open filters of
open sets. -/
def hofmannMisloveEquiv [SoberSpace X] : CompactSaturated X ≃ ScottOpenOpenFilter X where
  toFun K := ⟨{U : Set X | IsOpen U ∧ K.val ⊆ U}, isScottOpenOpenFilter_nhdsOpens K⟩
  invFun ℱ :=
    let h := hofmannMislove_sInter_compact_and_mem ℱ.property.1 ℱ.property.2.1
      ℱ.property.2.2.1 ℱ.property.2.2.2.1 ℱ.property.2.2.2.2
    ⟨⋂₀ ℱ.val, h.1, h.2.1⟩
  left_inv K := Subtype.ext K.property.2
  right_inv ℱ := by
    apply Subtype.ext
    ext U
    have h := hofmannMislove_sInter_compact_and_mem ℱ.property.1 ℱ.property.2.1
      ℱ.property.2.2.1 ℱ.property.2.2.2.1 ℱ.property.2.2.2.2
    exact ⟨fun ⟨hU, hsub⟩ ↦ h.2.2 U hU hsub, fun hU ↦ ⟨ℱ.property.1 U hU, sInter_subset_of_mem hU⟩⟩

/-- The forward Hofmann–Mislove map is order-reversing. -/
theorem hofmannMisloveEquiv_subset_iff [SoberSpace X] (K₁ K₂ : CompactSaturated X) :
    K₁.val ⊆ K₂.val ↔ (hofmannMisloveEquiv K₂).val ⊆ (hofmannMisloveEquiv K₁).val := by
  constructor
  · intro h U ⟨hU, hK₂U⟩
    exact ⟨hU, h.trans hK₂U⟩
  · intro h
    rw [← K₁.property.2, ← K₂.property.2]
    exact sInter_subset_sInter h

/-- The inverse Hofmann–Mislove map is order-reversing. -/
theorem hofmannMisloveEquiv_symm_subset_iff [SoberSpace X] (ℱ₁ ℱ₂ : ScottOpenOpenFilter X) :
    ℱ₁.val ⊆ ℱ₂.val ↔ (hofmannMisloveEquiv.symm ℱ₂).val ⊆ (hofmannMisloveEquiv.symm ℱ₁).val := by
  constructor
  · intro h
    exact sInter_subset_sInter h
  · intro h
    have hiff := hofmannMisloveEquiv_subset_iff (hofmannMisloveEquiv.symm ℱ₂)
      (hofmannMisloveEquiv.symm ℱ₁)
    simpa using hiff.1 h

end HofmannMislove

/-! ### 2. Hofmann–Lawson and Xi–Lawson / Xu–Shen–Xi–Zhao (2020) theorems -/

section HofmannXiLawson

variable {X : Type u} [TopologicalSpace X]

/-- **Hofmann–Lawson equivalence**: for sober spaces, core-compactness and local compactness
coincide. -/
theorem sober_coreCompact_iff_sober_locallyCompact :
    (SoberSpace X ∧ CoreCompactSpace X) ↔ (SoberSpace X ∧ LocallyCompactSpace X) :=
  ⟨fun ⟨hS, _⟩ ↦ ⟨hS, locallyCompactSpace_of_sober_of_coreCompact⟩,
   fun ⟨hS, _⟩ ↦ ⟨hS, coreCompactSpace_of_locallyCompactSpace⟩⟩

/-- Key Xi–Lawson / Xu–Shen–Xi–Zhao lemma: in a well-filtered space, if `U : ℕ → Set X` is a
sequence of open sets with `WayBelowOpen (U (n + 1)) (U n)` for all `n`, then any open set
containing `⋂ n, U n` already contains some `U n`. -/
private theorem exists_subset_of_iInter_wayBelowOpen_subset [WellFilteredSpace X]
    {U : ℕ → Set X} (hUopen : ∀ n, IsOpen (U n)) (hwb : ∀ n, WayBelowOpen (U (n + 1)) (U n))
    {O : Set X} (hO : IsOpen O) (hsub : (⋂ n, U n) ⊆ O) :
    ∃ n : ℕ, U n ⊆ O := by
  have hanti : Antitone U := antitone_nat_of_succ_le fun n ↦ (hwb n).1
  by_contra hnot
  push Not at hnot
  have hmeetO : ∀ n : ℕ, (Oᶜ ∩ U n).Nonempty := fun n ↦ by
    obtain ⟨x, hxU, hxO⟩ := not_subset.1 (hnot n)
    exact ⟨x, hxO, hxU⟩
  let P : Set (Set X) := {F : Set X | F ⊆ Oᶜ ∧ IsClosed F ∧ ∀ n : ℕ, (F ∩ U n).Nonempty}
  have hOP : Oᶜ ∈ P := ⟨subset_rfl, hO.isClosed_compl, hmeetO⟩
  have hchain : ∀ c ⊆ P, IsChain (· ⊇ ·) c → ∃ lb ∈ P, ∀ C ∈ c, lb ⊆ C := by
    intro c hc hch
    by_cases hcne : c.Nonempty
    · refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun C hC ↦ (hc hC).2.1, fun n ↦ ?_⟩,
        fun C hC ↦ sInter_subset_of_mem hC⟩
      · obtain ⟨C₀, hC₀⟩ := hcne
        exact (sInter_subset_of_mem hC₀).trans (hc hC₀).1
      · by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcov : U n ⊆ ⋃₀ ((fun C : Set X ↦ Cᶜ) '' c) := by
          intro x hxU
          have hxnot : x ∉ ⋂₀ c := fun hxinter ↦ by
            have : x ∈ ⋂₀ c ∩ U n := ⟨hxinter, hxU⟩
            rw [hempty] at this
            exact this
          rw [mem_sInter] at hxnot
          push Not at hxnot
          obtain ⟨C, hCc, hxC⟩ := hxnot
          exact mem_sUnion.2 ⟨Cᶜ, ⟨C, hCc, rfl⟩, hxC⟩
        have hopen_img : ∀ W ∈ (fun C : Set X ↦ Cᶜ) '' c, IsOpen W := by
          rintro _ ⟨C, hCc, rfl⟩
          exact (hc hCc).2.1.isOpen_compl
        obtain ⟨𝒢, h𝒢sub, h𝒢fin, hUcov⟩ := (hwb n).2 _ hopen_img hcov
        have h𝒢dir : DirectedOn (· ⊆ ·) ((fun C : Set X ↦ Cᶜ) '' c) := by
          rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩
          rcases hch.total hC₁ hC₂ with h12 | h21
          · exact ⟨C₂ᶜ, ⟨C₂, hC₂, rfl⟩, compl_subset_compl.2 h12, subset_rfl⟩
          · exact ⟨C₁ᶜ, ⟨C₁, hC₁, rfl⟩, subset_rfl, compl_subset_compl.2 h21⟩
        obtain ⟨_, ⟨C_min, hCmin, rfl⟩, hbound⟩ :=
          exists_upper_bound_of_directedOn (fun h1 h2 ↦ h1.trans h2) (hcne.image _) h𝒢dir
            h𝒢sub h𝒢fin
        obtain ⟨x, hxCmin, hxU⟩ := (hc hCmin).2.2 (n + 1)
        obtain ⟨W, hW𝒢, hxW⟩ := mem_sUnion.1 (hUcov hxU)
        exact hbound W hW𝒢 hxW hxCmin
    · rw [Set.not_nonempty_iff_eq_empty] at hcne
      exact ⟨Oᶜ, hOP, by simp [hcne]⟩
  obtain ⟨A, _, hAmin⟩ := zorn_superset_nonempty P (fun c hc hch _ ↦ hchain c hc hch.symm) Oᶜ hOP
  have hAP : A ∈ P := hAmin.prop
  have hmin_open : ∀ W : Set X, IsOpen W → (A ∩ W).Nonempty → ∃ N : ℕ, A ∩ U N ⊆ W := by
    intro W hW ⟨x₀, hx₀A, hx₀W⟩
    by_contra hall
    push Not at hall
    have hmeet : ∀ n : ℕ, ((A ∩ Wᶜ) ∩ U n).Nonempty := fun n ↦ by
      obtain ⟨x, ⟨hxA, hxU⟩, hxW⟩ := not_subset.1 (hall n)
      exact ⟨x, ⟨hxA, hxW⟩, hxU⟩
    have hmem : A ∩ Wᶜ ∈ P :=
      ⟨inter_subset_left.trans hAP.1, hAP.2.1.inter hW.isClosed_compl, hmeet⟩
    have hEq : A ∩ Wᶜ = A := (hAmin.eq_of_ge hmem inter_subset_left).symm
    have : x₀ ∈ A ∩ Wᶜ := hEq.symm ▸ hx₀A
    exact this.2 hx₀W
  choose a haA haU using hAP.2.2
  let T : ℕ → Set X := fun m ↦ {x : X | ∃ k : ℕ, m ≤ k ∧ x = a k}
  have hTcomp : ∀ m : ℕ, IsCompact (T m) := by
    intro m
    classical
    refine isCompact_iff_finite_subcover.2 fun {ι} W hW hcov ↦ ?_
    have ham : a m ∈ T m := ⟨m, le_rfl, rfl⟩
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcov ham)
    obtain ⟨N, hN⟩ := hmin_open (W i₀) (hW i₀) ⟨a m, haA m, hi₀⟩
    have hidx : ∀ k : ℕ, m ≤ k → ∃ i : ι, a k ∈ W i := fun k hmk ↦
      mem_iUnion.1 (hcov ⟨k, hmk, rfl⟩)
    let M : ℕ := max m N
    let s : Finset ℕ := Finset.Ico m M
    let chooseIdx : ∀ k ∈ s, ι := fun k hk ↦ (hidx k (Finset.mem_Ico.1 hk).1).choose
    let t : Finset ι := insert i₀ (s.attach.image fun k ↦ chooseIdx k.val k.property)
    refine ⟨t, ?_⟩
    rintro _ ⟨k, hmk, rfl⟩
    by_cases hk : k < M
    · have hks : k ∈ s := Finset.mem_Ico.2 ⟨hmk, hk⟩
      have hmem : chooseIdx k hks ∈ t :=
        Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨k, hks⟩, Finset.mem_attach _ _, rfl⟩)
      exact mem_iUnion₂.2 ⟨chooseIdx k hks, hmem, (hidx k hmk).choose_spec⟩
    · have hNk : N ≤ k := (le_max_right m N).trans (Nat.le_of_not_lt hk)
      have haN : a k ∈ A ∩ U N := ⟨haA k, hanti hNk (haU k)⟩
      exact mem_iUnion₂.2 ⟨i₀, Finset.mem_insert_self i₀ _, hN haN⟩
  let K : ℕ → Set X := fun m ↦ saturation (T m)
  have hKanti : Antitone K := fun m n hmn x hx ↦ by
    obtain ⟨y, ⟨k, hnk, rfl⟩, hyx⟩ := mem_saturation_iff.1 hx
    exact mem_saturation_iff.2 ⟨a k, ⟨k, hmn.trans hnk, rfl⟩, hyx⟩
  have hKsubU : ∀ m : ℕ, K m ⊆ U m := by
    intro m x hx
    obtain ⟨y, ⟨k, hmk, rfl⟩, hyx⟩ := mem_saturation_iff.1 hx
    exact specLE_iff_forall_isOpen.1 hyx (U m) (hUopen m) (hanti hmk (haU k))
  let 𝒦 : Set (Set X) := range K
  have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨K (max m n), ⟨max m n, rfl⟩, hKanti (le_max_left m n), hKanti (le_max_right m n)⟩
  have h𝒦prop : ∀ C ∈ 𝒦, IsCompact C ∧ IsSaturated C := by
    rintro _ ⟨m, rfl⟩
    exact ⟨IsCompact.saturation (hTcomp m), isSaturated_saturation (T m)⟩
  have h𝒦sub : ⋂₀ 𝒦 ⊆ O := by
    intro x hx
    refine hsub (mem_iInter.2 fun m ↦ hKsubU m (hx (K m) ⟨m, rfl⟩))
  obtain ⟨_, ⟨m, rfl⟩, hmO⟩ :=
    WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 ⟨K 0, 0, rfl⟩ h𝒦dir h𝒦prop O hO h𝒦sub
  have hamK : a m ∈ K m := subset_saturation (T m) ⟨m, le_rfl, rfl⟩
  exact hAP.1 (haA m) (hmO hamK)

/-- **Xi–Lawson / Xu–Shen–Xi–Zhao (2020) local compactness theorem**: every well-filtered
core-compact space is locally compact. -/
theorem locallyCompactSpace_of_wellFiltered_of_coreCompact [WellFilteredSpace X]
    [CoreCompactSpace X] : LocallyCompactSpace X where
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
    have hKcomp : IsCompact (⋂ n : ℕ, (Wseq n).val) := by
      refine isCompact_iff_finite_subcover.2 fun {ι} W hW hcov ↦ ?_
      obtain ⟨n, hn⟩ := exists_subset_of_iInter_wayBelowOpen_subset (fun k ↦ (Wseq k).property.1)
        hstep_wb (isOpen_iUnion hW) hcov
      have hcov' : (Wseq n).val ⊆ ⋃₀ (range W) := by
        simpa [sUnion_range] using hn
      obtain ⟨𝒢, h𝒢sub, h𝒢fin, hcov1⟩ :=
        (hstep_wb n).2 (range W) (by rintro _ ⟨i, rfl⟩; exact hW i) hcov'
      classical
      have hpick : ∀ G : 𝒢, ∃ i : ι, W i = G.val := fun G ↦ h𝒢sub G.property
      choose idx hidx using hpick
      let t : Finset ι :=
        (h𝒢fin.toFinset.attach.image fun G ↦ idx ⟨G.val, h𝒢fin.mem_toFinset.1 G.property⟩)
      refine ⟨t, fun y hy ↦ ?_⟩
      obtain ⟨G, hG𝒢, hyG⟩ := mem_sUnion.1 (hcov1 (mem_iInter.1 hy (n + 1)))
      have hi : idx ⟨G, hG𝒢⟩ ∈ t :=
        Finset.mem_image.2 ⟨⟨G, h𝒢fin.mem_toFinset.2 hG𝒢⟩, Finset.mem_attach _ _, rfl⟩
      exact mem_iUnion₂.2 ⟨idx ⟨G, hG𝒢⟩, hi, (hidx ⟨G, hG𝒢⟩).symm ▸ hyG⟩
    refine ⟨⋂ n : ℕ, (Wseq n).val, ?_, ?_, hKcomp⟩
    · refine mem_nhds_iff.2 ⟨V₀, ?_, hV₀, hxV₀⟩
      intro y hyV₀
      exact mem_iInter.2 fun n ↦ (Wseq n).property.2.1 hyV₀
    · exact (iInter_subset (fun n ↦ (Wseq n).val) 0).trans hUn

/-- **Xi–Lawson / Xu–Shen–Xi–Zhao (2020) theorem**: every well-filtered $T_0$ core-compact space
is sober. -/
theorem soberSpace_of_wellFiltered_of_coreCompact [T0Space X] [WellFilteredSpace X]
    [CoreCompactSpace X] : SoberSpace X :=
  have : LocallyCompactSpace X := locallyCompactSpace_of_wellFiltered_of_coreCompact
  soberSpace_of_wellFiltered_of_locallyCompact

end HofmannXiLawson

/-! ### 3. Continuous and algebraic domain characterisations (Erné / Lawson / Scott) -/

section ContinuousAlgebraicDomains

variable {X : Type u} [TopologicalSpace X]

/-- The order-theoretic way-below relation `x ≪ y` in the specialisation preorder of `X`:
for every nonempty directed set `D` with least upper bound `s` above `y`, some element of `D`
lies above `x`. -/
def SpecWayBelow (x y : X) : Prop :=
  ∀ D : Set X, D.Nonempty → DirectedOn SpecLE D → ∀ s : X, IsSpecLUB D s → SpecLE y s →
    ∃ d ∈ D, SpecLE x d

/-- `SpecWayBelow x y` implies `SpecLE x y`. -/
theorem SpecWayBelow.specLE {x y : X} (h : SpecWayBelow x y) : SpecLE x y := by
  have hdir : DirectedOn SpecLE ({y} : Set X) := by
    intro a ha b hb
    rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb]
    exact ⟨y, rfl, specLE_refl y, specLE_refl y⟩
  have hlub : IsSpecLUB ({y} : Set X) y :=
    ⟨fun d hd ↦ by rw [mem_singleton_iff.1 hd]; exact specLE_refl y, fun u hu ↦ hu y rfl⟩
  obtain ⟨d, hd, hxd⟩ := h {y} (singleton_nonempty y) hdir y hlub (specLE_refl y)
  rwa [mem_singleton_iff.1 hd] at hxd

/-- Monotonicity of `SpecWayBelow` in both arguments. -/
theorem SpecWayBelow.mono {x' x y y' : X} (hx : SpecLE x' x) (h : SpecWayBelow x y)
    (hy : SpecLE y y') : SpecWayBelow x' y' :=
  fun D hDne hDdir s hs hy's ↦ by
    obtain ⟨d, hd, hxd⟩ := h D hDne hDdir s hs (hy.trans hy's)
    exact ⟨d, hd, hx.trans hxd⟩

/-- `X` is a dcpo under its specialisation order: it is $T_0$ and every nonempty directed subset
has a specialisation least upper bound. -/
def IsSpecDcpo (X : Type u) [TopologicalSpace X] : Prop :=
  T0Space X ∧ ∀ D : Set X, D.Nonempty → DirectedOn SpecLE D → ∃ s : X, IsSpecLUB D s

/-- `X` is a continuous dcpo under its specialisation order: it is a dcpo and for every `x`,
`{y | SpecWayBelow y x}` is nonempty, directed, and has `x` as its least upper bound. -/
def IsContinuousDcpo (X : Type u) [TopologicalSpace X] : Prop :=
  IsSpecDcpo X ∧ ∀ x : X,
    ({y : X | SpecWayBelow y x}).Nonempty ∧
    DirectedOn SpecLE {y : X | SpecWayBelow y x} ∧
    IsSpecLUB {y : X | SpecWayBelow y x} x

/-- `X` is an algebraic dcpo under its specialisation order: it is a dcpo and for every `x`,
the compact elements `{y | SpecWayBelow y y ∧ SpecLE y x}` below `x` form a nonempty directed
set with least upper bound `x`. -/
def IsAlgebraicDcpo (X : Type u) [TopologicalSpace X] : Prop :=
  IsSpecDcpo X ∧ ∀ x : X,
    ({y : X | SpecWayBelow y y ∧ SpecLE y x}).Nonempty ∧
    DirectedOn SpecLE {y : X | SpecWayBelow y y ∧ SpecLE y x} ∧
    IsSpecLUB {y : X | SpecWayBelow y y ∧ SpecLE y x} x

/-- A dcpo equipped with its Scott topology is a $d$-space. -/
private theorem dSpace_of_isSpecDcpo_of_scott (hdcpo : IsSpecDcpo X) [ScottTopologySpace X] :
    DSpace X where
  t0 := hdcpo.1
  exists_lub_and_mem_closure D hDne hDdir := by
    obtain ⟨s, hs⟩ := hdcpo.2 D hDne hDdir
    refine ⟨s, hs, mem_closure_iff.2 fun U hU hsU ↦ ?_⟩
    have hUscott := (ScottTopologySpace.isOpen_iff_isScottOpenSpec U).1 hU
    obtain ⟨d, hdD, hdU⟩ := hUscott.2 D hDne hDdir s hs hsU
    exact ⟨d, hdU, hdD⟩

/-- Interpolation of `SpecWayBelow` in a continuous dcpo. -/
private theorem specWayBelow_interpolate (hcont : IsContinuousDcpo X) {y x : X}
    (hyx : SpecWayBelow y x) : ∃ z : X, SpecWayBelow y z ∧ SpecWayBelow z x := by
  let I : Set X := {w : X | ∃ z : X, SpecWayBelow w z ∧ SpecWayBelow z x}
  have hIne : I.Nonempty := by
    obtain ⟨z, hzx⟩ := (hcont.2 x).1
    obtain ⟨w, hwz⟩ := (hcont.2 z).1
    exact ⟨w, z, hwz, hzx⟩
  have hIdir : DirectedOn SpecLE I := by
    rintro w₁ ⟨z₁, hw₁, hz₁⟩ w₂ ⟨z₂, hw₂, hz₂⟩
    obtain ⟨z₃, hz₃, h1, h2⟩ := (hcont.2 x).2.1 z₁ hz₁ z₂ hz₂
    obtain ⟨w₃, hw₃, h3, h4⟩ :=
      (hcont.2 z₃).2.1 w₁ (hw₁.mono (specLE_refl _) h1) w₂ (hw₂.mono (specLE_refl _) h2)
    exact ⟨w₃, ⟨z₃, hw₃, hz₃⟩, h3, h4⟩
  have hIlub : IsSpecLUB I x := by
    refine ⟨?_, ?_⟩
    · rintro w ⟨z, hwz, hzx⟩
      exact hwz.specLE.trans hzx.specLE
    · intro u hu
      refine (hcont.2 x).2.2.2 u fun z hzx ↦ ?_
      exact (hcont.2 z).2.2.2 u fun w hwz ↦ hu w ⟨z, hwz, hzx⟩
  obtain ⟨w, ⟨z, hwz, hzx⟩, hyw⟩ := hyx I hIne hIdir x hIlub (specLE_refl x)
  exact ⟨z, hwz.mono hyw (specLE_refl z), hzx⟩

/-- In a $C$-space that is a $d$-space, `SpecWayBelow y x` holds iff
`x ∈ interior (saturation {y})`. -/
theorem specWayBelow_iff_mem_interior_saturation [CSpace X] [DSpace X] {y x : X} :
    SpecWayBelow y x ↔ x ∈ interior (saturation ({y} : Set X)) := by
  have : T0Space X := DSpace.t0
  constructor
  · intro hyx
    let Dx : Set X := {z : X | x ∈ interior (saturation ({z} : Set X))}
    have hDxne : Dx.Nonempty := by
      obtain ⟨z, _, hz⟩ := CSpace.exists_mem_interior_saturation univ isOpen_univ x trivial
      exact ⟨z, hz⟩
    have hDxdir : DirectedOn SpecLE Dx := by
      intro z₁ hz₁ z₂ hz₂
      have hopen : IsOpen (interior (saturation ({z₁} : Set X)) ∩
          interior (saturation ({z₂} : Set X))) := isOpen_interior.inter isOpen_interior
      obtain ⟨z₃, ⟨h1, h2⟩, hz₃⟩ :=
        CSpace.exists_mem_interior_saturation _ hopen x ⟨hz₁, hz₂⟩
      refine ⟨z₃, hz₃, ?_, ?_⟩
      · simpa [saturation_singleton_eq] using interior_subset h1
      · simpa [saturation_singleton_eq] using interior_subset h2
    have hDxlub : IsSpecLUB Dx x := by
      refine ⟨fun z hz ↦ by simpa [saturation_singleton_eq] using interior_subset hz, fun u hu ↦ ?_⟩
      by_contra hnot
      obtain ⟨z, hzu, hzint⟩ :=
        CSpace.exists_mem_interior_saturation _ isClosed_closure.isOpen_compl x hnot
      exact hzu (hu z hzint)
    obtain ⟨z, hzDx, hyz⟩ := hyx Dx hDxne hDxdir x hDxlub (specLE_refl x)
    have hsub : saturation ({z} : Set X) ⊆ saturation ({y} : Set X) := by
      intro w hw
      simp only [saturation_singleton_eq, mem_ofPred_eq] at hw ⊢
      exact hyz.trans hw
    exact interior_mono hsub hzDx
  · intro hxint D hDne hDdir s hs hxs
    obtain ⟨s', hs', hs'cl⟩ := DSpace.exists_lub_and_mem_closure D hDne hDdir
    have hEq : s = s' := hs.eq hs'
    have hsint : s' ∈ interior (saturation ({y} : Set X)) :=
      specLE_iff_forall_isOpen.1 (hEq ▸ hxs) _ isOpen_interior hxint
    obtain ⟨d, hdint, hdD⟩ := mem_closure_iff.1 hs'cl _ isOpen_interior hsint
    exact ⟨d, hdD, by simpa [saturation_singleton_eq] using interior_subset hdint⟩

/-- **Continuous domain characterisation (Erné / Lawson / Scott)**: a topological space is a
$C$-space and a $d$-space iff it is a continuous dcpo equipped with its Scott topology. -/
theorem cSpace_dSpace_iff_continuousDcpo_scott :
    (CSpace X ∧ DSpace X) ↔ (IsContinuousDcpo X ∧ ScottTopologySpace X) := by
  constructor
  · rintro ⟨hC, hD⟩
    have : T0Space X := hD.t0
    refine ⟨⟨⟨hD.t0, fun D hDne hDdir ↦ ?_⟩, fun x ↦ ?_⟩, scottTopologySpace_of_cSpace_of_dSpace⟩
    · obtain ⟨s, hs, _⟩ := hD.exists_lub_and_mem_closure D hDne hDdir
      exact ⟨s, hs⟩
    · have hEq : {y : X | SpecWayBelow y x} = {y : X | x ∈ interior (saturation ({y} : Set X))} :=
        Set.ext fun _ ↦ specWayBelow_iff_mem_interior_saturation
      rw [hEq]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨y, _, hy⟩ := CSpace.exists_mem_interior_saturation univ isOpen_univ x trivial
        exact ⟨y, hy⟩
      · intro z₁ hz₁ z₂ hz₂
        have hopen : IsOpen (interior (saturation ({z₁} : Set X)) ∩
            interior (saturation ({z₂} : Set X))) := isOpen_interior.inter isOpen_interior
        obtain ⟨z₃, ⟨h1, h2⟩, hz₃⟩ :=
          CSpace.exists_mem_interior_saturation _ hopen x ⟨hz₁, hz₂⟩
        refine ⟨z₃, hz₃, ?_, ?_⟩
        · simpa [saturation_singleton_eq] using interior_subset h1
        · simpa [saturation_singleton_eq] using interior_subset h2
      · refine ⟨fun z hz ↦ by simpa [saturation_singleton_eq] using interior_subset hz,
          fun u hu ↦ ?_⟩
        by_contra hnot
        obtain ⟨z, hzu, hzint⟩ :=
          CSpace.exists_mem_interior_saturation _ isClosed_closure.isOpen_compl x hnot
        exact hzu (hu z hzint)
  · rintro ⟨hcont, hscott⟩
    refine ⟨⟨fun U hU x hxU ↦ ?_⟩, dSpace_of_isSpecDcpo_of_scott hcont.1⟩
    have hUscott := (hscott.isOpen_iff_isScottOpenSpec U).1 hU
    obtain ⟨y, hyx, hyU⟩ :=
      hUscott.2 {y : X | SpecWayBelow y x} (hcont.2 x).1 (hcont.2 x).2.1 x (hcont.2 x).2.2 hxU
    have hWopen : IsOpen {z : X | SpecWayBelow y z} := by
      rw [hscott.isOpen_iff_isScottOpenSpec]
      refine ⟨isSaturated_iff_forall_specLE.2 fun a ha b hab ↦ ha.mono (specLE_refl y) hab,
        fun D hDne hDdir s hs hys ↦ ?_⟩
      obtain ⟨w, hyw, hws⟩ := specWayBelow_interpolate hcont hys
      obtain ⟨d, hdD, hwd⟩ := hws D hDne hDdir s hs (specLE_refl s)
      exact ⟨d, hdD, hyw.mono (specLE_refl y) hwd⟩
    have hWsub : {z : X | SpecWayBelow y z} ⊆ saturation ({y} : Set X) := fun z hz ↦ by
      simpa [saturation_singleton_eq] using hz.specLE
    exact ⟨y, hyU, interior_maximal hWsub hWopen hyx⟩

/-- **Algebraic domain characterisation (Erné / Lawson / Scott)**: a topological space is a
$B$-space and a $d$-space iff it is an algebraic dcpo equipped with its Scott topology. -/
theorem bSpace_dSpace_iff_algebraicDcpo_scott :
    (BSpace X ∧ DSpace X) ↔ (IsAlgebraicDcpo X ∧ ScottTopologySpace X) := by
  constructor
  · rintro ⟨hB, hD⟩
    have : CSpace X := cSpace_of_bSpace
    have : T0Space X := hD.t0
    have hcomp_iff : ∀ y : X, SpecWayBelow y y ↔ IsOpen (saturation ({y} : Set X)) := by
      intro y
      rw [specWayBelow_iff_mem_interior_saturation]
      constructor
      · intro hyint
        have hsub : saturation ({y} : Set X) ⊆ interior (saturation ({y} : Set X)) := fun z hz ↦ by
          have hyz : SpecLE y z := by simpa [saturation_singleton_eq] using hz
          exact specLE_iff_forall_isOpen.1 hyz _ isOpen_interior hyint
        rw [← subset_antisymm interior_subset hsub]
        exact isOpen_interior
      · intro hopen
        rw [hopen.interior_eq]
        exact mem_saturation_singleton y
    refine ⟨⟨⟨hD.t0, fun D hDne hDdir ↦ ?_⟩, fun x ↦ ?_⟩, scottTopologySpace_of_cSpace_of_dSpace⟩
    · obtain ⟨s, hs, _⟩ := hD.exists_lub_and_mem_closure D hDne hDdir
      exact ⟨s, hs⟩
    · have hEq : {y : X | SpecWayBelow y y ∧ SpecLE y x} =
          {y : X | IsOpen (saturation ({y} : Set X)) ∧ x ∈ saturation ({y} : Set X)} := by
        ext y
        simp [hcomp_iff y, saturation_singleton_eq]
      rw [hEq]
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨y, _, hopen, hmem⟩ := BSpace.exists_open_saturation univ isOpen_univ x trivial
        exact ⟨y, hopen, hmem⟩
      · rintro y₁ ⟨h1open, h1mem⟩ y₂ ⟨h2open, h2mem⟩
        obtain ⟨z, ⟨hz1, hz2⟩, hzopen, hzmem⟩ :=
          BSpace.exists_open_saturation _ (h1open.inter h2open) x ⟨h1mem, h2mem⟩
        refine ⟨z, ⟨hzopen, hzmem⟩, ?_, ?_⟩
        · simpa [saturation_singleton_eq] using hz1
        · simpa [saturation_singleton_eq] using hz2
      · refine ⟨fun y hy ↦ by simpa [saturation_singleton_eq] using hy.2, fun u hu ↦ ?_⟩
        by_contra hnot
        obtain ⟨y, hyu, hyopen, hymem⟩ :=
          BSpace.exists_open_saturation _ isClosed_closure.isOpen_compl x hnot
        exact hyu (hu y ⟨hyopen, hymem⟩)
  · rintro ⟨halg, hscott⟩
    refine ⟨⟨fun U hU x hxU ↦ ?_⟩, dSpace_of_isSpecDcpo_of_scott halg.1⟩
    have hUscott := (hscott.isOpen_iff_isScottOpenSpec U).1 hU
    obtain ⟨y, ⟨hycomp, hyx⟩, hyU⟩ :=
      hUscott.2 {y : X | SpecWayBelow y y ∧ SpecLE y x} (halg.2 x).1 (halg.2 x).2.1 x
        (halg.2 x).2.2 hxU
    have hyopen : IsOpen (saturation ({y} : Set X)) := by
      rw [hscott.isOpen_iff_isScottOpenSpec]
      refine ⟨isSaturated_saturation {y}, fun D hDne hDdir s hs hys ↦ ?_⟩
      have hys' : SpecLE y s := by simpa [saturation_singleton_eq] using hys
      obtain ⟨d, hdD, hyd⟩ := hycomp D hDne hDdir s hs hys'
      exact ⟨d, hdD, by simpa [saturation_singleton_eq] using hyd⟩
    exact ⟨y, hyU, hyopen, by simpa [saturation_singleton_eq] using hyx⟩

end ContinuousAlgebraicDomains

/-! ### 4. Erné's ABC and Alexandrov–Kripke equivalences -/

section AlexandrovKripke

variable {X : Type u} [TopologicalSpace X]

/-- **Erné's ABC equivalence**: a $T_0$ space is Alexandrov-discrete iff it is both $T_D$ and a
$C$-space. -/
theorem alexandrovDiscrete_iff_tdSpace_and_cSpace [T0Space X] :
    AlexandrovDiscrete X ↔ TDSpace X ∧ CSpace X :=
  ⟨fun _ ↦
      have : BSpace X := bSpace_of_alexandrovDiscrete
      ⟨tdSpace_of_alexandrovDiscrete, cSpace_of_bSpace⟩,
   fun ⟨_, _⟩ ↦ alexandrovDiscrete_of_tdSpace_of_cSpace⟩

/-- **Alexandrov $d$-space equivalence**: a $T_0$ Alexandrov-discrete space is a $d$-space iff
its specialisation order admits no strictly ascending $\omega$-chain. -/
theorem alexandrov_dSpace_iff_noStrictAscChain [T0Space X] [AlexandrovDiscrete X] :
    DSpace X ↔ ¬ ∃ f : ℕ → X, ∀ n, SpecLE (f n) (f (n + 1)) ∧ f n ≠ f (n + 1) := by
  have hopen_sat : ∀ x : X, IsOpen (saturation ({x} : Set X)) := fun x ↦
    isOpen_sInter fun _ hW ↦ hW.1
  constructor
  · rintro hD ⟨f, hf⟩
    have hmono : ∀ {m n : ℕ}, m ≤ n → SpecLE (f m) (f n) := by
      intro m n hmn
      induction hmn with
      | refl => exact specLE_refl _
      | step _ ih => exact ih.trans (hf _).1
    let D : Set X := range f
    have hDdir : DirectedOn SpecLE D := by
      rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨f (max m n), ⟨max m n, rfl⟩, hmono (le_max_left m n), hmono (le_max_right m n)⟩
    obtain ⟨s, hs, hscl⟩ := hD.exists_lub_and_mem_closure D ⟨f 0, 0, rfl⟩ hDdir
    obtain ⟨_, hmem, ⟨k, rfl⟩⟩ :=
      mem_closure_iff.1 hscl (saturation ({s} : Set X)) (hopen_sat s) (mem_saturation_singleton s)
    have hsk : SpecLE s (f k) := by simpa [saturation_singleton_eq] using hmem
    have hk1s : SpecLE (f (k + 1)) s := hs.1 _ ⟨k + 1, rfl⟩
    have hEq : f (k + 1) = f k := SpecLE.antisymm (hk1s.trans hsk) (hf k).1
    exact (hf k).2 hEq.symm
  · intro hno
    refine ⟨inferInstance, fun D hDne hDdir ↦ ?_⟩
    have hex_max : ∃ s ∈ D, ∀ d ∈ D, SpecLE d s := by
      by_contra hnomax
      push Not at hnomax
      have hstep : ∀ x : D, ∃ y : D, SpecLE x.val y.val ∧ x.val ≠ y.val := by
        intro x
        obtain ⟨d, hdD, hnotle⟩ := hnomax x.val x.property
        obtain ⟨z, hzD, hxz, hdz⟩ := hDdir x.val x.property d hdD
        refine ⟨⟨z, hzD⟩, hxz, fun hEq ↦ hnotle (hEq ▸ hdz)⟩
      obtain ⟨x₀, hx₀⟩ := hDne
      let seq : ℕ → D := Nat.rec ⟨x₀, hx₀⟩ fun _ prev ↦ (hstep prev).choose
      exact hno ⟨fun n ↦ (seq n).val, fun n ↦ (hstep (seq n)).choose_spec⟩
    obtain ⟨s, hsD, hsmax⟩ := hex_max
    exact ⟨s, ⟨hsmax, fun u hu ↦ hu s hsD⟩, subset_closure hsD⟩

/-- **Alexandrov Noetherian equivalence**: an Alexandrov-discrete space is Noetherian iff
every saturated set is a finite union of principal upper sets generated by elements inside it. -/
theorem alexandrov_noetherian_iff_finite_minimals [AlexandrovDiscrete X] :
    NoetherianSpace X ↔
      ∀ U : Set X, IsSaturated U →
        ∃ F : Finset X, (F : Set X) ⊆ U ∧ U = ⋃ x ∈ F, saturation {x} := by
  have hopen_sat : ∀ x : X, IsOpen (saturation ({x} : Set X)) := fun x ↦
    isOpen_sInter fun _ hW ↦ hW.1
  constructor
  · intro hNoeth U hUsat
    classical
    have hcov : U ⊆ ⋃ x ∈ U, saturation ({x} : Set X) := fun x hx ↦
      mem_iUnion₂.2 ⟨x, hx, mem_saturation_singleton x⟩
    obtain ⟨Fset, hFsetU, hFsetFin, hFcov⟩ :=
      (NoetherianSpace.isCompact U).elim_finite_subcover_image (fun x _ ↦ hopen_sat x) hcov
    refine ⟨hFsetFin.toFinset, fun x hx ↦ hFsetU (hFsetFin.mem_toFinset.1 hx),
      subset_antisymm ?_ ?_⟩
    · intro z hz
      obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.1 (hFcov hz)
      exact mem_iUnion₂.2 ⟨x, hFsetFin.mem_toFinset.2 hxF, hzx⟩
    · refine iUnion₂_subset fun x hx z hz ↦ ?_
      have hxU : x ∈ U := hFsetU (hFsetFin.mem_toFinset.1 hx)
      have hxz : SpecLE x z := by simpa [saturation_singleton_eq] using hz
      exact isSaturated_iff_forall_specLE.1 hUsat x hxU z hxz
  · intro hfin
    rw [noetherianSpace_iff_opens]
    intro U
    obtain ⟨F, _, hEq⟩ := hfin U.carrier (IsOpen.isSaturated U.isOpen)
    rw [show (U : Set X) = U.carrier from rfl, hEq]
    exact F.isCompact_biUnion fun x _ ↦ isCompact_saturation_singleton x

/-- **Finite space characterisation**: a $T_0$ space is finite iff it is Alexandrov-discrete,
Noetherian, and a $d$-space. -/
theorem finite_iff_alexandrov_noetherian_dSpace [T0Space X] :
    Finite X ↔ AlexandrovDiscrete X ∧ NoetherianSpace X ∧ DSpace X := by
  constructor
  · intro hFin
    have : SoberSpace X := soberSpace_of_finite_of_t0Space
    have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
    refine ⟨inferInstance, noetherianSpace_iff_isCompact.2 fun s ↦ (Set.toFinite s).isCompact,
      dSpace_of_wellFilteredSpace⟩
  · rintro ⟨_, _, _⟩
    exact finite_of_noetherian_of_alexandrov_of_dSpace

end AlexandrovKripke

/-! ### 5. Day–Kelly / Isbell exponentiability theorem -/

section DayKellyIsbell

variable {X : Type u} [TopologicalSpace X]

/-- In Mathlib's Sierpiński topology on `Prop`, every open set containing `False` also contains
`True`. -/
private theorem sierpinskiSpace_true_of_false {S : Set Prop} (hS : IsOpen S) (hF : False ∈ S) :
    True ∈ S := by
  induction hS with
  | basic _ h =>
    rw [mem_singleton_iff] at h
    subst h
    have : False = True := hF
    exact (this ▸ trivial : False).elim
  | univ => exact trivial
  | inter _ _ _ _ ih1 ih2 => exact ⟨ih1 hF.1, ih2 hF.2⟩
  | sUnion _ _ ih =>
    obtain ⟨A, hA, hFA⟩ := hF
    exact ⟨A, hA, ih A hA hFA⟩

/-- A map `f : Y → Prop` is continuous (for Mathlib's Sierpiński topology on `Prop`) iff
`{y | f y}` is open. -/
theorem continuous_sierpinskiSpace_iff {Y : Type*} [TopologicalSpace Y] {f : Y → Prop} :
    Continuous f ↔ IsOpen {y : Y | f y} := by
  constructor
  · intro hf
    have htrue : IsOpen ({True} : Set Prop) :=
      TopologicalSpace.isOpen_generateFrom_of_mem rfl
    simpa using htrue.preimage hf
  · intro hf
    rw [continuous_generateFrom_iff]
    rintro _ rfl
    simpa using hf

/-- The Scott topology on the open-set lattice `Opens X`: `𝒪 ⊆ Opens X` is open iff it is
upward-closed and meets every nonempty directed family of open sets whose union lies in `𝒪`. -/
@[instance_reducible]
def scottOpensTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace (Opens X) where
  IsOpen 𝒪 :=
    (∀ U ∈ 𝒪, ∀ V : Opens X, U ≤ V → V ∈ 𝒪) ∧
    ∀ 𝒟 : Set (Opens X), 𝒟.Nonempty → DirectedOn (· ≤ ·) 𝒟 → sSup 𝒟 ∈ 𝒪 → (𝒟 ∩ 𝒪).Nonempty
  isOpen_univ := ⟨fun _ _ _ _ ↦ trivial, fun _ ⟨D, hD⟩ _ _ ↦ ⟨D, hD, trivial⟩⟩
  isOpen_inter 𝒪₁ 𝒪₂ h₁ h₂ := by
    refine ⟨fun U hU V hUV ↦ ⟨h₁.1 U hU.1 V hUV, h₂.1 U hU.2 V hUV⟩,
      fun 𝒟 h𝒟ne h𝒟dir hsup ↦ ?_⟩
    obtain ⟨D₁, hD₁𝒟, hD₁⟩ := h₁.2 𝒟 h𝒟ne h𝒟dir hsup.1
    obtain ⟨D₂, hD₂𝒟, hD₂⟩ := h₂.2 𝒟 h𝒟ne h𝒟dir hsup.2
    obtain ⟨D₃, hD₃𝒟, h13, h23⟩ := h𝒟dir D₁ hD₁𝒟 D₂ hD₂𝒟
    exact ⟨D₃, hD₃𝒟, h₁.1 D₁ hD₁ D₃ h13, h₂.1 D₂ hD₂ D₃ h23⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨fun U ⟨𝒪, h𝒪, hU𝒪⟩ V hUV ↦ ⟨𝒪, h𝒪, (h𝒮 𝒪 h𝒪).1 U hU𝒪 V hUV⟩,
      fun 𝒟 h𝒟ne h𝒟dir ⟨𝒪, h𝒪, hsup⟩ ↦ ?_⟩
    obtain ⟨D, hD𝒟, hD𝒪⟩ := (h𝒮 𝒪 h𝒪).2 𝒟 h𝒟ne h𝒟dir hsup
    exact ⟨D, hD𝒟, 𝒪, h𝒪, hD𝒪⟩

/-- The evaluation map `(U, x) ↦ (x ∈ U)` from `Opens X × X` to `Prop`. -/
def evalOpens (X : Type u) [TopologicalSpace X] : Opens X × X → Prop :=
  fun p ↦ p.2 ∈ p.1.carrier

/-- Currying a continuous map `Y × X → Prop` (with the Sierpiński topology on `Prop`) yields a map
`Y → Opens X`. -/
def curryOpens {Y : Type v} [TopologicalSpace Y] (f : Y × X → Prop) (hf : Continuous f) :
    Y → Opens X :=
  fun y ↦ ⟨{x : X | f (y, x)},
    continuous_sierpinskiSpace_iff.1 (hf.comp (continuous_const.prodMk continuous_id))⟩

/-- Currying any continuous map `Y × X → Prop` is continuous into `(Opens X, scottOpensTopology X)`
(for any space `X`). -/
theorem continuous_curryOpens_scottOpens {Y : Type v} [TopologicalSpace Y] (f : Y × X → Prop)
    (hf : Continuous f) :
    @Continuous Y (Opens X) _ (scottOpensTopology X) (curryOpens f hf) := by
  let : TopologicalSpace (Opens X) := scottOpensTopology X
  rw [continuous_def]
  intro 𝒪 h𝒪
  rw [isOpen_iff_forall_mem_open]
  intro y₀ hy₀
  have hSopen : IsOpen {p : Y × X | f p} := continuous_sierpinskiSpace_iff.1 hf
  let slice : Set Y → Opens X := fun W ↦
    ⟨⋃₀ {V : Set X | IsOpen V ∧ W ×ˢ V ⊆ {p : Y × X | f p}},
      isOpen_sUnion fun _ hV ↦ hV.1⟩
  let 𝒟 : Set (Opens X) := {U : Opens X | ∃ W : Set Y, IsOpen W ∧ y₀ ∈ W ∧ U = slice W}
  have h𝒟ne : 𝒟.Nonempty := ⟨slice univ, univ, isOpen_univ, trivial, rfl⟩
  have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
    rintro _ ⟨W₁, hW₁, hy₁, rfl⟩ _ ⟨W₂, hW₂, hy₂, rfl⟩
    refine ⟨slice (W₁ ∩ W₂), ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hy₁, hy₂⟩, rfl⟩, ?_, ?_⟩
    · intro x ⟨V, ⟨hVopen, hWV⟩, hxV⟩
      exact ⟨V, ⟨hVopen, (prod_mono_left inter_subset_left).trans hWV⟩, hxV⟩
    · intro x ⟨V, ⟨hVopen, hWV⟩, hxV⟩
      exact ⟨V, ⟨hVopen, (prod_mono_left inter_subset_right).trans hWV⟩, hxV⟩
  have hle : curryOpens f hf y₀ ≤ sSup 𝒟 := by
    intro x hx
    have hmem : (y₀, x) ∈ {p : Y × X | f p} := hx
    obtain ⟨W, V, hW, hV, hy₀W, hxV, hWV⟩ := isOpen_prod_iff.1 hSopen y₀ x hmem
    have hxslice : x ∈ (slice W).carrier := ⟨V, ⟨hV, hWV⟩, hxV⟩
    exact (le_sSup (show slice W ∈ 𝒟 from ⟨W, hW, hy₀W, rfl⟩)) hxslice
  have hsup𝒪 : sSup 𝒟 ∈ 𝒪 := h𝒪.1 (curryOpens f hf y₀) hy₀ (sSup 𝒟) hle
  obtain ⟨_, ⟨W, hWopen, hy₀W, rfl⟩, hW𝒪⟩ := h𝒪.2 𝒟 h𝒟ne h𝒟dir hsup𝒪
  refine ⟨W, fun y hyW ↦ ?_, hWopen, hy₀W⟩
  refine h𝒪.1 (slice W) hW𝒪 (curryOpens f hf y) ?_
  intro x ⟨V, ⟨_, hWV⟩, hxV⟩
  exact hWV ⟨hyW, hxV⟩

/-- **Day–Kelly / Isbell (forward direction)**: if `X` is core-compact, then evaluation
`(Opens X, scottOpensTopology X) × X → Prop` is continuous. -/
theorem continuous_eval_scottOpens_of_coreCompact [CoreCompactSpace X] :
    @Continuous (Opens X × X) Prop
      (@instTopologicalSpaceProd (Opens X) X (scottOpensTopology X) ‹_›)
      sierpinskiSpace (evalOpens X) := by
  let : TopologicalSpace (Opens X) := scottOpensTopology X
  rw [continuous_sierpinskiSpace_iff, isOpen_prod_iff]
  intro U x hxU
  obtain ⟨V, hVopen, hxV, hVU⟩ := CoreCompactSpace.exists_wayBelowOpen U.carrier U.isOpen x hxU
  let 𝒪 : Set (Opens X) := {W : Opens X | WayBelowOpen V W.carrier}
  have h𝒪open : IsOpen 𝒪 := by
    refine ⟨fun W hW W' hWW' ↦ hW.mono subset_rfl hWW', fun 𝒟 h𝒟ne h𝒟dir hsup ↦ ?_⟩
    obtain ⟨W, _, hVW, hWsup⟩ := CoreCompactSpace.interpolate (sSup 𝒟).isOpen hsup
    have hcov : (sSup 𝒟).carrier ⊆ ⋃₀ ((fun D : Opens X ↦ D.carrier) '' 𝒟) := by
      intro z hz
      obtain ⟨D, hD𝒟, hzD⟩ := Opens.mem_sSup.1 hz
      exact mem_sUnion.2 ⟨D.carrier, ⟨D, hD𝒟, rfl⟩, hzD⟩
    have hopen_img : ∀ A ∈ (fun D : Opens X ↦ D.carrier) '' 𝒟, IsOpen A := by
      rintro _ ⟨D, _, rfl⟩
      exact D.isOpen
    obtain ⟨𝒢, h𝒢sub, h𝒢fin, hWcov⟩ := hWsup.2 _ hopen_img hcov
    have hdir_img : DirectedOn (· ⊆ ·) ((fun D : Opens X ↦ D.carrier) '' 𝒟) := by
      rintro _ ⟨D₁, hD₁, rfl⟩ _ ⟨D₂, hD₂, rfl⟩
      obtain ⟨D₃, hD₃, h13, h23⟩ := h𝒟dir D₁ hD₁ D₂ hD₂
      exact ⟨D₃.carrier, ⟨D₃, hD₃, rfl⟩, h13, h23⟩
    obtain ⟨_, ⟨D, hD𝒟, rfl⟩, hbound⟩ :=
      exists_upper_bound_of_directedOn (fun h1 h2 ↦ h1.trans h2) (h𝒟ne.image _) hdir_img
        h𝒢sub h𝒢fin
    refine ⟨D, hD𝒟, hVW.mono subset_rfl (hWcov.trans (sUnion_subset hbound))⟩
  refine ⟨𝒪, V, h𝒪open, hVopen, hVU, hxV, ?_⟩
  rintro ⟨W, y⟩ ⟨hW, hyV⟩
  exact hW.1 hyV

/-- In a core-compact space, currying gives a bijection between continuous maps
`Y × X → Prop` and continuous maps `Y → (Opens X, scottOpensTopology X)`. -/
def curryOpensEquiv [CoreCompactSpace X] {Y : Type v} [TopologicalSpace Y] :
    letI : TopologicalSpace (Opens X) := scottOpensTopology X
    C(Y × X, Prop) ≃ C(Y, Opens X) := by
  letI : TopologicalSpace (Opens X) := scottOpensTopology X
  refine
    { toFun := fun f ↦ ⟨curryOpens f f.continuous, continuous_curryOpens_scottOpens f f.continuous⟩
      invFun := fun g ↦
        ⟨fun p ↦ evalOpens X (g p.1, p.2),
          continuous_eval_scottOpens_of_coreCompact.comp
            ((g.continuous.comp continuous_fst).prodMk continuous_snd)⟩
      left_inv := fun f ↦ by
        ext ⟨y, x⟩
        rfl
      right_inv := fun g ↦ by
        ext y x
        rfl }

/-- Sierpiński exponentiability of `X`: there exists a topology on `Opens X` making evaluation
continuous and currying continuous for all test spaces `Y` in the same universe. -/
def IsExponentiableSierpinski (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ t : TopologicalSpace (Opens X),
    @Continuous (Opens X × X) Prop (@instTopologicalSpaceProd (Opens X) X t ‹_›)
      sierpinskiSpace (evalOpens X) ∧
    ∀ (Y : Type u) [TopologicalSpace Y] (f : Y × X → Prop) (hf : Continuous f),
      @Continuous Y (Opens X) _ t (curryOpens f hf)

/-- **Day–Kelly / Isbell (converse direction)**: if the Sierpiński space is exponentiable by `X`,
then `X` is core-compact. -/
theorem coreCompactSpace_of_exponentiable_sierpinski (hexp : IsExponentiableSierpinski X) :
    CoreCompactSpace X := by
  obtain ⟨t, heval, hcurry⟩ := hexp
  have ht_scott : ∀ 𝒪 : Set (Opens X), t.IsOpen 𝒪 → (scottOpensTopology X).IsOpen 𝒪 := by
    intro 𝒪 h𝒪
    refine ⟨?_, ?_⟩
    · intro U hU𝒪 V hUV
      let : TopologicalSpace (ULift.{u} Prop) :=
        TopologicalSpace.induced ULift.down sierpinskiSpace
      let f : ULift.{u} Prop × X → Prop := fun p ↦ p.2 ∈ U.carrier ∨ (p.1.down ∧ p.2 ∈ V.carrier)
      have hf : Continuous f := by
        rw [continuous_sierpinskiSpace_iff]
        have hEq : {p : ULift.{u} Prop × X | f p} =
            (univ ×ˢ U.carrier) ∪ (({⟨True⟩} : Set (ULift.{u} Prop)) ×ˢ V.carrier) := by
          ext ⟨⟨p⟩, x⟩
          simp only [f, mem_ofPred_eq, mem_union, mem_prod, mem_univ, true_and, mem_singleton_iff,
            ULift.up_inj, eq_iff_iff, iff_true]
        rw [hEq]
        refine (isOpen_univ.prod U.isOpen).union (IsOpen.prod ?_ V.isOpen)
        refine ⟨{True}, TopologicalSpace.isOpen_generateFrom_of_mem rfl, ?_⟩
        ext ⟨p⟩
        simp
      have hg := hcurry (ULift.{u} Prop) f hf
      have hpre : IsOpen (curryOpens f hf ⁻¹' 𝒪) := hg.isOpen_preimage 𝒪 h𝒪
      obtain ⟨S, hSopen, hSeq⟩ := hpre
      have hF : False ∈ S := by
        have hmem : ULift.up.{u} False ∈ curryOpens f hf ⁻¹' 𝒪 := by
          have hEqU : curryOpens f hf ⟨False⟩ = U := by
            apply Opens.ext
            ext x
            simp [curryOpens, f]
          change curryOpens f hf ⟨False⟩ ∈ 𝒪
          rw [hEqU]
          exact hU𝒪
        rw [← hSeq] at hmem
        exact hmem
      have hT : True ∈ S := sierpinskiSpace_true_of_false hSopen hF
      have hmemT : ULift.up.{u} True ∈ curryOpens f hf ⁻¹' 𝒪 := by
        rw [← hSeq]
        exact hT
      have hEqV : curryOpens f hf ⟨True⟩ = V := by
        apply Opens.ext
        ext x
        simp only [curryOpens, Opens.coe_mk, mem_ofPred_eq, f, true_and]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hUV hx) id, Or.inr⟩
      change curryOpens f hf ⟨True⟩ ∈ 𝒪 at hmemT
      rwa [hEqV] at hmemT
    · intro 𝒟 h𝒟ne h𝒟dir hsup𝒪
      let tY : TopologicalSpace (Option 𝒟) :=
        { IsOpen := fun A ↦ none ∈ A → ∃ D₀ ∈ 𝒟, ∀ D : 𝒟, D₀ ≤ D.val → some D ∈ A
          isOpen_univ := fun _ ↦
            let ⟨D₀, hD₀⟩ := h𝒟ne
            ⟨D₀, hD₀, fun _ _ ↦ trivial⟩
          isOpen_inter := fun A B hA hB hAB ↦ by
            obtain ⟨D₁, hD₁, h1⟩ := hA hAB.1
            obtain ⟨D₂, hD₂, h2⟩ := hB hAB.2
            obtain ⟨D₃, hD₃, h13, h23⟩ := h𝒟dir D₁ hD₁ D₂ hD₂
            exact ⟨D₃, hD₃, fun D h3D ↦ ⟨h1 D (h13.trans h3D), h2 D (h23.trans h3D)⟩⟩
          isOpen_sUnion := fun 𝒮 h𝒮 ⟨A, hA𝒮, hnone⟩ ↦ by
            obtain ⟨D₀, hD₀, hA⟩ := h𝒮 A hA𝒮 hnone
            exact ⟨D₀, hD₀, fun D hD ↦ ⟨A, hA𝒮, hA D hD⟩⟩ }
      let : TopologicalSpace (Option 𝒟) := tY
      let f : Option 𝒟 × X → Prop := fun p ↦
        match p.1 with
        | none => p.2 ∈ (sSup 𝒟).carrier
        | some D => p.2 ∈ D.val.carrier
      have hf : Continuous f := by
        rw [continuous_sierpinskiSpace_iff, isOpen_prod_iff]
        intro y x hx
        cases y with
        | none =>
          obtain ⟨D₀, hD₀𝒟, hxD₀⟩ := Opens.mem_sSup.1 hx
          let A : Set (Option 𝒟) := {z | z = none ∨ ∃ D : 𝒟, z = some D ∧ D₀ ≤ D.val}
          have hAopen : IsOpen A := fun _ ↦ ⟨D₀, hD₀𝒟, fun D hD ↦ Or.inr ⟨D, rfl, hD⟩⟩
          refine ⟨A, D₀.carrier, hAopen, D₀.isOpen, Or.inl rfl, hxD₀, ?_⟩
          rintro ⟨z, w⟩ ⟨hz, hw⟩
          rcases hz with rfl | ⟨D, rfl, hD⟩
          · exact (le_sSup hD₀𝒟) hw
          · exact hD hw
        | some D =>
          have hAopen : IsOpen ({some D} : Set (Option 𝒟)) := fun h ↦ by simp at h
          refine ⟨{some D}, D.val.carrier, hAopen, D.val.isOpen, rfl, hx, ?_⟩
          rintro ⟨z, w⟩ ⟨rfl, hw⟩
          exact hw
      have hg := hcurry (Option 𝒟) f hf
      have hpre : IsOpen (curryOpens f hf ⁻¹' 𝒪) := hg.isOpen_preimage 𝒪 h𝒪
      have hnone : none ∈ curryOpens f hf ⁻¹' 𝒪 := by
        have hEq : curryOpens f hf none = sSup 𝒟 := by
          apply Opens.ext
          ext x
          rfl
        change curryOpens f hf none ∈ 𝒪
        rwa [hEq]
      obtain ⟨D₀, hD₀𝒟, hD₀⟩ := hpre hnone
      have hmem : some ⟨D₀, hD₀𝒟⟩ ∈ curryOpens f hf ⁻¹' 𝒪 := hD₀ ⟨D₀, hD₀𝒟⟩ le_rfl
      have hEq : curryOpens f hf (some ⟨D₀, hD₀𝒟⟩) = D₀ := by
        apply Opens.ext
        ext x
        rfl
      change curryOpens f hf (some ⟨D₀, hD₀𝒟⟩) ∈ 𝒪 at hmem
      rw [hEq] at hmem
      exact ⟨D₀, hD₀𝒟, hmem⟩
  refine ⟨fun U hU x hxU ↦ ?_⟩
  let : TopologicalSpace (Opens X) := t
  have hevalOpen : IsOpen {p : Opens X × X | evalOpens X p} :=
    continuous_sierpinskiSpace_iff.1 heval
  obtain ⟨𝒪, V, h𝒪open, hVopen, hU𝒪, hxV, hprod⟩ :=
    isOpen_prod_iff.1 hevalOpen ⟨U, hU⟩ x hxU
  have h𝒪scott := ht_scott 𝒪 h𝒪open
  refine ⟨V, hVopen, hxV, fun y hyV ↦
      (hprod (show ((⟨U, hU⟩ : Opens X), y) ∈ 𝒪 ×ˢ V from ⟨hU𝒪, hyV⟩)),
    fun 𝒰 h𝒰 hcov ↦ ?_⟩
  let 𝒟 : Set (Opens X) :=
    {W : Opens X | ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ W.carrier = ⋃₀ ℱ}
  have h𝒟ne : 𝒟.Nonempty := ⟨⟨∅, isOpen_empty⟩, ∅, empty_subset _, finite_empty, sUnion_empty.symm⟩
  have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
    rintro W₁ ⟨ℱ₁, hℱ₁sub, hℱ₁fin, hW₁⟩ W₂ ⟨ℱ₂, hℱ₂sub, hℱ₂fin, hW₂⟩
    refine ⟨⟨⋃₀ (ℱ₁ ∪ ℱ₂), isOpen_sUnion fun A hA ↦
        h𝒰 A (hA.elim (fun h ↦ hℱ₁sub h) (fun h ↦ hℱ₂sub h))⟩,
      ⟨ℱ₁ ∪ ℱ₂, union_subset hℱ₁sub hℱ₂sub, hℱ₁fin.union hℱ₂fin, rfl⟩, ?_, ?_⟩
    · intro z hz
      change z ∈ W₁.carrier at hz
      rw [hW₁] at hz
      exact sUnion_mono subset_union_left hz
    · intro z hz
      change z ∈ W₂.carrier at hz
      rw [hW₂] at hz
      exact sUnion_mono subset_union_right hz
  have hUle : (⟨U, hU⟩ : Opens X) ≤ sSup 𝒟 := by
    intro z hzU
    obtain ⟨A, hA𝒰, hzA⟩ := mem_sUnion.1 (hcov hzU)
    have hAD : (⟨A, h𝒰 A hA𝒰⟩ : Opens X) ∈ 𝒟 :=
      ⟨{A}, singleton_subset_iff.2 hA𝒰, finite_singleton A, (sUnion_singleton A).symm⟩
    exact (le_sSup hAD) hzA
  have hsup𝒪 : sSup 𝒟 ∈ 𝒪 := h𝒪scott.1 ⟨U, hU⟩ hU𝒪 (sSup 𝒟) hUle
  obtain ⟨W, ⟨ℱ, hℱsub, hℱfin, hWℱ⟩, hW𝒪⟩ := h𝒪scott.2 𝒟 h𝒟ne h𝒟dir hsup𝒪
  refine ⟨ℱ, hℱsub, hℱfin, fun y hyV ↦ ?_⟩
  rw [← hWℱ]
  exact hprod (show (W, y) ∈ 𝒪 ×ˢ V from ⟨hW𝒪, hyV⟩)

/-- **Day–Kelly / Isbell exponentiability theorem**: a topological space is core-compact iff the
Sierpiński space is exponentiable by it. -/
theorem coreCompactSpace_iff_exponentiable_sierpinski :
    CoreCompactSpace X ↔ IsExponentiableSierpinski X :=
  ⟨fun _ ↦ ⟨scottOpensTopology X, continuous_eval_scottOpens_of_coreCompact,
      fun _ _ f hf ↦ continuous_curryOpens_scottOpens f hf⟩,
   coreCompactSpace_of_exponentiable_sierpinski⟩

end DayKellyIsbell

/-! ### 6. Patch topology, stably compact spaces, and spectral duality (Nachbin / Hochster) -/

section PatchStablyCompactSpectral

variable {X : Type u} [TopologicalSpace X]

/-- A topological space is *stably compact* if it is compact, locally compact, coherent, and
sober. -/
class StablyCompactSpace (X : Type u) [TopologicalSpace X] : Prop extends
  CompactSpace X, LocallyCompactSpace X, CoherentSpace X, SoberSpace X

/-- The cocompact topology on `X`, generated by the complements of compact saturated subsets. -/
@[instance_reducible]
def cocompactTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace X :=
  TopologicalSpace.generateFrom {S : Set X | ∃ K : Set X, IsCompact K ∧ IsSaturated K ∧ S = Kᶜ}

/-- The patch topology on `X`: the join of the original topology and the cocompact topology
(represented as infimum in Mathlib's `TopologicalSpace` lattice, where finer topologies are
smaller). -/
@[instance_reducible]
def patchTopology (X : Type u) [TopologicalSpace X] : TopologicalSpace X :=
  ‹TopologicalSpace X› ⊓ cocompactTopology X

/-- **Nachbin's patch theorem**: the patch topology of a stably compact space is compact and
Hausdorff. -/
theorem patchTopology_compact_t2 [StablyCompactSpace X] :
    @CompactSpace X (patchTopology X) ∧ @T2Space X (patchTopology X) := by
  have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
  have hpatch_le_orig : patchTopology X ≤ ‹TopologicalSpace X› := inf_le_left
  have hpatch_le_coc : patchTopology X ≤ cocompactTopology X := inf_le_right
  refine ⟨?_, ?_⟩
  · refine @CompactSpace.mk X (patchTopology X) ?_
    rw [@isCompact_iff_ultrafilter_le_nhds X (patchTopology X)]
    intro 𝒰 _
    let 𝒦 : Set (Set X) := {K : Set X | IsCompact K ∧ IsSaturated K ∧ K ∈ (𝒰 : Filter X)}
    have h𝒦ne : 𝒦.Nonempty :=
      ⟨univ, isCompact_univ, IsOpen.isSaturated isOpen_univ, Filter.univ_mem⟩
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      intro K₁ hK₁ K₂ hK₂
      exact ⟨K₁ ∩ K₂,
        ⟨CoherentSpace.isCompact_inter K₁ K₂ hK₁.1 hK₁.2.1 hK₂.1 hK₂.2.1,
          hK₁.2.1.inter hK₂.2.1, Filter.inter_mem hK₁.2.2 hK₂.2.2⟩,
        inter_subset_left, inter_subset_right⟩
    let F : Set X := ⋂₀ {C : Set X | IsClosed C ∧ C ∈ (𝒰 : Filter X)}
    have hFcl : IsClosed F := isClosed_sInter fun _ hC ↦ hC.1
    have hnot : ¬ (⋂₀ 𝒦 ⊆ Fᶜ) := by
      intro hsub
      obtain ⟨K, hK, hKF⟩ :=
        WellFilteredSpace.exists_subset_of_sInter_subset 𝒦 h𝒦ne h𝒦dir
          (fun K hK ↦ ⟨hK.1, hK.2.1⟩) Fᶜ hFcl.isOpen_compl hsub
      let 𝒰bad : Set (Set X) := {U : Set X | IsOpen U ∧ U ∉ (𝒰 : Filter X)}
      have hcov : K ⊆ ⋃ U ∈ 𝒰bad, U := by
        intro y hyK
        have hyF : y ∉ F := hKF hyK
        rw [mem_sInter] at hyF
        push Not at hyF
        obtain ⟨C, ⟨hCcl, hC𝒰⟩, hyC⟩ := hyF
        refine mem_iUnion₂.2 ⟨Cᶜ, ⟨hCcl.isOpen_compl, fun hmem ↦ ?_⟩, hyC⟩
        have hempty : (∅ : Set X) ∈ (𝒰 : Filter X) := by
          have := Filter.inter_mem hC𝒰 hmem
          simp at this
        exact Filter.empty_notMem (𝒰 : Filter X) hempty
      obtain ⟨ℱ, hℱsub, hℱfin, hKcov⟩ :=
        hK.1.elim_finite_subcover_image (fun U (hU : U ∈ 𝒰bad) ↦ hU.1) hcov
      have hunion_mem : (⋃ U ∈ ℱ, U) ∈ (𝒰 : Filter X) := Filter.mem_of_superset hK.2.2 hKcov
      have hex_mem : ∀ s : Finset (Set X), (⋃ U ∈ s, U) ∈ (𝒰 : Filter X) →
          ∃ U ∈ s, U ∈ (𝒰 : Filter X) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro h
          simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at h
          exact (Filter.empty_notMem (𝒰 : Filter X) h).elim
        | @insert A s _ ih =>
          intro h
          have h' : A ∪ ⋃ U ∈ s, U ∈ (𝒰 : Filter X) := by
            simpa [Finset.mem_insert] using h
          rcases Ultrafilter.union_mem_iff.1 h' with hA | hs
          · exact ⟨A, Finset.mem_insert_self A s, hA⟩
          · obtain ⟨U, hUs, hU⟩ := ih hs
            exact ⟨U, Finset.mem_insert_of_mem hUs, hU⟩
      have hunion_fin : (⋃ U ∈ hℱfin.toFinset, U) ∈ (𝒰 : Filter X) := by
        convert hunion_mem using 1
        ext z
        simp [hℱfin.mem_toFinset]
      obtain ⟨U, hUfin, hU𝒰⟩ := hex_mem hℱfin.toFinset hunion_fin
      exact (hℱsub (hℱfin.mem_toFinset.1 hUfin)).2 hU𝒰
    obtain ⟨x, hxInter, hxF⟩ := not_subset.1 hnot
    rw [mem_compl_iff, not_not] at hxF
    refine ⟨x, trivial, ?_⟩
    rw [patchTopology, nhds_inf, le_inf_iff]
    refine ⟨?_, ?_⟩
    · rw [le_nhds_iff]
      intro U hxU hU
      by_contra hUnot
      have hUcompl : Uᶜ ∈ (𝒰 : Filter X) := 𝒰.compl_mem_iff_notMem.2 hUnot
      exact hxF Uᶜ ⟨hU.isClosed_compl, hUcompl⟩ hxU
    · rw [cocompactTopology, nhds_generateFrom, le_iInf_iff]
      intro S
      rw [le_iInf_iff]
      rintro ⟨hxS, K, hKcomp, hKsat, rfl⟩
      rw [le_principal_iff]
      by_contra hnotmem
      have hKmem : K ∈ (𝒰 : Filter X) := by
        have := 𝒰.compl_mem_iff_notMem.2 hnotmem
        simpa using this
      exact hxS (hxInter K ⟨hKcomp, hKsat, hKmem⟩)
  · refine @T2Space.mk X (patchTopology X) fun x y hxy ↦ ?_
    have hnot : ¬ (SpecLE x y ∧ SpecLE y x) := fun ⟨h1, h2⟩ ↦ hxy (SpecLE.antisymm h1 h2)
    have hsep : ∀ a b : X, ¬ SpecLE a b →
        ∃ U V : Set X, (patchTopology X).IsOpen U ∧ (patchTopology X).IsOpen V ∧
          a ∈ U ∧ b ∈ V ∧ Disjoint U V := by
      intro a b hab
      rw [specLE_iff_forall_isOpen] at hab
      push Not at hab
      obtain ⟨W, hWopen, haW, hbW⟩ := hab
      obtain ⟨K, hKnhds, hKW, hKcomp⟩ :=
        LocallyCompactSpace.local_compact_nhds a W (hWopen.mem_nhds haW)
      let K' : Set X := saturation K
      have hK'comp : IsCompact K' := IsCompact.saturation hKcomp
      have hK'sat : IsSaturated K' := isSaturated_saturation K
      have hK'W : K' ⊆ W := by
        intro z hz
        obtain ⟨w, hwK, hwz⟩ := mem_saturation_iff.1 hz
        exact specLE_iff_forall_isOpen.1 hwz W hWopen (hKW hwK)
      refine ⟨interior K', K'ᶜ,
        hpatch_le_orig _ isOpen_interior,
        hpatch_le_coc _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨K', hK'comp, hK'sat, rfl⟩),
        interior_mono (subset_saturation K) (mem_interior_iff_mem_nhds.2 hKnhds),
        fun hbK' ↦ hbW (hK'W hbK'),
        Set.disjoint_left.2 fun z hz1 hz2 ↦ hz2 (interior_subset hz1)⟩
    by_cases h1 : SpecLE x y
    · have h2 : ¬ SpecLE y x := fun hyx ↦ hnot ⟨h1, hyx⟩
      obtain ⟨U, V, hU, hV, hyU, hxV, hdisj⟩ := hsep y x h2
      exact ⟨V, U, hV, hU, hxV, hyU, hdisj.symm⟩
    · exact hsep x y h1

/-- The patch topology of a prespectral space (in particular a stably compact prespectral space)
is zero-dimensional. -/
theorem patchTopology_zeroDimensional [PrespectralSpace X] :
    @ZeroDimensionalSpace X (patchTopology X) := by
  have hpatch_le_orig : patchTopology X ≤ ‹TopologicalSpace X› := inf_le_left
  have hpatch_le_coc : patchTopology X ≤ cocompactTopology X := inf_le_right
  have hcomp_open_clopen : ∀ C : Set X, IsOpen C → IsCompact C →
      @IsClopen X (patchTopology X) C := fun C hCopen hCcomp ↦
    ⟨(@isOpen_compl_iff X C (patchTopology X)).1
        (hpatch_le_coc _ (TopologicalSpace.isOpen_generateFrom_of_mem
          ⟨C, hCcomp, IsOpen.isSaturated hCopen, rfl⟩)),
     hpatch_le_orig _ hCopen⟩
  let 𝒞 : Set (Set X) := {S : Set X | @IsClopen X (patchTopology X) S}
  have hbasis : @IsTopologicalBasis X (patchTopology X) 𝒞 := by
    refine @IsTopologicalBasis.mk X (patchTopology X) 𝒞 ?_ ?_ ?_
    · rintro S₁ hS₁ S₂ hS₂ x ⟨hx1, hx2⟩
      exact ⟨S₁ ∩ S₂, @IsClopen.inter X (patchTopology X) S₁ S₂ hS₁ hS₂, ⟨hx1, hx2⟩, subset_rfl⟩
    · exact eq_univ_of_forall fun _ ↦ ⟨univ, @isClopen_univ X (patchTopology X), trivial⟩
    · refine le_antisymm ?_ ?_
      · exact @le_generateFrom X (patchTopology X) 𝒞 fun _ hS ↦ hS.2
      · refine le_inf ?_ ?_
        · intro U hU
          let ℬU : Set (Set X) := {C : Set X | IsOpen C ∧ IsCompact C ∧ C ⊆ U}
          have hEq : U = ⋃ C ∈ ℬU, C := by
            refine subset_antisymm (fun x hxU ↦ ?_) (iUnion₂_subset fun _ hC ↦ hC.2.2)
            obtain ⟨C, ⟨hCopen, hCcomp⟩, hxC, hCU⟩ :=
              PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
            exact mem_iUnion₂.2 ⟨C, ⟨hCopen, hCcomp, hCU⟩, hxC⟩
          rw [hEq]
          exact @isOpen_biUnion X _ (TopologicalSpace.generateFrom 𝒞) _ _ fun C hC ↦
            TopologicalSpace.isOpen_generateFrom_of_mem (hcomp_open_clopen C hC.1 hC.2.1)
        · refine le_generateFrom ?_
          rintro _ ⟨K, hKcomp, hKsat, rfl⟩
          have hEq : Kᶜ = ⋃ C ∈ {C : Set X | IsOpen C ∧ IsCompact C ∧ K ⊆ C}, Cᶜ := by
            refine subset_antisymm (fun x hxK ↦ ?_)
              (iUnion₂_subset fun _ hC ↦ compl_subset_compl.2 hC.2.2)
            have hxnot : x ∉ saturation K := by rwa [hKsat]
            rw [saturation, mem_sInter] at hxnot
            push Not at hxnot
            obtain ⟨U, ⟨hUopen, hKU⟩, hxU⟩ := hxnot
            let ℬU : Set (Set X) := {C : Set X | IsOpen C ∧ IsCompact C ∧ C ⊆ U}
            have hcov : K ⊆ ⋃ C ∈ ℬU, C := fun y hyK ↦ by
              obtain ⟨C, ⟨hCopen, hCcomp⟩, hyC, hCU⟩ :=
                PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (hKU hyK) hUopen
              exact mem_iUnion₂.2 ⟨C, ⟨hCopen, hCcomp, hCU⟩, hyC⟩
            obtain ⟨ℱ, hℱsub, hℱfin, hKcov⟩ :=
              hKcomp.elim_finite_subcover_image (fun C (hC : C ∈ ℬU) ↦ hC.1) hcov
            let C₀ : Set X := ⋃ C ∈ ℱ, C
            have hC₀open : IsOpen C₀ := isOpen_biUnion fun C hC ↦ (hℱsub hC).1
            have hC₀comp : IsCompact C₀ := hℱfin.isCompact_biUnion fun C hC ↦ (hℱsub hC).2.1
            have hC₀U : C₀ ⊆ U := iUnion₂_subset fun C hC ↦ (hℱsub hC).2.2
            exact mem_iUnion₂.2 ⟨C₀, ⟨hC₀open, hC₀comp, hKcov⟩, fun hxC₀ ↦ hxU (hC₀U hxC₀)⟩
          rw [hEq]
          exact @isOpen_biUnion X _ (TopologicalSpace.generateFrom 𝒞) _ _ fun C hC ↦
            TopologicalSpace.isOpen_generateFrom_of_mem
              (@IsClopen.compl X (patchTopology X) C (hcomp_open_clopen C hC.1 hC.2.1))
  exact (@zeroDimensionalSpace_iff_isTopologicalBasis_isClopen X (patchTopology X)).2 hbasis

/-- Every prespectral space (having a basis of compact open sets) is locally compact. -/
theorem locallyCompactSpace_of_prespectralSpace [PrespectralSpace X] : LocallyCompactSpace X where
  local_compact_nhds x n hn := by
    obtain ⟨U, hUn, hU, hxU⟩ := mem_nhds_iff.1 hn
    obtain ⟨K, ⟨hKopen, hKcomp⟩, hxK, hKU⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxU hU
    exact ⟨K, hKopen.mem_nhds hxK, hKU.trans hUn, hKcomp⟩

/-- **Spectral space equivalence**: Mathlib's `SpectralSpace X` coincides with being compact,
prespectral, coherent, and sober. -/
theorem spectralSpace_iff_study :
    SpectralSpace X ↔ CompactSpace X ∧ PrespectralSpace X ∧ CoherentSpace X ∧ SoberSpace X := by
  constructor
  · intro hSpec
    have hSober : SoberSpace X := {}
    have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
    refine ⟨inferInstance, inferInstance, ⟨fun K₁ K₂ hK₁ hS₁ hK₂ hS₂ ↦ ?_⟩, hSober⟩
    let 𝒦₁ : Set (Set X) := {C : Set X | IsOpen C ∧ IsCompact C ∧ K₁ ⊆ C}
    let 𝒦₂ : Set (Set X) := {C : Set X | IsOpen C ∧ IsCompact C ∧ K₂ ⊆ C}
    have hEq_sat : ∀ K : Set X, IsCompact K → IsSaturated K →
        ⋂₀ {C : Set X | IsOpen C ∧ IsCompact C ∧ K ⊆ C} = K := by
      intro K hKcomp hKsat
      refine subset_antisymm (fun x hx ↦ ?_) (fun x hx C hC ↦ hC.2.2 hx)
      rw [← hKsat]
      intro U ⟨hUopen, hKU⟩
      let ℬU : Set (Set X) := {C : Set X | IsOpen C ∧ IsCompact C ∧ C ⊆ U}
      have hcov : K ⊆ ⋃ C ∈ ℬU, C := fun y hyK ↦ by
        obtain ⟨C, ⟨hCopen, hCcomp⟩, hyC, hCU⟩ :=
          PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (hKU hyK) hUopen
        exact mem_iUnion₂.2 ⟨C, ⟨hCopen, hCcomp, hCU⟩, hyC⟩
      obtain ⟨ℱ, hℱsub, hℱfin, hKcov⟩ :=
        hKcomp.elim_finite_subcover_image (fun C (hC : C ∈ ℬU) ↦ hC.1) hcov
      let C₀ : Set X := ⋃ C ∈ ℱ, C
      have hC₀open : IsOpen C₀ := isOpen_biUnion fun C hC ↦ (hℱsub hC).1
      have hC₀comp : IsCompact C₀ := hℱfin.isCompact_biUnion fun C hC ↦ (hℱsub hC).2.1
      have hC₀U : C₀ ⊆ U := iUnion₂_subset fun C hC ↦ (hℱsub hC).2.2
      exact hC₀U (hx C₀ ⟨hC₀open, hC₀comp, hKcov⟩)
    let 𝒦 : Set (Set X) := {C : Set X | ∃ C₁ ∈ 𝒦₁, ∃ C₂ ∈ 𝒦₂, C = C₁ ∩ C₂}
    have h𝒦ne : 𝒦.Nonempty :=
      ⟨univ ∩ univ, univ, ⟨isOpen_univ, isCompact_univ, subset_univ _⟩,
        univ, ⟨isOpen_univ, isCompact_univ, subset_univ _⟩, rfl⟩
    have h𝒦dir : DirectedOn (· ⊇ ·) 𝒦 := by
      rintro _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩ _ ⟨D₁, hD₁, D₂, hD₂, rfl⟩
      refine ⟨(C₁ ∩ D₁) ∩ (C₂ ∩ D₂),
        ⟨C₁ ∩ D₁, ⟨hC₁.1.inter hD₁.1,
            QuasiSeparatedSpace.inter_isCompact C₁ D₁ hC₁.1 hC₁.2.1 hD₁.1 hD₁.2.1,
            subset_inter hC₁.2.2 hD₁.2.2⟩,
          C₂ ∩ D₂, ⟨hC₂.1.inter hD₂.1,
            QuasiSeparatedSpace.inter_isCompact C₂ D₂ hC₂.1 hC₂.2.1 hD₂.1 hD₂.2.1,
            subset_inter hC₂.2.2 hD₂.2.2⟩, rfl⟩,
        inter_subset_inter inter_subset_left inter_subset_left,
        inter_subset_inter inter_subset_right inter_subset_right⟩
    have h𝒦prop : ∀ C ∈ 𝒦, IsCompact C ∧ IsSaturated C := by
      rintro _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩
      exact ⟨QuasiSeparatedSpace.inter_isCompact C₁ C₂ hC₁.1 hC₁.2.1 hC₂.1 hC₂.2.1,
        IsOpen.isSaturated (hC₁.1.inter hC₂.1)⟩
    have hInterEq : ⋂₀ 𝒦 = K₁ ∩ K₂ := by
      rw [← hEq_sat K₁ hK₁ hS₁, ← hEq_sat K₂ hK₂ hS₂]
      ext x
      constructor
      · intro hx
        refine ⟨fun C₁ hC₁ ↦ ?_, fun C₂ hC₂ ↦ ?_⟩
        · exact (hx (C₁ ∩ univ)
            ⟨C₁, hC₁, univ, ⟨isOpen_univ, isCompact_univ, subset_univ _⟩, rfl⟩).1
        · exact (hx (univ ∩ C₂)
            ⟨univ, ⟨isOpen_univ, isCompact_univ, subset_univ _⟩, C₂, hC₂, rfl⟩).2
      · rintro ⟨hx1, hx2⟩ _ ⟨C₁, hC₁, C₂, hC₂, rfl⟩
        exact ⟨hx1 C₁ hC₁, hx2 C₂ hC₂⟩
    rw [← hInterEq]
    exact (isCompact_and_isSaturated_sInter_of_wellFiltered h𝒦ne h𝒦dir h𝒦prop).1
  · rintro ⟨_, _, hCoh, hSober⟩
    have : T0Space X := hSober.toT0Space
    have : QuasiSober X := hSober.toQuasiSober
    exact
      { inter_isCompact := fun U V hU hUc hV hVc ↦
          hCoh.isCompact_inter U V hUc (IsOpen.isSaturated hU) hVc (IsOpen.isSaturated hV) }

/-- **Stably compact $T_1$ collapse**: a space is stably compact and $T_1$ iff it is compact
Hausdorff. -/
theorem stablyCompact_t1_iff_compact_t2 :
    (StablyCompactSpace X ∧ T1Space X) ↔ (CompactSpace X ∧ T2Space X) := by
  constructor
  · rintro ⟨_, _⟩
    have : WellFilteredSpace X := wellFilteredSpace_of_soberSpace
    exact ⟨inferInstance, t2Space_of_t1_of_wellFiltered_of_coherent_of_locallyCompact⟩
  · rintro ⟨_, _⟩
    have : KCSpace X := ⟨fun _ hK ↦ hK.isClosed⟩
    have : CoherentSpace X := coherentSpace_of_kcSpace
    have : SoberSpace X := soberSpace_of_t2Space
    exact ⟨{}, inferInstance⟩

/-- **Stone duality collapse**: a space is spectral and $T_1$ iff it is a Stone space
(compact, Hausdorff, and zero-dimensional). -/
theorem spectral_t1_iff_stone :
    (SpectralSpace X ∧ T1Space X) ↔ (CompactSpace X ∧ T2Space X ∧ ZeroDimensionalSpace X) := by
  constructor
  · rintro ⟨hSpec, hT1⟩
    obtain ⟨hComp, _, _, _⟩ := spectralSpace_iff_study.1 hSpec
    have : LocallyCompactSpace X := locallyCompactSpace_of_prespectralSpace
    have hSC : StablyCompactSpace X := {}
    obtain ⟨_, hT2⟩ := stablyCompact_t1_iff_compact_t2.1 ⟨hSC, hT1⟩
    have : KCSpace X := ⟨fun _ hK ↦ hK.isClosed⟩
    exact ⟨hComp, hT2, zeroDimensionalSpace_of_kcSpace_of_prespectral⟩
  · rintro ⟨hComp, hT2, _⟩
    obtain ⟨hSC, hT1⟩ := stablyCompact_t1_iff_compact_t2.2 ⟨hComp, hT2⟩
    have : LocallyCompactSpace X := hSC.toLocallyCompactSpace
    have : PrespectralSpace X := prespectralSpace_of_zeroDimensional_of_locallyCompact
    exact ⟨spectralSpace_iff_study.2
      ⟨hComp, inferInstance, hSC.toCoherentSpace, hSC.toSoberSpace⟩, hT1⟩

end PatchStablyCompactSpectral

/-! ### 7. Kleene fixed-point theorem on $d$-spaces -/

section KleeneFixedPoint

variable {X : Type u} [TopologicalSpace X]

/-- **Kleene fixed-point theorem on $d$-spaces**: if `X` is a $d$-space with a bottom element
`bot` and `f : X → X` is continuous, then the ascending chain `n ↦ f^[n] bot` has a least upper
bound `s` which is a fixed point of `f` and is the least pre-fixed point (hence least fixed point)
of `f`. -/
theorem kleene_leastFixedPoint [DSpace X] {bot : X} (hbot : ∀ x : X, SpecLE bot x)
    {f : X → X} (hf : Continuous f) :
    ∃ s : X,
      IsSpecLUB (Set.range fun n ↦ f^[n] bot) s ∧
      f s = s ∧
      (∀ y : X, SpecLE (f y) y → SpecLE s y) ∧
      (∀ y : X, f y = y → SpecLE s y) := by
  have : T0Space X := DSpace.t0
  have hstep : ∀ n : ℕ, SpecLE (f^[n] bot) (f^[n + 1] bot) := by
    intro n
    induction n with
    | zero => exact hbot (f bot)
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.map hf
  have hmono : ∀ {m n : ℕ}, m ≤ n → SpecLE (f^[m] bot) (f^[n] bot) := by
    intro m n hmn
    induction hmn with
    | refl => exact specLE_refl _
    | step _ ih => exact ih.trans (hstep _)
  let D : Set X := range fun n ↦ f^[n] bot
  have hDne : D.Nonempty := ⟨bot, 0, rfl⟩
  have hDdir : DirectedOn SpecLE D := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨f^[max m n] bot, ⟨max m n, rfl⟩,
      hmono (le_max_left m n), hmono (le_max_right m n)⟩
  obtain ⟨s, hs, hscl⟩ := DSpace.exists_lub_and_mem_closure D hDne hDdir
  have hle_fs : SpecLE s (f s) := by
    refine hs.2 (f s) ?_
    rintro _ ⟨n, rfl⟩
    have h1 : SpecLE (f^[n] bot) (f (f^[n] bot)) := by
      simpa [Function.iterate_succ_apply'] using hstep n
    have h2 : SpecLE (f (f^[n] bot)) (f s) := (hs.1 _ ⟨n, rfl⟩).map hf
    exact h1.trans h2
  have hfs_le : SpecLE (f s) s := by
    have hfs_cl : f s ∈ closure (f '' D) :=
      image_closure_subset_closure_image hf ⟨s, hscl, rfl⟩
    have hsub : f '' D ⊆ closure ({s} : Set X) := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hmem : f (f^[n] bot) ∈ D := ⟨n + 1, Function.iterate_succ_apply' f n bot⟩
      exact hs.1 _ hmem
    exact closure_minimal hsub isClosed_closure hfs_cl
  have hfix : f s = s := SpecLE.antisymm hfs_le hle_fs
  have hleast_pre : ∀ y : X, SpecLE (f y) y → SpecLE s y := by
    intro y hy
    refine hs.2 y ?_
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => exact hbot y
    | succ k ih =>
      dsimp only
      rw [Function.iterate_succ_apply']
      exact (ih.map hf).trans hy
  exact ⟨s, hs, hfix, hleast_pre, fun y hy ↦ hleast_pre y (by rw [hy]; exact specLE_refl y)⟩

end KleeneFixedPoint

end TopologyByExample
