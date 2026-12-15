/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactHausdorffCore

/-!
# Hereditarily paracompact and completely normal compact Hausdorff spaces

This file proves three ZFC structure theorems for compact Hausdorff spaces:

* `TopologyByExample.CompactHausdorff.compact_t2_hereditarilyParacompact_frechetUrysohn`:
  every compact Hausdorff hereditarily paracompact space is Fréchet–Urysohn (via the clopen
  `σ`-compact decomposition of locally compact paracompact spaces, Engelking 5.1.27).
* `TopologyByExample.CompactHausdorff.compact_t2_hereditarilyParacompact_scattered_eberlein`:
  every compact Hausdorff hereditarily paracompact scattered space is Eberlein compact.
* `TopologyByExample.CompactHausdorff.compact_t2_completelyNormal_sequential_frechetUrysohn`:
  every compact Hausdorff completely normal sequential space is Fréchet–Urysohn (Engelking 3.10.G).

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u

/-! ### Clopen σ-compact partition of locally compact paracompact spaces -/

/-- `n`-step chain reachability along intersecting members of a family `V : ι → Set Y`. -/
private def ChainReach {ι Y : Type u} (V : ι → Set Y) : ℕ → ι → ι → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, ChainReach V n i k ∧ (V k ∩ V j).Nonempty

private theorem chainReach_add {ι Y : Type u} {V : ι → Set Y} {n m : ℕ} {i k j : ι}
    (h1 : ChainReach V n i k) (h2 : ChainReach V m k j) : ChainReach V (n + m) i j := by
  induction m generalizing j with
  | zero =>
    rw [Nat.add_zero]
    exact h2 ▸ h1
  | succ m ih =>
    rcases h2 with ⟨l, hkl, hlj⟩
    exact ⟨l, ih hkl, hlj⟩

private theorem chainReach_symm {ι Y : Type u} {V : ι → Set Y} {n : ℕ} {i j : ι}
    (h : ChainReach V n i j) : ChainReach V n j i := by
  induction n generalizing j with
  | zero => exact h.symm
  | succ n ih =>
    rcases h with ⟨k, hik, hkj⟩
    have h1 : ChainReach V 1 j k := ⟨j, rfl, inter_comm (V k) (V j) ▸ hkj⟩
    have h2 : ChainReach V (1 + n) j i := chainReach_add h1 (ih hik)
    rwa [Nat.add_comm] at h2

private theorem finite_chainReach {ι Y : Type u} {V : ι → Set Y}
    (hfin : ∀ i : ι, {j : ι | (V i ∩ V j).Nonempty}.Finite) (n : ℕ) (i : ι) :
    {j : ι | ChainReach V n i j}.Finite := by
  induction n with
  | zero =>
    change {j : ι | i = j}.Finite
    simp
  | succ n ih =>
    have hEq : {j : ι | ChainReach V (n + 1) i j} =
        ⋃ k ∈ {k : ι | ChainReach V n i k}, {j : ι | (V k ∩ V j).Nonempty} := by
      ext j
      simp [ChainReach]
    rw [hEq]
    exact ih.biUnion fun k _ ↦ hfin k

/-- A locally finite family of sets meets a compact set in only finitely many indices. -/
private theorem locallyFinite_finite_inter_isCompact {ι Y : Type u} [TopologicalSpace Y]
    {V : ι → Set Y} (hlf : LocallyFinite V) {K : Set Y} (hK : IsCompact K) :
    {j : ι | (K ∩ V j).Nonempty}.Finite := by
  have hcov : ∀ y ∈ K, ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ {j : ι | (V j ∩ O).Nonempty}.Finite := by
    intro y _
    obtain ⟨t, ht, hfin⟩ := hlf y
    obtain ⟨O, hOt, hOo, hyO⟩ := mem_nhds_iff.1 ht
    exact ⟨O, hOo, hyO, hfin.subset fun j ⟨z, hzj, hzO⟩ ↦ ⟨z, hzj, hOt hzO⟩⟩
  choose O hOo hyO hOfin using hcov
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun y : K ↦ O y.val y.property)
    (fun y ↦ hOo y.val y.property) (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyO y hy⟩)
  refine (F.finite_toSet.biUnion fun y _ ↦ hOfin y.val y.property).subset ?_
  rintro j ⟨z, hzK, hzj⟩
  obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.1 (hFcov hzK)
  exact mem_iUnion₂.2 ⟨y, hyF, z, hzj, hzy⟩

/-- Any paracompact space covered by open sets with compact closures partitions into pairwise
disjoint clopen subsets, each a countable union of open sets with compact closures refining the
given cover (Engelking 5.1.27). -/
private theorem paracompact_clopen_sigmaCompact_partition
    {Y : Type u} [TopologicalSpace Y] [ParacompactSpace Y]
    {𝒰 : Set (Set Y)} (h𝒰o : ∀ u ∈ 𝒰, IsOpen u)
    (h𝒰c : ∀ u ∈ 𝒰, IsCompact (closure u)) (h𝒰cov : ⋃₀ 𝒰 = univ) :
    ∃ (ι : Type u) (P : ι → Set Y) (W : ι → Set (Set Y)),
      (∀ i, IsClopen (P i)) ∧
      Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
      (⋃ i, P i = univ) ∧
      (∀ i, (W i).Countable) ∧
      (∀ i, ⋃₀ W i = P i) ∧
      (∀ i, ∀ w ∈ W i, IsOpen w ∧ IsCompact (closure w) ∧ ∃ u ∈ 𝒰, w ⊆ u) := by
  obtain ⟨𝒱, h𝒱o, h𝒱cov, h𝒱lf, h𝒱ref⟩ :=
    paracompactSpace_iff_sets.1 inferInstance 𝒰 h𝒰o h𝒰cov
  let V : 𝒱 → Set Y := Subtype.val
  have hVcomp : ∀ v : 𝒱, IsCompact (closure (V v)) := fun v ↦ by
    obtain ⟨u, hu𝒰, hvu⟩ := h𝒱ref v.val v.property
    exact (h𝒰c u hu𝒰).of_isClosed_subset isClosed_closure (closure_mono hvu)
  have hVfin : ∀ v : 𝒱, {w : 𝒱 | (V v ∩ V w).Nonempty}.Finite := fun v ↦
    (locallyFinite_finite_inter_isCompact h𝒱lf (hVcomp v)).subset
      fun w ⟨z, hzv, hzw⟩ ↦ ⟨z, subset_closure hzv, hzw⟩
  let Rel : 𝒱 → 𝒱 → Prop := fun v w ↦ ∃ n : ℕ, ChainReach V n v w
  have hRel_refl : ∀ v : 𝒱, Rel v v := fun v ↦ ⟨0, rfl⟩
  have hRel_symm : ∀ {v w : 𝒱}, Rel v w → Rel w v := fun ⟨n, h⟩ ↦ ⟨n, chainReach_symm h⟩
  have hRel_trans : ∀ {a b c : 𝒱}, Rel a b → Rel b c → Rel a c :=
    fun ⟨n, h1⟩ ⟨m, h2⟩ ↦ ⟨n + m, chainReach_add h1 h2⟩
  let cls : 𝒱 → Set 𝒱 := fun v ↦ {w : 𝒱 | Rel v w}
  have hcls_cnt : ∀ v : 𝒱, (cls v).Countable := fun v ↦ by
    have hEq : cls v = ⋃ n : ℕ, {w : 𝒱 | ChainReach V n v w} := by
      ext w; simp [cls, Rel]
    rw [hEq]
    exact countable_iUnion fun n ↦ (finite_chainReach hVfin n v).countable
  let Classes : Set (Set 𝒱) := range cls
  let P : Classes → Set Y := fun C ↦ ⋃ v ∈ C.val, V v
  let W : Classes → Set (Set Y) := fun C ↦ V '' C.val
  have hPo : ∀ C : Classes, IsOpen (P C) := fun C ↦
    isOpen_biUnion fun v _ ↦ h𝒱o v.val v.property
  have hPdisj : Pairwise fun C₁ C₂ : Classes ↦ Disjoint (P C₁) (P C₂) := by
    intro C₁ C₂ hne
    rw [disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨v₁, hv₁, hyv₁⟩ := mem_iUnion₂.1 hy₁
    obtain ⟨v₂, hv₂, hyv₂⟩ := mem_iUnion₂.1 hy₂
    have h12 : Rel v₁ v₂ := ⟨1, v₁, rfl, y, hyv₁, hyv₂⟩
    apply hne
    apply Subtype.ext
    rcases C₁.property with ⟨a₁, ha₁⟩
    rcases C₂.property with ⟨a₂, ha₂⟩
    rw [← ha₁] at hv₁ ⊢
    rw [← ha₂] at hv₂ ⊢
    ext w
    exact ⟨fun hw ↦ hRel_trans hv₂ (hRel_trans (hRel_symm h12) (hRel_trans (hRel_symm hv₁) hw)),
      fun hw ↦ hRel_trans hv₁ (hRel_trans h12 (hRel_trans (hRel_symm hv₂) hw))⟩
  have hPcov : ⋃ C : Classes, P C = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨v, hv𝒱, hyv⟩ := mem_sUnion.1 (h𝒱cov.symm ▸ mem_univ y)
    let v' : 𝒱 := ⟨v, hv𝒱⟩
    exact mem_iUnion.2 ⟨⟨cls v', v', rfl⟩, mem_iUnion₂.2 ⟨v', hRel_refl v', hyv⟩⟩
  have hPclopen : ∀ C : Classes, IsClopen (P C) := fun C ↦ by
    refine ⟨?_, hPo C⟩
    rw [← isOpen_compl_iff]
    have hEq : (P C)ᶜ = ⋃ (C' : Classes) (_ : C' ≠ C), P C' := by
      ext y
      simp only [mem_compl_iff, mem_iUnion]
      constructor
      · intro hy
        obtain ⟨C', hyC'⟩ := mem_iUnion.1 (hPcov.symm ▸ mem_univ y)
        exact ⟨C', fun h ↦ hy (h ▸ hyC'), hyC'⟩
      · rintro ⟨C', hne, hyC'⟩ hyC
        exact disjoint_left.1 (hPdisj hne) hyC' hyC
    rw [hEq]
    exact isOpen_iUnion fun C' ↦ isOpen_iUnion fun _ ↦ hPo C'
  refine ⟨Classes, P, W, hPclopen, hPdisj, hPcov, ?_, ?_, ?_⟩
  · rintro ⟨C, v, rfl⟩
    exact (hcls_cnt v).image V
  · intro C
    ext y
    simp only [W, P, mem_sUnion, mem_image, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨v, hvC, rfl⟩, hyv⟩
      exact ⟨v, hvC, hyv⟩
    · rintro ⟨v, hvC, hyv⟩
      exact ⟨V v, ⟨v, hvC, rfl⟩, hyv⟩
  · rintro C _ ⟨v, _, rfl⟩
    exact ⟨h𝒱o v.val v.property, hVcomp v, h𝒱ref v.val v.property⟩

/-! ### Theorem 1: Compact Hausdorff hereditarily paracompact spaces are Fréchet–Urysohn -/

/-- Every compact Hausdorff hereditarily paracompact space is Fréchet–Urysohn. -/
theorem compact_t2_hereditarilyParacompact_frechetUrysohn
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [HereditarilyParacompactSpace X] : FrechetUrysohnSpace X := by
  classical
  refine ⟨fun S x hx ↦ ?_⟩
  by_cases hxS : x ∈ S
  · exact ⟨fun _ ↦ x, fun _ ↦ hxS, tendsto_const_nhds⟩
  let Y : Set X := {y : X | y ≠ x}
  have hSY : S ⊆ Y := fun y hyS heq ↦ hxS (heq ▸ hyS)
  have : ParacompactSpace Y := HereditarilyParacompactSpace.out Y
  let 𝒰 : Set (Set Y) := {u : Set Y | IsOpen u ∧ IsCompact (closure u)}
  have h𝒰cov : ⋃₀ 𝒰 = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨Uy, Vx, hUyo, hVxo, hyUy, hxVx, hdisj⟩ := t2_separation y.property
    let u : Set Y := Subtype.val ⁻¹' Uy
    have huo : IsOpen u := hUyo.preimage continuous_subtype_val
    have hcl_sub : closure (Subtype.val '' u) ⊆ Y := by
      have h1 : Subtype.val '' u ⊆ Vxᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact fun hzVx ↦ disjoint_left.1 hdisj hz hzVx
      refine (closure_minimal h1 hVxo.isClosed_compl).trans fun z hz heq ↦ hz (heq ▸ hxVx)
    have huc : IsCompact (closure u) := by
      rw [Topology.IsInducing.subtypeVal.isCompact_iff,
        Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
        image_preimage_eq_iff.2 (by rwa [Subtype.range_coe])]
      exact isClosed_closure.isCompact
    exact mem_sUnion.2 ⟨u, ⟨huo, huc⟩, hyUy⟩
  obtain ⟨ι, P, W, hPclopen, hPdisj, hPcov, hWc, hWcov, hWprop⟩ :=
    paracompact_clopen_sigmaCompact_partition (𝒰 := 𝒰) (fun _ h ↦ h.1) (fun _ h ↦ h.2) h𝒰cov
  let S' : Set Y := Subtype.val ⁻¹' S
  let I : Set ι := {i : ι | (S' ∩ P i).Nonempty}
  have hKcomp : ∀ {O : Set X}, IsOpen O → x ∈ O → IsCompact (Subtype.val ⁻¹' Oᶜ : Set Y) := by
    intro O hOo hxO
    have hsub : Oᶜ ⊆ Y := fun y hy heq ↦ hy (heq ▸ hxO)
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      image_preimage_eq_iff.2 (by rwa [Subtype.range_coe])]
    exact hOo.isClosed_compl.isCompact
  by_cases hIinf : I.Infinite
  · let e := hIinf.natEmbedding
    have he_inj : Injective (fun n ↦ (e n).val) := Subtype.val_injective.comp e.injective
    choose s' hs'S hs'P using fun n : ℕ ↦ (e n).property
    refine ⟨fun n ↦ (s' n).val, hs'S, ?_⟩
    rw [tendsto_nhds]
    intro O hOo hxO
    obtain ⟨F, hFcov⟩ := (hKcomp hOo hxO).elim_finite_subcover P (fun i ↦ (hPclopen i).isOpen)
      (fun y _ ↦ hPcov.symm ▸ mem_univ y)
    have hfin : {n : ℕ | (e n).val ∈ F}.Finite := F.finite_toSet.preimage he_inj.injOn
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine eventually_atTop.2 ⟨M + 1, fun n hn ↦ ?_⟩
    by_contra hnot
    obtain ⟨j, hjF, hjP⟩ := mem_iUnion₂.1 (hFcov hnot)
    have heq : (e n).val = j := by
      by_contra hne
      exact disjoint_left.1 (hPdisj hne) (hs'P n) hjP
    have hle : n ≤ M := hM (show (e n).val ∈ F from heq ▸ hjF)
    omega
  · have hIfin : I.Finite := Set.not_infinite.1 hIinf
    let Z : Set Y := ⋃ i ∈ I, P i
    have hZc : IsClosed Z := hIfin.isClosed_biUnion fun i _ ↦ (hPclopen i).isClosed
    have hS'Z : S' ⊆ Z := fun y hyS' ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hPcov.symm ▸ mem_univ y)
      exact mem_iUnion₂.2 ⟨i, ⟨y, hyS', hi⟩, hi⟩
    let 𝒲 : Set (Set Y) := ⋃ i ∈ I, W i
    have h𝒲c : 𝒲.Countable := hIfin.countable.biUnion fun i _ ↦ hWc i
    have h𝒲cov : ⋃₀ 𝒲 = Z := by
      ext y
      simp only [𝒲, Z, mem_sUnion, mem_iUnion]
      constructor
      · rintro ⟨w, ⟨i, hiI, hw⟩, hyw⟩
        exact ⟨i, hiI, hWcov i ▸ mem_sUnion.2 ⟨w, hw, hyw⟩⟩
      · rintro ⟨i, hiI, hyP⟩
        obtain ⟨w, hw, hyw⟩ := mem_sUnion.1 ((hWcov i).symm ▸ hyP)
        exact ⟨w, ⟨i, hiI, hw⟩, hyw⟩
    have h𝒲ne : 𝒲.Nonempty := by
      by_contra hne
      have hZemp : Z = ∅ := by
        rw [← h𝒲cov, not_nonempty_iff_eq_empty.1 hne, sUnion_empty]
      have hSemp : S = ∅ := by
        refine eq_empty_of_forall_notMem fun y hyS ↦ ?_
        have : (⟨y, hSY hyS⟩ : Y) ∈ Z := hS'Z hyS
        rw [hZemp] at this
        exact this
      rw [hSemp, closure_empty] at hx
      exact hx
    have : Countable 𝒲 := h𝒲c.to_subtype
    have : Nonempty 𝒲 := h𝒲ne.to_subtype
    obtain ⟨w, hw_surj⟩ := exists_surjective_nat 𝒲
    have hw_open : ∀ k : ℕ, IsOpen (w k).val := fun k ↦ by
      obtain ⟨i, _, hwi⟩ := mem_iUnion₂.1 (w k).property
      exact (hWprop i _ hwi).1
    have hw_comp : ∀ k : ℕ, IsCompact (closure (w k).val) := fun k ↦ by
      obtain ⟨i, _, hwi⟩ := mem_iUnion₂.1 (w k).property
      exact (hWprop i _ hwi).2.1
    let K : ℕ → Set X := fun n ↦ ⋃ k ≤ n, Subtype.val '' closure (w k).val
    have hKc : ∀ n, IsClosed (K n) := fun n ↦
      (finite_le_nat n).isClosed_biUnion fun k _ ↦
        ((hw_comp k).image continuous_subtype_val).isClosed
    have hxK : ∀ n, x ∉ K n := fun n hxKn ↦ by
      obtain ⟨k, _, y, _, hyx⟩ := mem_iUnion₂.1 hxKn
      exact y.property hyx
    have hpick : ∀ n : ℕ, ∃ y ∈ S, y ∉ K n := fun n ↦ by
      obtain ⟨y, hyKc, hyS⟩ := mem_closure_iff.1 hx (K n)ᶜ (hKc n).isOpen_compl (hxK n)
      exact ⟨y, hyS, hyKc⟩
    choose s hsS hsK using hpick
    refine ⟨s, hsS, ?_⟩
    rw [tendsto_nhds]
    intro O hOo hxO
    let L : Set Y := (Subtype.val ⁻¹' Oᶜ) ∩ Z
    have hLcomp : IsCompact L := (hKcomp hOo hxO).inter_right hZc
    have hLcov : L ⊆ ⋃ k : ℕ, (w k).val := fun y ⟨_, hyZ⟩ ↦ by
      obtain ⟨u, hu𝒲, hyu⟩ := mem_sUnion.1 (h𝒲cov.symm ▸ hyZ)
      obtain ⟨k, hk⟩ := hw_surj ⟨u, hu𝒲⟩
      exact mem_iUnion.2 ⟨k, (congrArg Subtype.val hk).symm ▸ hyu⟩
    obtain ⟨F, hFcov⟩ := hLcomp.elim_finite_subcover (fun k ↦ (w k).val) hw_open hLcov
    refine eventually_atTop.2 ⟨F.sup id, fun n hn ↦ ?_⟩
    by_contra hnot
    let y : Y := ⟨s n, hSY (hsS n)⟩
    have hyL : y ∈ L := ⟨hnot, hS'Z (hsS n)⟩
    obtain ⟨k, hkF, hywk⟩ := mem_iUnion₂.1 (hFcov hyL)
    have hkn : k ≤ n := le_trans (Finset.le_sup (f := id) hkF) hn
    exact hsK n (mem_iUnion₂.2 ⟨k, hkn, y, subset_closure hywk, rfl⟩)

/-! ### Theorem 2: Compact Hausdorff hereditarily paracompact scattered spaces are Eberlein -/

/-- Every empty space is Eberlein compact. -/
private theorem eberleinCompactSpace_of_isEmpty {A : Type u} [TopologicalSpace A] [IsEmpty A] :
    EberleinCompactSpace A :=
  ⟨⟨inferInstance, inferInstance, PEmpty, isEmptyElim,
    ⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, isEmptyElim⟩⟩

/-- Any compact space that embeds into an Eberlein compact space is Eberlein compact. -/
private theorem eberleinCompactSpace_of_isEmbedding {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace A] [hB : EberleinCompactSpace B]
    {f : A → B} (hf : IsEmbedding f) : EberleinCompactSpace A := by
  rcases hB.out with ⟨_, _, Γ, e, he, hc0⟩
  exact ⟨⟨inferInstance, hf.t2Space, Γ, e ∘ f, he.comp hf, fun a ε hε ↦ hc0 (f a) ε hε⟩⟩

/-- A compact Hausdorff space partitioned into pairwise disjoint clopen Eberlein compact subsets
together with at most one remaining point is Eberlein compact. -/
private theorem eberleinCompact_of_clopen_partition_subsingleton_compl
    {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {ι : Type u} {L : ι → Set K}
    (hLclopen : ∀ i, IsClopen (L i))
    (hLdisj : Pairwise fun i j ↦ Disjoint (L i) (L j))
    (hLsub : (⋃ i, L i)ᶜ.Subsingleton)
    (hLeb : ∀ i, EberleinCompactSpace (L i)) :
    EberleinCompactSpace K := by
  classical
  have hdata : ∀ i : ι, ∃ (Γ : Type u) (φ : L i → (Γ → ℝ)), IsEmbedding φ ∧
      ∀ (y : L i) (ε : ℝ), 0 < ε → {γ : Γ | ε ≤ |φ y γ|}.Finite := fun i ↦ (hLeb i).out.2.2
  choose Γ φ hφemb hφc0 using hdata
  let Γ' : Type u := ι ⊕ Σ i : ι, Γ i
  let e : K → (Γ' → ℝ) := fun y α ↦
    match α with
    | Sum.inl i => if y ∈ L i then 1 else 0
    | Sum.inr ⟨i, γ⟩ => if h : y ∈ L i then φ i ⟨y, h⟩ γ else 0
  have he_cont : Continuous e := by
    refine continuous_pi fun α ↦ ?_
    rcases α with i | ⟨i, γ⟩
    · rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ L i
      · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
        filter_upwards [(hLclopen i).isOpen.mem_nhds hy] with z hz
        simp [e, hz]
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(hLclopen i).isClosed.isOpen_compl.mem_nhds hy] with z hz
        have hz' : z ∉ L i := hz
        simp [e, hz']
    · rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ L i
      · have hOn : ContinuousOn (fun z : K ↦ e z (Sum.inr ⟨i, γ⟩)) (L i) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hEq : (L i).domRestrict (fun z : K ↦ e z (Sum.inr ⟨i, γ⟩)) =
              fun z : L i ↦ φ i z γ := by
            funext z
            simp [Set.domRestrict, e]
          rw [hEq]
          exact (continuous_apply γ).comp (hφemb i).continuous
        exact hOn.continuousAt ((hLclopen i).isOpen.mem_nhds hy)
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(hLclopen i).isClosed.isOpen_compl.mem_nhds hy] with z hz
        have hz' : z ∉ L i := hz
        simp [e, hz']
  have he_inj : Injective e := by
    intro y₁ y₂ h
    by_cases h1 : y₁ ∈ ⋃ i, L i
    · obtain ⟨i, hy₁⟩ := mem_iUnion.1 h1
      have hval := congrFun h (Sum.inl i)
      simp only [e, hy₁, ite_true] at hval
      have hy₂ : y₂ ∈ L i := by
        by_contra hnot
        simp [hnot] at hval
      have hφeq : φ i ⟨y₁, hy₁⟩ = φ i ⟨y₂, hy₂⟩ := by
        funext γ
        have hγ := congrFun h (Sum.inr ⟨i, γ⟩)
        simpa [e, hy₁, hy₂] using hγ
      exact congrArg Subtype.val ((hφemb i).injective hφeq)
    · have h2 : y₂ ∉ ⋃ i, L i := by
        intro h2
        obtain ⟨i, hy₂⟩ := mem_iUnion.1 h2
        have hy₁ : y₁ ∉ L i := fun hy₁ ↦ h1 (mem_iUnion.2 ⟨i, hy₁⟩)
        have hval := congrFun h (Sum.inl i)
        simp [e, hy₁, hy₂] at hval
      exact hLsub h1 h2
  have hc0 : ∀ (y : K) (ε : ℝ), 0 < ε → {α : Γ' | ε ≤ |e y α|}.Finite := by
    intro y ε hε
    by_cases hy : y ∈ ⋃ i, L i
    · obtain ⟨i, hyi⟩ := mem_iUnion.1 hy
      let S : Set (Γ i) := {γ : Γ i | ε ≤ |φ i ⟨y, hyi⟩ γ|}
      have hSf : S.Finite := hφc0 i ⟨y, hyi⟩ ε hε
      refine ((finite_singleton (Sum.inl i)).union
        (hSf.image fun γ ↦ Sum.inr ⟨i, γ⟩)).subset ?_
      rintro (j | ⟨j, γ⟩) hmem
      · by_cases hji : j = i
        · exact Or.inl (congrArg Sum.inl hji)
        · have hyj : y ∉ L j := fun hyj ↦ disjoint_left.1 (hLdisj hji) hyj hyi
          have h0 : e y (Sum.inl j) = 0 := by simp [e, hyj]
          have : ε ≤ |(0 : ℝ)| := by change ε ≤ |e y (Sum.inl j)| at hmem; rwa [h0] at hmem
          rw [abs_zero] at this
          exact False.elim (not_lt_of_ge this hε)
      · by_cases hji : j = i
        · subst hji
          have hval : e y (Sum.inr ⟨j, γ⟩) = φ j ⟨y, hyi⟩ γ := by simp [e, hyi]
          exact Or.inr ⟨γ, by change ε ≤ |e y (Sum.inr ⟨j, γ⟩)| at hmem; rwa [hval] at hmem, rfl⟩
        · have hyj : y ∉ L j := fun hyj ↦ disjoint_left.1 (hLdisj hji) hyj hyi
          have h0 : e y (Sum.inr ⟨j, γ⟩) = 0 := by simp [e, hyj]
          have : ε ≤ |(0 : ℝ)| := by change ε ≤ |e y (Sum.inr ⟨j, γ⟩)| at hmem; rwa [h0] at hmem
          rw [abs_zero] at this
          exact False.elim (not_lt_of_ge this hε)
    · refine finite_empty.subset fun α hmem ↦ ?_
      have h0 : e y α = 0 := by
        rcases α with j | ⟨j, γ⟩ <;>
          have hyj : y ∉ L j := fun hyj ↦ hy (mem_iUnion.2 ⟨j, hyj⟩) <;>
          simp [e, hyj]
      have : ε ≤ |(0 : ℝ)| := by simpa only [mem_ofPred_eq, h0] using hmem
      rw [abs_zero] at this
      exact not_lt_of_ge this hε
  exact ⟨⟨inferInstance, inferInstance, Γ', e, (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

/-- Disjointifying a sequence of sets `D : ℕ → Set X` preserves the union and yields pairwise
disjoint subsets. -/
private theorem iUnion_sdiff_lt_eq {α : Type u} (D : ℕ → Set α) :
    (⋃ n : ℕ, D n \ ⋃ j < n, D j) = ⋃ n : ℕ, D n := by
  classical
  ext x
  simp only [mem_iUnion, Set.mem_sdiff, not_exists]
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨n, hn⟩
  · intro h
    exact ⟨Nat.find h, Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩

/-- If a clopen set `K` in a compact Hausdorff hereditarily paracompact zero-dimensional space
has the property that every point of `K \ {x}` admits a clopen Eberlein compact neighbourhood,
then `K` itself is Eberlein compact. -/
private theorem eberleinCompact_of_clopen_punctured_local_eberlein
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [HereditarilyParacompactSpace X] [ZeroDimensionalSpace X]
    {K : Set X} (hKclopen : IsClopen K) {x : X}
    (hloc : ∀ y ∈ K, y ≠ x → ∃ U : Set X, IsClopen U ∧ y ∈ U ∧ EberleinCompactSpace U) :
    EberleinCompactSpace K := by
  classical
  let Y : Set X := K \ {x}
  have hYo : IsOpen Y := hKclopen.isOpen.sdiff isClosed_singleton
  have : ParacompactSpace Y := HereditarilyParacompactSpace.out Y
  let 𝒰 : Set (Set Y) :=
    {u : Set Y | IsClopen (Subtype.val '' u) ∧ EberleinCompactSpace (Subtype.val '' u)}
  have h𝒰o : ∀ u ∈ 𝒰, IsOpen u := fun u hu ↦ by
    have hEq : u = Subtype.val ⁻¹' (Subtype.val '' u) :=
      (Subtype.val_injective.preimage_image u).symm
    rw [hEq]
    exact hu.1.isOpen.preimage continuous_subtype_val
  have h𝒰c : ∀ u ∈ 𝒰, IsCompact (closure u) := fun u hu ↦ by
    have hEq : u = Subtype.val ⁻¹' (Subtype.val '' u) :=
      (Subtype.val_injective.preimage_image u).symm
    have hucl : IsClosed u := by
      rw [hEq]
      exact hu.1.isClosed.preimage continuous_subtype_val
    rw [hucl.closure_eq, Topology.IsInducing.subtypeVal.isCompact_iff]
    exact hu.1.isClosed.isCompact
  have h𝒰cov : ⋃₀ 𝒰 = univ := by
    refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨U, hUclopen, hyU, hUeb⟩ := hloc y.val y.property.1 y.property.2
    obtain ⟨C, hCclopen, hyC, hCsub⟩ :=
      exists_isClopen_mem_of_isOpen (hUclopen.isOpen.inter hYo) ⟨hyU, y.property⟩
    have hCY : C ⊆ Y := hCsub.trans inter_subset_right
    have hCU : C ⊆ U := hCsub.trans inter_subset_left
    let u : Set Y := Subtype.val ⁻¹' C
    have himg : Subtype.val '' u = C := image_preimage_eq_iff.2 (by rwa [Subtype.range_coe])
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCclopen.isClosed.isCompact
    have hCeb : EberleinCompactSpace C :=
      eberleinCompactSpace_of_isEmbedding (f := Set.inclusion hCU)
        ((continuous_inclusion hCU).isClosedEmbedding (Set.inclusion_injective hCU)).isEmbedding
    exact mem_sUnion.2 ⟨u, ⟨himg.symm ▸ hCclopen, himg.symm ▸ hCeb⟩, hyC⟩
  obtain ⟨ι, P, W, hPclopen, hPdisj, hPcov, hWc, hWcov, hWprop⟩ :=
    paracompact_clopen_sigmaCompact_partition h𝒰o h𝒰c h𝒰cov
  have hpiece : ∀ i : ι, ∃ D : ℕ → Set X, (∀ n, IsClopen (D n)) ∧
      (∀ n, D n ⊆ Subtype.val '' P i) ∧ (∀ n, EberleinCompactSpace (D n)) ∧
      (⋃ n, D n) = Subtype.val '' P i := by
    intro i
    by_cases hWne : (W i).Nonempty
    · have : Countable (W i) := (hWc i).to_subtype
      have : Nonempty (W i) := hWne.to_subtype
      obtain ⟨w, hw_surj⟩ := exists_surjective_nat (W i)
      have hstep : ∀ n : ℕ, ∃ D : Set X, IsClopen D ∧ Subtype.val '' (w n).val ⊆ D ∧
          D ⊆ Subtype.val '' P i ∧ EberleinCompactSpace D := by
        intro n
        obtain ⟨_, hwcomp, u, hu𝒰, hwu⟩ := hWprop i (w n).val (w n).property
        have hcl_sub_P : closure (w n).val ⊆ P i :=
          closure_minimal (hWcov i ▸ subset_sUnion_of_mem (w n).property) (hPclopen i).isClosed
        have hucl : IsClosed u := by
          have hEq : u = Subtype.val ⁻¹' (Subtype.val '' u) :=
            (Subtype.val_injective.preimage_image u).symm
          rw [hEq]
          exact hu𝒰.1.isClosed.preimage continuous_subtype_val
        have hcl_sub_u : closure (w n).val ⊆ u := closure_minimal hwu hucl
        have hZclosed : IsClosed (Subtype.val '' closure (w n).val) :=
          (hwcomp.image continuous_subtype_val).isClosed
        have hOopen : IsOpen ((Subtype.val '' P i) ∩ (Subtype.val '' u)) :=
          (hYo.isOpenMap_subtype_val _ (hPclopen i).isOpen).inter hu𝒰.1.isOpen
        have hZO : Subtype.val '' closure (w n).val ⊆
            (Subtype.val '' P i) ∩ (Subtype.val '' u) :=
          subset_inter (image_mono hcl_sub_P) (image_mono hcl_sub_u)
        obtain ⟨D, hDclopen, hZD, hDO⟩ :=
          exists_clopen_of_closed_subset_open hZclosed hOopen hZO
        have : CompactSpace D := isCompact_iff_compactSpace.1 hDclopen.isClosed.isCompact
        have hDU : D ⊆ Subtype.val '' u := hDO.trans inter_subset_right
        have : EberleinCompactSpace (Subtype.val '' u) := hu𝒰.2
        have hDeb : EberleinCompactSpace D :=
          eberleinCompactSpace_of_isEmbedding (f := Set.inclusion hDU)
            ((continuous_inclusion hDU).isClosedEmbedding
              (Set.inclusion_injective hDU)).isEmbedding
        exact ⟨D, hDclopen, (image_mono subset_closure).trans hZD,
          hDO.trans inter_subset_left, hDeb⟩
      choose D hDclopen hwD hDP hDeb using hstep
      refine ⟨D, hDclopen, hDP, hDeb, Subset.antisymm (iUnion_subset hDP) ?_⟩
      rintro _ ⟨y, hyP, rfl⟩
      obtain ⟨v, hvW, hyv⟩ := mem_sUnion.1 ((hWcov i).symm ▸ hyP)
      obtain ⟨n, hn⟩ := hw_surj ⟨v, hvW⟩
      exact mem_iUnion.2 ⟨n, hwD n ⟨y, (congrArg Subtype.val hn).symm ▸ hyv, rfl⟩⟩
    · have hPemp : P i = ∅ := by
        rw [← hWcov i, not_nonempty_iff_eq_empty.1 hWne, sUnion_empty]
      refine ⟨fun _ ↦ ∅, fun _ ↦ isClopen_empty, fun _ ↦ empty_subset _,
        fun _ ↦ eberleinCompactSpace_of_isEmpty, ?_⟩
      simp [hPemp]
  choose D hDclopen hDP hDeb hDcov using hpiece
  let L' : ι × ULift.{u} ℕ → Set X := fun p ↦ D p.1 p.2.down \ ⋃ j < p.2.down, D p.1 j
  have hL'clopen : ∀ p, IsClopen (L' p) := fun p ↦
    (hDclopen p.1 p.2.down).diff ((finite_lt_nat p.2.down).isClopen_biUnion fun j _ ↦
      hDclopen p.1 j)
  have hL'subP : ∀ p, L' p ⊆ Subtype.val '' P p.1 := fun p ↦ sdiff_subset.trans (hDP p.1 p.2.down)
  have hL'disj : Pairwise fun p q ↦ Disjoint (L' p) (L' q) := by
    rintro ⟨i₁, ⟨n₁⟩⟩ ⟨i₂, ⟨n₂⟩⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hn : n₁ ≠ n₂ := fun h ↦ hne (by subst h; rfl)
      rw [disjoint_left]
      intro z hz₁ hz₂
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact hz₂.2 (mem_iUnion₂.2 ⟨n₁, hlt, hz₁.1⟩)
      · exact hz₁.2 (mem_iUnion₂.2 ⟨n₂, hgt, hz₂.1⟩)
    · exact ((hPdisj hi).image Subtype.val_injective.injOn (subset_univ _) (subset_univ _)).mono
        (hL'subP _) (hL'subP _)
  have hL'cov : (⋃ p, L' p) = Y := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hzp⟩ := mem_iUnion.1 hz
      exact Subtype.coe_image_subset Y _ (hL'subP p hzp)
    · intro hzY
      obtain ⟨i, hiP⟩ := mem_iUnion.1 (hPcov.symm ▸ mem_univ (⟨z, hzY⟩ : Y))
      have hzD : z ∈ ⋃ n, D i n := hDcov i ▸ ⟨⟨z, hzY⟩, hiP, rfl⟩
      rw [← iUnion_sdiff_lt_eq (D i)] at hzD
      obtain ⟨n, hzn⟩ := mem_iUnion.1 hzD
      exact mem_iUnion.2 ⟨(i, ULift.up n), hzn⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKclopen.isClosed.isCompact
  let L : ι × ULift.{u} ℕ → Set K := fun p ↦ Subtype.val ⁻¹' L' p
  have hLclopen : ∀ p, IsClopen (L p) := fun p ↦ (hL'clopen p).preimage continuous_subtype_val
  have hLdisj : Pairwise fun p q ↦ Disjoint (L p) (L q) := fun _ _ hne ↦
    (hL'disj hne).preimage Subtype.val
  have hLsub : (⋃ p, L p)ᶜ.Subsingleton := by
    intro a ha b hb
    apply Subtype.ext
    have ha' : a.val ∉ Y := fun haY ↦ by
      obtain ⟨p, hap⟩ := mem_iUnion.1 (hL'cov.symm ▸ haY)
      exact ha (mem_iUnion.2 ⟨p, hap⟩)
    have hb' : b.val ∉ Y := fun hbY ↦ by
      obtain ⟨p, hbp⟩ := mem_iUnion.1 (hL'cov.symm ▸ hbY)
      exact hb (mem_iUnion.2 ⟨p, hbp⟩)
    have hax : a.val = x := by
      by_contra hne
      exact ha' ⟨a.property, hne⟩
    have hbx : b.val = x := by
      by_contra hne
      exact hb' ⟨b.property, hne⟩
    exact hax.trans hbx.symm
  have hLeb : ∀ p, EberleinCompactSpace (L p) := fun p ↦ by
    have : CompactSpace (L p) := isCompact_iff_compactSpace.1 (hLclopen p).isClosed.isCompact
    have : EberleinCompactSpace (D p.1 p.2.down) := hDeb p.1 p.2.down
    let f : L p → D p.1 p.2.down := fun z ↦ ⟨z.val.val, z.property.1⟩
    have hf_cont : Continuous f :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hf_inj : Injective f := fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun a : D p.1 p.2.down ↦ a.val) h))
    exact eberleinCompactSpace_of_isEmbedding (hf_cont.isClosedEmbedding hf_inj).isEmbedding
  exact eberleinCompact_of_clopen_partition_subsingleton_compl hLclopen hLdisj hLsub hLeb

/-- Every compact Hausdorff hereditarily paracompact scattered space is Eberlein compact. -/
theorem compact_t2_hereditarilyParacompact_scattered_eberlein
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [HereditarilyParacompactSpace X] [ScatteredSpace X] : EberleinCompactSpace X := by
  classical
  have : ZeroDimensionalSpace X := inferInstance
  let E : Set X := {x : X | ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ EberleinCompactSpace U}
  let F : Set X := Eᶜ
  have hFempty : F = ∅ := by
    by_contra hFne
    obtain ⟨x, hxF, V, hVnhd, hVF⟩ :=
      ScatteredSpace.exists_isolated (nonempty_iff_ne_empty.mpr hFne)
    obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hVnhd
    obtain ⟨K, hKclopen, hxK, hKV'⟩ := exists_isClopen_mem_of_isOpen hV'o hxV'
    have hKF : ∀ y ∈ K, y ≠ x → y ∈ E := fun y hyK hyx ↦ by
      by_contra hyE
      exact hyx (hVF ⟨hV'V (hKV' hyK), hyE⟩)
    exact hxF ⟨K, hKclopen, hxK, eberleinCompact_of_clopen_punctured_local_eberlein hKclopen hKF⟩
  have hEuniv : ∀ x : X, x ∈ E := fun x ↦ by
    by_contra hxE
    have : x ∈ F := hxE
    rw [hFempty] at this
    exact this
  choose U hUclopen hxU hUeb using hEuniv
  obtain ⟨t, htcov⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hUclopen x).isOpen)
    (fun x _ ↦ mem_iUnion.2 ⟨x, hxU x⟩)
  let eqv : Fin t.card ≃ t := t.equivFin.symm
  let D : ℕ → Set X := fun n ↦ if h : n < t.card then U (eqv ⟨n, h⟩).val else ∅
  have hDclopen : ∀ n, IsClopen (D n) := fun n ↦ by
    by_cases h : n < t.card
    · simpa only [D, h, dite_true] using hUclopen (eqv ⟨n, h⟩).val
    · simpa only [D, h, dite_false] using (isClopen_empty : IsClopen (∅ : Set X))
  have hDeb : ∀ n, EberleinCompactSpace (D n) := fun n ↦ by
    by_cases h : n < t.card
    · have hEq : D n = U (eqv ⟨n, h⟩).val := by simp [D, h]
      exact (Homeomorph.eberleinCompactSpace_iff (Homeomorph.setCongr hEq)).2 (hUeb _)
    · have hEq : D n = ∅ := by simp [D, h]
      exact (Homeomorph.eberleinCompactSpace_iff (Homeomorph.setCongr hEq)).2
        eberleinCompactSpace_of_isEmpty
  let L : ULift.{u} ℕ → Set X := fun n ↦ D n.down \ ⋃ j < n.down, D j
  have hLclopen : ∀ n, IsClopen (L n) := fun n ↦
    (hDclopen n.down).diff ((finite_lt_nat n.down).isClopen_biUnion fun j _ ↦ hDclopen j)
  have hLdisj : Pairwise fun m n ↦ Disjoint (L m) (L n) := by
    rintro ⟨m⟩ ⟨n⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (congrArg ULift.up h)
    rw [disjoint_left]
    intro z hzm hzn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hzn.2 (mem_iUnion₂.2 ⟨m, hlt, hzm.1⟩)
    · exact hzm.2 (mem_iUnion₂.2 ⟨n, hgt, hzn.1⟩)
  have hLcov : (⋃ n, L n) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (htcov (mem_univ z))
    let k : Fin t.card := eqv.symm ⟨x, hxt⟩
    have hzD : z ∈ ⋃ n, D n := by
      refine mem_iUnion.2 ⟨k.val, ?_⟩
      simp only [D, k.isLt, dite_true, Fin.eta, Equiv.apply_symm_apply, k]
      exact hzx
    rw [← iUnion_sdiff_lt_eq D] at hzD
    obtain ⟨n, hzn⟩ := mem_iUnion.1 hzD
    exact mem_iUnion.2 ⟨ULift.up n, hzn⟩
  have hLeb : ∀ n, EberleinCompactSpace (L n) := fun n ↦ by
    have : CompactSpace (L n) := isCompact_iff_compactSpace.1 (hLclopen n).isClosed.isCompact
    have : EberleinCompactSpace (D n.down) := hDeb n.down
    exact eberleinCompactSpace_of_isEmbedding (f := Set.inclusion sdiff_subset)
      ((continuous_inclusion sdiff_subset).isClosedEmbedding
        (Set.inclusion_injective sdiff_subset)).isEmbedding
  exact eberleinCompact_of_clopen_partition_subsingleton_compl hLclopen hLdisj
    (by rw [hLcov, compl_univ]; exact subsingleton_empty) hLeb

/-! ### Theorem 3: Compact Hausdorff completely normal sequential spaces are Fréchet–Urysohn -/

/-- For a sequence `f : ℕ → X` converging to `l` in a Hausdorff space, `insert l (f '' S)` is
closed for every `S : Set ℕ`. -/
private theorem isClosed_insert_image_of_tendsto {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : ℕ → X} {l : X} (hf : Tendsto f atTop (𝓝 l)) (S : Set ℕ) :
    IsClosed (insert l (f '' S)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  have hzl : z ≠ l := fun h ↦ hz (Or.inl h)
  obtain ⟨Oz, Ol, hOzo, hOlo, hzOz, hlOl, hdisj⟩ := t2_separation hzl
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hf.eventually (hOlo.mem_nhds hlOl))
  let F : Set X := f '' (S ∩ {n : ℕ | n < M})
  have hFc : IsClosed F := ((finite_lt_nat M).subset inter_subset_right).image f |>.isClosed
  have hzF : z ∉ F := fun ⟨n, ⟨hnS, _⟩, hfn⟩ ↦ hz (Or.inr ⟨n, hnS, hfn⟩)
  refine Filter.mem_of_superset ((hOzo.sdiff hFc).mem_nhds ⟨hzOz, hzF⟩) ?_
  rintro w ⟨hwOz, hwF⟩ (rfl | ⟨n, hnS, rfl⟩)
  · exact disjoint_left.1 hdisj hwOz hlOl
  · by_cases hnM : n < M
    · exact hwF ⟨n, ⟨hnS, hnM⟩, rfl⟩
    · exact disjoint_left.1 hdisj hwOz (hM n (le_of_not_gt hnM))

/-- Every compact Hausdorff completely normal sequential space is Fréchet–Urysohn
(Engelking 3.10.G). -/
theorem compact_t2_completelyNormal_sequential_frechetUrysohn
    {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [CompletelyNormalSpace X] [SequentialSpace X] : FrechetUrysohnSpace X := by
  classical
  refine ⟨fun A x hx ↦ ?_⟩
  by_contra hxA₁
  let A₁ : Set X := seqClosure A
  have hA₁_not_closed : ¬IsClosed A₁ := fun hcl ↦
    hxA₁ (closure_minimal subset_seqClosure hcl hx)
  have hA₁_not_seq : ¬IsSeqClosed A₁ := fun hseq ↦ hA₁_not_closed hseq.isClosed
  simp only [IsSeqClosed, not_forall] at hA₁_not_seq
  obtain ⟨y₀, y, hy₀A₁, hy₀tend, hyA₁⟩ := hA₁_not_seq
  have hev_notA : ∀ᶠ n in atTop, y₀ n ∉ A := by
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq : ∃ᶠ n in atTop, y₀ n ∈ A := hnot.mono fun _ h ↦ not_not.1 h
    obtain ⟨φ, hφ, hφA⟩ := extraction_of_frequently_atTop hfreq
    exact hyA₁ ⟨y₀ ∘ φ, hφA, hy₀tend.comp hφ.tendsto_atTop⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_notA
  let g : ℕ → X := fun n ↦ y₀ (n + N₀)
  have hgA₁ : ∀ n, g n ∈ A₁ := fun n ↦ hy₀A₁ (n + N₀)
  have hg_ne : ∀ n, g n ≠ y := fun n heq ↦ hyA₁ (heq ▸ hgA₁ n)
  have hgtend : Tendsto g atTop (𝓝 y) := hy₀tend.comp (tendsto_add_atTop_nat N₀)
  have hstep : ∀ N : ℕ, ∃ m > N, ∀ k ≤ N, g m ≠ g k := fun N ↦ by
    let F : Finset X := (Finset.range (N + 1)).image g
    have hyF : y ∉ (F : Set X) := by
      simp only [F, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      rintro ⟨k, _, hgk⟩
      exact hg_ne k hgk
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (hgtend.eventually (F.finite_toSet.isClosed.isOpen_compl.mem_nhds hyF))
    refine ⟨max (N + 1) M, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),
      fun k hk heq ↦ hM (max (N + 1) M) (le_max_right (N + 1) M) ?_⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), heq.symm⟩)
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev)
  have hφ_gt : ∀ n, φ n < φ (n + 1) := fun n ↦ (Classical.choose_spec (hstep (φ n))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_gt
  have hφ_ne : ∀ n k, k ≤ φ n → g (φ (n + 1)) ≠ g k := fun n ↦
    (Classical.choose_spec (hstep (φ n))).2
  let ys : ℕ → X := g ∘ φ
  have hysA₁ : ∀ n, ys n ∈ A₁ := fun n ↦ hgA₁ (φ n)
  have hys_ne : ∀ n, ys n ≠ y := fun n ↦ hg_ne (φ n)
  have hys_tend : Tendsto ys atTop (𝓝 y) := hgtend.comp hφ_mono.tendsto_atTop
  have hys_inj : Injective ys := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      exact hφ_ne m (φ a) (hφ_mono.monotone (by omega)) hab.symm
    · rfl
    · exfalso
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      exact hφ_ne m (φ b) (hφ_mono.monotone (by omega)) hab
  have hVex : ∀ n : ℕ, ∃ V : Set X, IsOpen V ∧ ys n ∈ V ∧
      y ∉ closure V ∧ ∀ m, m ≠ n → ys m ∉ closure V := fun n ↦ by
    let C : Set X := insert y (ys '' {m : ℕ | m ≠ n})
    have hCc : IsClosed C := isClosed_insert_image_of_tendsto hys_tend {m : ℕ | m ≠ n}
    have hynC : ys n ∉ C := by
      rintro (heq | ⟨m, hmn, heq⟩)
      · exact hys_ne n heq
      · exact hmn (hys_inj heq)
    obtain ⟨K, hKnhd, hKc, hKC⟩ := exists_mem_nhds_isClosed_subset (hCc.isOpen_compl.mem_nhds hynC)
    obtain ⟨V, hVK, hVo, hynV⟩ := mem_nhds_iff.1 hKnhd
    have hclC : closure V ⊆ Cᶜ := (closure_minimal hVK hKc).trans hKC
    exact ⟨V, hVo, hynV, fun hyV ↦ hclC hyV (Or.inl rfl),
      fun m hmn hmV ↦ hclC hmV (Or.inr ⟨m, hmn, rfl⟩)⟩
  choose V hVo hysV _ hys_not_clV using hVex
  let U : ℕ → Set X := fun n ↦ V n \ ⋃ m < n, closure (V m)
  have hUo : ∀ n, IsOpen (U n) := fun n ↦
    (hVo n).sdiff ((finite_lt_nat n).isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have hysU : ∀ n, ys n ∈ U n := fun n ↦ by
    refine ⟨hysV n, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro m hmn hmem
    exact hys_not_clV m n (Ne.symm (ne_of_lt hmn)) hmem
  have hUdisj : Pairwise fun m n ↦ Disjoint (U m) (U n) := by
    intro m n hmn
    rw [disjoint_left]
    intro z hzm hzn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hzn.2 (mem_iUnion₂.2 ⟨m, hlt, subset_closure hzm.1⟩)
    · exact hzm.2 (mem_iUnion₂.2 ⟨n, hgt, subset_closure hzn.1⟩)
  have haex : ∀ n : ℕ, ∃ a : ℕ → X, (∀ k, a k ∈ A) ∧ (∀ k, a k ∈ U n) ∧
      Tendsto a atTop (𝓝 (ys n)) := fun n ↦ by
    obtain ⟨u, huA, hutend⟩ := hysA₁ n
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hutend.eventually ((hUo n).mem_nhds (hysU n)))
    exact ⟨fun k ↦ u (k + K), fun k ↦ huA (k + K), fun k ↦ hK (k + K) (Nat.le_add_left K k),
      hutend.comp (tendsto_add_atTop_nat K)⟩
  choose a haA haU ha_tend using haex
  let P : Set X := range ys
  let B : Set X := {z : X | ∃ n k, a n k = z}
  let F : Set X := closure B \ (B ∪ P ∪ {y})
  have hPF : Disjoint (closure P) F := by
    have hclP : closure P ⊆ insert y P := by
      have hEq : insert y (ys '' univ) = insert y P := by rw [image_univ]
      exact closure_minimal (subset_insert y P)
        (hEq ▸ isClosed_insert_image_of_tendsto hys_tend univ)
    rw [disjoint_left]
    intro z hzP hzF
    rcases hclP hzP with rfl | hz
    · exact hzF.2 (Or.inr rfl)
    · exact hzF.2 (Or.inl (Or.inr hz))
  have hFP : Disjoint P (closure F) := by
    rw [disjoint_left]
    rintro _ ⟨n, rfl⟩ hclF
    obtain ⟨w, hwU, hwF⟩ := mem_closure_iff.1 hclF (U n) (hUo n) (hysU n)
    have hwcl : w ∈ closure (U n ∩ B) := by
      rw [mem_closure_iff]
      intro O hOo hwO
      obtain ⟨t, htOU, htB⟩ := mem_closure_iff.1 hwF.1 (O ∩ U n) (hOo.inter (hUo n)) ⟨hwO, hwU⟩
      exact ⟨t, htOU.1, htOU.2, htB⟩
    have hUnB : U n ∩ B ⊆ range (a n) := by
      rintro t ⟨htU, m, k, rfl⟩
      have hmn : m = n := by
        by_contra hne
        exact disjoint_left.1 (hUdisj hne) (haU m k) htU
      exact ⟨k, hmn ▸ rfl⟩
    have hcl_an : closure (range (a n)) ⊆ insert (ys n) (range (a n)) := by
      have hEq : insert (ys n) (a n '' univ) = insert (ys n) (range (a n)) := by rw [image_univ]
      exact closure_minimal (subset_insert _ _)
        (hEq ▸ isClosed_insert_image_of_tendsto (ha_tend n) univ)
    rcases hcl_an (closure_mono hUnB hwcl) with rfl | ⟨k, rfl⟩
    · exact hwF.2 (Or.inl (Or.inr ⟨n, rfl⟩))
    · exact hwF.2 (Or.inl (Or.inl ⟨n, k, rfl⟩))
  have hsep : Disjoint (𝓝ˢ P) (𝓝ˢ F) := CompletelyNormalSpace.completely_normal hPF hFP
  obtain ⟨G₀, hG₀, H₀, hH₀, hGH₀⟩ := Filter.disjoint_iff.1 hsep
  let G : Set X := interior G₀
  let H : Set X := interior H₀
  have hPG : P ⊆ G := fun z hz ↦
    mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hG₀ z hz)
  have hFH : F ⊆ H := fun z hz ↦
    mem_interior_iff_mem_nhds.2 (mem_nhdsSet_iff_forall.1 hH₀ z hz)
  have hclG_H : Disjoint (closure G) H :=
    (hGH₀.mono interior_subset interior_subset).closure_left isOpen_interior
  have hfex : ∀ n : ℕ, ∃ k : ℕ, a n k ∈ G := fun n ↦
    ((ha_tend n).eventually (isOpen_interior.mem_nhds (hPG ⟨n, rfl⟩))).exists
  choose f hfG using hfex
  let d : ℕ → X := fun n ↦ a n (f n)
  have hdtend_not : ¬Tendsto d atTop (𝓝 y) := fun htend ↦
    hyA₁ ⟨d, fun n ↦ haA n (f n), htend⟩
  rw [tendsto_nhds] at hdtend_not
  push Not at hdtend_not
  obtain ⟨W, hWo, hyW, hWnot⟩ := hdtend_not
  have hWfreq : ∃ᶠ n in atTop, d n ∉ W := Filter.not_eventually.1 hWnot
  obtain ⟨ψ, hψ_mono, hψW⟩ := extraction_of_frequently_atTop hWfreq
  let d' : ℕ → X := d ∘ ψ
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_clusterPt (f := Filter.map d' atTop)
    (le_principal_iff.2 univ_mem)
  have hz_clB : z ∈ closure B := by
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 hz O hO).exists
    exact ⟨d' k, hk, ψ k, f (ψ k), rfl⟩
  have hz_clG : z ∈ closure G := by
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 hz O hO).exists
    exact ⟨d' k, hk, hfG (ψ k)⟩
  have hzy : z ≠ y := by
    rintro rfl
    obtain ⟨k, hk⟩ := (mapClusterPt_iff_frequently.1 hz W (hWo.mem_nhds hyW)).exists
    exact hψW k hk
  have hz_notU : ∀ m : ℕ, z ∉ U m := fun m hzm ↦ by
    have hfreq : ∃ᶠ k in atTop, d' k ∈ U m :=
      mapClusterPt_iff_frequently.1 hz (U m) ((hUo m).mem_nhds hzm)
    obtain ⟨k₁, _, hk₁⟩ := Filter.frequently_atTop.1 hfreq 0
    obtain ⟨k₂, hk₂gt, hk₂⟩ := Filter.frequently_atTop.1 hfreq (k₁ + 1)
    have h1 : ψ k₁ = m := by
      by_contra hne
      exact disjoint_left.1 (hUdisj hne) (haU (ψ k₁) (f (ψ k₁))) hk₁
    have h2 : ψ k₂ = m := by
      by_contra hne
      exact disjoint_left.1 (hUdisj hne) (haU (ψ k₂) (f (ψ k₂))) hk₂
    have heq : k₁ = k₂ := hψ_mono.injective (h1.trans h2.symm)
    omega
  have hzF : z ∈ F := by
    refine ⟨hz_clB, ?_⟩
    rintro ((⟨m, k, rfl⟩ | ⟨m, rfl⟩) | rfl)
    · exact hz_notU m (haU m k)
    · exact hz_notU m (hysU m)
    · exact hzy rfl
  exact disjoint_left.1 hclG_H hz_clG (hFH hzF)

end TopologyByExample.CompactHausdorff
