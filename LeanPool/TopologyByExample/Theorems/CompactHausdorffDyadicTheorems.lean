/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses

/-!
# Classical ZFC metrizability and structure theorems for dyadic compacta

This file establishes the Gerlits–Efimov embedding theorem for non-metrizable dyadic compacta and
derives four classical ZFC theorems as unified corollaries:

* `dyadic_not_metrizable_contains_cantorCube_omegaOne` (Gerlits 1976 / Efimov 1977): every
  non-metrizable dyadic compactum contains a topological copy of the Cantor cube `OmegaOne → Bool`.
* `dyadic_countableTightness_metrizable` (Arhangel'skii–Ponomarev 1968): every countably tight
  dyadic compactum is metrizable.
* `dyadic_completelyNormal_metrizable` (Efimov 1965): every completely normal dyadic compactum is
  metrizable.
* `dyadic_radial_metrizable` (Efimov / Gerlits): every radial dyadic compactum is metrizable.
* `dyadic_scattered_countable` (Efimov 1965): every scattered dyadic compactum is countable.

The main proof uses an elementary `ω₁` Δ-system lemma for finite sets: if a continuous surjection
`f : (ι → Bool) → X` onto a compact Hausdorff space fails to depend on any countable set of
coordinates, then transfinite recursion on `ω₁` produces pairs of disjoint cylinder images whose
supports form an uncountable Δ-system with common root values, yielding an embedding of
`OmegaOne → Bool` into `X`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u v w

/-! ### Δ-system lemma and uncountable subsets of `ω₁` -/

/-- The Δ-system lemma for finite sets indexed by an uncountable set: every uncountable family of
finite sets contains an uncountable subfamily whose pairwise intersections are all equal to a
single finite root `R`. -/
private theorem delta_system_uncountable {α : Type w} {ι : Type u} [DecidableEq ι]
    (S : Set α) (hS : ¬ S.Countable) (F : α → Finset ι) :
    ∃ (A : Set α) (R : Finset ι),
      A ⊆ S ∧ ¬ A.Countable ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → F a ∩ F b = R := by
  classical
  have hfixed : ∀ (k : ℕ) (T : Set α), ¬ T.Countable → (G : α → Finset ι) →
      (∀ a ∈ T, (G a).card = k) →
      ∃ (A : Set α) (R : Finset ι),
        A ⊆ T ∧ ¬ A.Countable ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G a ∩ G b = R := by
    intro k
    induction k with
    | zero =>
      intro T hT G hG
      refine ⟨T, ∅, Subset.rfl, hT, fun a ha b hb _ ↦ ?_⟩
      rw [Finset.card_eq_zero.1 (hG a ha), Finset.card_eq_zero.1 (hG b hb), Finset.empty_inter]
    | succ k ih =>
      intro T hT G hG
      by_cases hheavy : ∃ x : ι, ¬ {a ∈ T | x ∈ G a}.Countable
      · rcases hheavy with ⟨x, hx⟩
        let T' : Set α := {a ∈ T | x ∈ G a}
        let G' : α → Finset ι := fun a ↦ (G a).erase x
        have hG' : ∀ a ∈ T', (G' a).card = k := fun a ha ↦ by
          dsimp only [G']
          rw [Finset.card_erase_of_mem ha.2, hG a ha.1]
          rfl
        obtain ⟨A, R', hAT', hAnc, hAinter⟩ := ih T' hx G' hG'
        refine ⟨A, insert x R', hAT'.trans fun _ h ↦ h.1, hAnc, fun a ha b hb hab ↦ ?_⟩
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        by_cases hyx : y = x
        · subst hyx
          exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨(hAT' ha).2, (hAT' hb).2⟩⟩
        · have hmem : y ∈ G' a ∩ G' b ↔ y ∈ R' := by rw [hAinter a ha b hb hab]
          simp only [G', Finset.mem_inter, Finset.mem_erase, hyx, ne_eq, not_false_eq_true,
            true_and] at hmem
          exact ⟨fun h ↦ Or.inr (hmem.1 h), fun h ↦ hmem.2 (h.resolve_left hyx)⟩
      · push Not at hheavy
        let P : Set (Set α) :=
          {A : Set α | A ⊆ T ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (G a) (G b)}
        obtain ⟨A, ⟨hAT, hAdisj⟩, hAmax⟩ := zorn_subset P fun c hc hchain ↦ by
          refine ⟨⋃₀ c, ⟨sUnion_subset fun A hAc ↦ (hc hAc).1, fun a ha b hb hab ↦ ?_⟩,
            fun A hAc ↦ subset_sUnion_of_mem hAc⟩
          rcases mem_sUnion.1 ha with ⟨A₁, hA₁c, haA₁⟩
          rcases mem_sUnion.1 hb with ⟨A₂, hA₂c, hbA₂⟩
          rcases hchain.total hA₁c hA₂c with h12 | h21
          · exact (hc hA₂c).2 a (h12 haA₁) b hbA₂ hab
          · exact (hc hA₁c).2 a haA₁ b (h21 hbA₂) hab
        have hAnc : ¬ A.Countable := by
          intro hAc
          let U : Set ι := ⋃ a ∈ A, (G a : Set ι)
          have hUc : U.Countable := hAc.biUnion fun a _ ↦ (G a).countable_toSet
          let Bad : Set α := ⋃ x ∈ U, {b ∈ T | x ∈ G b}
          have hBadc : Bad.Countable := hUc.biUnion fun x _ ↦ hheavy x
          have hnotSub : ¬ T ⊆ Bad := fun hsub ↦ hT (hBadc.mono hsub)
          rw [not_subset] at hnotSub
          obtain ⟨b, hbT, hbNotBad⟩ := hnotSub
          have hdisj_b : ∀ a ∈ A, Disjoint (G b) (G a) := fun a haA ↦ by
            rw [Finset.disjoint_left]
            intro x hxb hxa
            exact hbNotBad (mem_iUnion₂.2 ⟨x, mem_iUnion₂.2 ⟨a, haA, hxa⟩, hbT, hxb⟩)
          have hA' : insert b A ∈ P := by
            refine ⟨insert_subset hbT hAT, fun a₁ ha₁ a₂ ha₂ hne ↦ ?_⟩
            rcases ha₁ with rfl | ha₁A
            · rcases ha₂ with rfl | ha₂A
              · exact False.elim (hne rfl)
              · exact hdisj_b a₂ ha₂A
            · rcases ha₂ with rfl | ha₂A
              · exact (hdisj_b a₁ ha₁A).symm
              · exact hAdisj a₁ ha₁A a₂ ha₂A hne
          have hbA : b ∈ A := (hAmax hA' (subset_insert b A)) (mem_insert b A)
          have hne_Gb : (G b).Nonempty := Finset.card_pos.1 (by rw [hG b hbT]; omega)
          rcases hne_Gb with ⟨x, hxb⟩
          exact hbNotBad (mem_iUnion₂.2 ⟨x, mem_iUnion₂.2 ⟨b, hbA, hxb⟩, hbT, hxb⟩)
        refine ⟨A, ∅, hAT, hAnc, fun a ha b hb hab ↦ ?_⟩
        exact Finset.disjoint_iff_inter_eq_empty.1 (hAdisj a ha b hb hab)
  have hdecom : S ⊆ ⋃ k : ℕ, {a ∈ S | (F a).card = k} :=
    fun a ha ↦ mem_iUnion.2 ⟨(F a).card, ha, rfl⟩
  have hex_k : ∃ k : ℕ, ¬ {a ∈ S | (F a).card = k}.Countable := by
    by_contra h
    push Not at h
    exact hS ((Set.countable_iUnion h).mono hdecom)
  rcases hex_k with ⟨k, hk⟩
  obtain ⟨A, R, hAS, hAnc, hAinter⟩ := hfixed k {a ∈ S | (F a).card = k} hk F (fun _ h ↦ h.2)
  exact ⟨A, R, hAS.trans fun _ h ↦ h.1, hAnc, hAinter⟩

/-- Every uncountable subset of `ω₁` receives a strictly increasing map from `ω₁`. -/
private theorem exists_strictMono_into_uncountable (B : Set OmegaOne) (hB : ¬ B.Countable) :
    ∃ β : OmegaOne → OmegaOne, StrictMono β ∧ ∀ γ, β γ ∈ B := by
  classical
  have hgt : ∀ m : OmegaOne, ∃ b ∈ B, m < b := by
    intro m
    by_contra h
    push Not at h
    exact hB ((OmegaOne.countable_Iic m).mono fun b hb ↦ h b hb)
  let β : OmegaOne → OmegaOne := wellFounded_lt.fix fun γ rec ↦
    let S : Set OmegaOne := range fun δ : Set.Iio γ ↦ rec δ.val δ.property
    have hSc : S.Countable := by
      have : Countable (Set.Iio γ) := (OmegaOne.countable_Iio γ).to_subtype
      exact countable_range _
    let m : OmegaOne := Classical.choose (OmegaOne.bddAbove_of_countable hSc)
    Classical.choose (hgt m)
  have hspec : ∀ γ : OmegaOne, β γ ∈ B ∧ ∀ δ < γ, β δ < β γ := by
    intro γ
    let S : Set OmegaOne := range fun δ : Set.Iio γ ↦ β δ.val
    have hSc : S.Countable := by
      have : Countable (Set.Iio γ) := (OmegaOne.countable_Iio γ).to_subtype
      exact countable_range _
    let m : OmegaOne := Classical.choose (OmegaOne.bddAbove_of_countable hSc)
    have hm : ∀ x ∈ S, x ≤ m := Classical.choose_spec (OmegaOne.bddAbove_of_countable hSc)
    have hβ_eq : β γ = Classical.choose (hgt m) := by
      dsimp only [β]
      rw [WellFounded.fix_eq]
    have hchoose := Classical.choose_spec (hgt m)
    rw [← hβ_eq] at hchoose
    refine ⟨hchoose.1, fun δ hδ ↦ ?_⟩
    exact lt_of_le_of_lt (hm (β δ) ⟨⟨δ, hδ⟩, rfl⟩) hchoose.2
  exact ⟨β, fun _ _ h ↦ (hspec _).2 _ h, fun γ ↦ (hspec γ).1⟩

/-! ### Continuous Hausdorff images of compact second-countable spaces -/

/-- A continuous Hausdorff image of a compact second-countable space is second countable. -/
private theorem secondCountable_of_continuous_surjective_compact_t2
    {Z : Type v} {Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]
    [CompactSpace Z] [SecondCountableTopology Z] [T2Space Y]
    {g : Z → Y} (hg : Continuous g) (hsurj : Surjective g) :
    SecondCountableTopology Y := by
  classical
  let B := countableBasis Z
  have hB : IsTopologicalBasis B := isBasis_countableBasis Z
  have hBc : B.Countable := countable_countableBasis Z
  have : Countable B := hBc.to_subtype
  let finU : Finset B → Set Z := fun s ↦ ⋃ U ∈ s, U.val
  let B' : Set (Set Z) := range finU
  have hB'c : B'.Countable := countable_range finU
  let φ : Set Z → Set Y := fun W ↦ (g '' Wᶜ)ᶜ
  have hbasis : IsTopologicalBasis (φ '' B') := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      have hWo : IsOpen (finU s) := isOpen_biUnion fun U _ ↦ hB.isOpen U.property
      exact (hWo.isClosed_compl.isCompact.image hg).isClosed.isOpen_compl
    · intro y O hyO hOo
      have hK : IsCompact (g ⁻¹' {y}) := (isClosed_singleton.preimage hg).isCompact
      have hU : ∀ z : ↥(g ⁻¹' {y}), ∃ U ∈ B, z.val ∈ U ∧ U ⊆ g ⁻¹' O := fun z ↦ by
        have hzO : z.val ∈ g ⁻¹' O := by
          have hgz : g z.val = y := z.property
          change g z.val ∈ O
          rw [hgz]
          exact hyO
        exact hB.exists_subset_of_mem_open hzO (hOo.preimage hg)
      choose U hUB hzU hUO using hU
      obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun z ↦ hB.isOpen (hUB z))
        (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩)
      let s : Finset B := t.image fun z ↦ ⟨U z, hUB z⟩
      have hKW : g ⁻¹' {y} ⊆ finU s := by
        intro z hz
        have hmem := ht hz
        simp only [mem_iUnion] at hmem
        rcases hmem with ⟨z₀, hz₀t, hzz₀⟩
        exact mem_iUnion₂.2 ⟨⟨U z₀, hUB z₀⟩, Finset.mem_image.2 ⟨z₀, hz₀t, rfl⟩, hzz₀⟩
      have hWO : finU s ⊆ g ⁻¹' O := by
        intro z hz
        rcases mem_iUnion₂.1 hz with ⟨V, hVs, hzV⟩
        rcases Finset.mem_image.1 hVs with ⟨z₀, _, hEq⟩
        have hVz₀ : V.val = U z₀ := congrArg Subtype.val hEq.symm
        rw [hVz₀] at hzV
        exact hUO z₀ hzV
      refine ⟨φ (finU s), ⟨finU s, ⟨s, rfl⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨z, hzW, hgz⟩
        exact hzW (hKW hgz)
      · intro y' hy'
        obtain ⟨z, rfl⟩ := hsurj y'
        have hzW : z ∈ finU s := by
          by_contra hznot
          exact hy' ⟨z, hznot, rfl⟩
        exact hWO hzW
  exact ⟨⟨φ '' B', hB'c.image φ, hbasis.eq_generateFrom⟩⟩

/-- If a continuous surjection from a Cantor cube onto a compact Hausdorff space depends on only
countably many coordinates, then the target space is metrizable. -/
private theorem metrizable_of_cantorCube_countable_depends {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {ι : Type u} {f : (ι → Bool) → X}
    (hf : Continuous f) (hsurj : Surjective f)
    {J : Set ι} (hJc : J.Countable)
    (hdep : ∀ a b : ι → Bool, (∀ i ∈ J, a i = b i) → f a = f b) :
    MetrizableSpace X := by
  classical
  let π : (ι → Bool) → (J → Bool) := fun a j ↦ a j.val
  have hπ_cont : Continuous π := continuous_pi fun j ↦ continuous_apply j.val
  have hπ_surj : Surjective π := fun b ↦
    ⟨fun i ↦ if hi : i ∈ J then b ⟨i, hi⟩ else false, funext fun j ↦ by
      dsimp only [π]
      rw [dite_eq_left_of_eq_true (eq_true j.property)]⟩
  have hfact : ∀ a b : ι → Bool, π a = π b → f a = f b := fun a b hab ↦
    hdep a b fun i hi ↦ congrFun hab ⟨i, hi⟩
  let g : (J → Bool) → X := fun y ↦ f (surjInv hπ_surj y)
  have hgf : ∀ a : ι → Bool, g (π a) = f a := fun a ↦
    hfact (surjInv hπ_surj (π a)) a (surjInv_eq hπ_surj (π a))
  have hg_cont : Continuous g := by
    have hq : IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
    rw [hq.continuous_iff]
    simpa only [Function.comp_def, hgf] using hf
  have hg_surj : Surjective g := fun x ↦ let ⟨a, ha⟩ := hsurj x; ⟨π a, (hgf a).trans ha⟩
  have : Countable J := hJc.to_subtype
  have : SecondCountableTopology (J → Bool) := inferInstance
  have : SecondCountableTopology X :=
    secondCountable_of_continuous_surjective_compact_t2 hg_cont hg_surj
  exact metrizableSpace_of_t3_secondCountable X

/-! ### The Gerlits–Efimov embedding theorem -/

/-- If a continuous surjection `f : (ι → Bool) → X` onto a non-metrizable compact Hausdorff space
never depends on countably many coordinates, transfinite recursion on `ω₁` produces a family of
finite supports `F α` and pairs `u α, v α` agreeing on all earlier supports whose `F α`-cylinders
have disjoint images under `f`. -/
private theorem exists_omegaOne_separated_cylinders {X : Type u} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (hnm : ¬ MetrizableSpace X)
    {ι : Type u} {f : (ι → Bool) → X} (hf : Continuous f) (hsurj : Surjective f) :
    ∃ (F : OmegaOne → Finset ι) (u v : OmegaOne → (ι → Bool)), ∀ α : OmegaOne,
      (∀ β < α, ∀ i ∈ F β, u α i = v α i) ∧
      Disjoint (f '' {z : ι → Bool | ∀ i ∈ F α, z i = u α i})
        (f '' {z : ι → Bool | ∀ i ∈ F α, z i = v α i}) := by
  classical
  have hstep : ∀ J : Set ι, J.Countable →
      ∃ (F : Finset ι) (u v : ι → Bool),
        (∀ i ∈ J, u i = v i) ∧
        Disjoint (f '' {z : ι → Bool | ∀ i ∈ F, z i = u i})
          (f '' {z : ι → Bool | ∀ i ∈ F, z i = v i}) := by
    intro J hJc
    have hne_dep : ∃ x y : ι → Bool, (∀ i ∈ J, x i = y i) ∧ f x ≠ f y := by
      by_contra h
      push Not at h
      exact hnm (metrizable_of_cantorCube_countable_depends hf hsurj hJc h)
    rcases hne_dep with ⟨x, y, hxyJ, hfxy⟩
    obtain ⟨U, V, hUo, hVo, hfxU, hfyV, hUV⟩ := t2_separation hfxy
    have hxnhd : f ⁻¹' U ∈ 𝓝 x := (hUo.preimage hf).mem_nhds hfxU
    have hynhd : f ⁻¹' V ∈ 𝓝 y := (hVo.preimage hf).mem_nhds hfyV
    rw [nhds_pi, Filter.mem_pi'] at hxnhd hynhd
    rcases hxnhd with ⟨F₁, t₁, ht₁, hF₁t⟩
    rcases hynhd with ⟨F₂, t₂, ht₂, hF₂t⟩
    refine ⟨F₁ ∪ F₂, x, y, hxyJ, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have hfzU : f z ∈ U := hF₁t fun i hi ↦ by
      rw [hz i (Finset.mem_union_left F₂ hi)]
      exact mem_of_mem_nhds (ht₁ i)
    have hfwV : f w ∈ V := hF₂t fun i hi ↦ by
      rw [hw i (Finset.mem_union_right F₁ hi)]
      exact mem_of_mem_nhds (ht₂ i)
    exact (disjoint_left.1 hUV) hfzU (hEq ▸ hfwV)
  let data : OmegaOne → Finset ι × (ι → Bool) × (ι → Bool) :=
    wellFounded_lt.fix fun α rec ↦
      let J : Set ι := ⋃ β : Set.Iio α, ((rec β.val β.property).1 : Set ι)
      have hJc : J.Countable := by
        have : Countable (Set.Iio α) := (OmegaOne.countable_Iio α).to_subtype
        exact Set.countable_iUnion fun β ↦ (rec β.val β.property).1.countable_toSet
      let h := hstep J hJc
      let F := Classical.choose h
      let u := Classical.choose (Classical.choose_spec h)
      let v := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      (F, u, v)
  refine ⟨fun α ↦ (data α).1, fun α ↦ (data α).2.1, fun α ↦ (data α).2.2, fun α ↦ ?_⟩
  let J : Set ι := ⋃ β : Set.Iio α, ((data β.val).1 : Set ι)
  have hJc : J.Countable := by
    have : Countable (Set.Iio α) := (OmegaOne.countable_Iio α).to_subtype
    exact Set.countable_iUnion fun β ↦ (data β.val).1.countable_toSet
  have hdata_eq : data α =
      (Classical.choose (hstep J hJc),
        Classical.choose (Classical.choose_spec (hstep J hJc)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep J hJc)))) := by
    dsimp only [data]
    rw [WellFounded.fix_eq]
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hstep J hJc)))
  have hFeq : (data α).1 = Classical.choose (hstep J hJc) := congrArg Prod.fst hdata_eq
  have hueq : (data α).2.1 = Classical.choose (Classical.choose_spec (hstep J hJc)) :=
    congrArg (fun p ↦ p.2.1) hdata_eq
  have hveq : (data α).2.2 =
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hstep J hJc))) :=
    congrArg (fun p ↦ p.2.2) hdata_eq
  dsimp only
  rw [hFeq, hueq, hveq]
  exact ⟨fun β hβ i hi ↦ hspec.1 i (mem_iUnion.2 ⟨⟨β, hβ⟩, hi⟩), hspec.2⟩

/-- **Gerlits–Efimov theorem**: every non-metrizable dyadic compactum contains a topological copy
of the Cantor cube `OmegaOne → Bool`. -/
theorem dyadic_not_metrizable_contains_cantorCube_omegaOne {X : Type u} [TopologicalSpace X]
    [hD : DyadicSpace X] (hnm : ¬ MetrizableSpace X) :
    ∃ e : (OmegaOne → Bool) → X, IsEmbedding e := by
  classical
  rcases hD.out with ⟨hK, hT2, hEmpty | ⟨ι, f, hf, hsurj⟩⟩
  · exfalso
    have : Finite X := inferInstance
    have : DiscreteTopology X := inferInstance
    have : SecondCountableTopology X := inferInstance
    exact hnm (metrizableSpace_of_t3_secondCountable X)
  · obtain ⟨F, u, v, hdata⟩ := exists_omegaOne_separated_cylinders hnm hf hsurj
    have huniv_nc : ¬ (Set.univ : Set OmegaOne).Countable := by
      intro hc
      exact not_countable_univ hc
    obtain ⟨A, R, -, hAnc, hAinter⟩ := delta_system_uncountable Set.univ huniv_nc F
    have hAne : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.1 h] at hAnc
      exact hAnc countable_empty
    let α₀ : OmegaOne := wellFounded_lt.min A hAne
    have hα₀A : α₀ ∈ A := wellFounded_lt.min_mem A hAne
    let A' : Set OmegaOne := A \ {α₀}
    have hA'nc : ¬ A'.Countable := fun hc ↦
      hAnc ((hc.insert α₀).mono fun α hα ↦ by
        by_cases h : α = α₀
        · exact Or.inl h
        · exact Or.inr ⟨hα, h⟩)
    have hA'uv : ∀ α ∈ A', ∀ i ∈ R, u α i = v α i := by
      intro α ⟨hαA, hαne⟩ i hiR
      have hα₀lt : α₀ < α := lt_of_le_of_ne
        (le_of_not_gt fun h ↦ wellFounded_lt.not_lt_min A hαA h) (Ne.symm hαne)
      have hiF₀ : i ∈ F α₀ := by
        have hEq : F α ∩ F α₀ = R := hAinter α hαA α₀ hα₀A hαne
        rw [← hEq] at hiR
        exact (Finset.mem_inter.1 hiR).2
      exact (hdata α).1 α₀ hα₀lt i hiF₀
    let res : OmegaOne → (R → Bool) := fun α i ↦ u α i.val
    have hex_r : ∃ r : R → Bool, ¬ {α ∈ A' | res α = r}.Countable := by
      by_contra h
      push Not at h
      have hcov : A' ⊆ ⋃ r : R → Bool, {α ∈ A' | res α = r} := fun α hα ↦
        mem_iUnion.2 ⟨res α, hα, rfl⟩
      exact hA'nc ((Set.countable_iUnion h).mono hcov)
    rcases hex_r with ⟨r, hr⟩
    let B : Set OmegaOne := {α ∈ A' | res α = r}
    obtain ⟨β, hβ_mono, hβB⟩ := exists_strictMono_into_uncountable B hr
    have hβ_disj : ∀ γ₁ γ₂ : OmegaOne, γ₁ ≠ γ₂ → Disjoint (F (β γ₁) \ R) (F (β γ₂) \ R) := by
      intro γ₁ γ₂ hne
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_sdiff.1 hi₁ with ⟨hiF₁, hiR⟩
      rcases Finset.mem_sdiff.1 hi₂ with ⟨hiF₂, _⟩
      have hEq : F (β γ₁) ∩ F (β γ₂) = R :=
        hAinter (β γ₁) (hβB γ₁).1.1 (β γ₂) (hβB γ₂).1.1 fun h ↦ hne (hβ_mono.injective h)
      exact hiR (hEq ▸ Finset.mem_inter.2 ⟨hiF₁, hiF₂⟩)
    let φ : (OmegaOne → Bool) → (ι → Bool) := fun t i ↦
      if hiR : i ∈ R then r ⟨i, hiR⟩
      else if hP : ∃ γ : OmegaOne, i ∈ F (β γ) then
        let γ := Classical.choose hP
        if t γ then u (β γ) i else v (β γ) i
      else false
    have hφ_cont : Continuous φ := by
      refine continuous_pi fun i ↦ ?_
      dsimp only [φ]
      by_cases hiR : i ∈ R
      · simp only [dite_eq_left_of_eq_true (eq_true hiR)]
        exact continuous_const
      · simp only [dite_eq_right_of_eq_false (eq_false hiR)]
        by_cases hP : ∃ γ : OmegaOne, i ∈ F (β γ)
        · simp only [dite_eq_left_of_eq_true (eq_true hP)]
          let γ := Classical.choose hP
          exact (continuous_of_discreteTopology
            (f := fun b : Bool ↦ if b then u (β γ) i else v (β γ) i)).comp (continuous_apply γ)
        · simp only [dite_eq_right_of_eq_false (eq_false hP)]
          exact continuous_const
    have hφ_agree : ∀ (t : OmegaOne → Bool) (γ : OmegaOne) (i : ι), i ∈ F (β γ) →
        φ t i = if t γ then u (β γ) i else v (β γ) i := by
      intro t γ i hiF
      dsimp only [φ]
      by_cases hiR : i ∈ R
      · rw [dite_eq_left_of_eq_true (eq_true hiR)]
        have hu : u (β γ) i = r ⟨i, hiR⟩ := congrFun (hβB γ).2 ⟨i, hiR⟩
        have hv : v (β γ) i = r ⟨i, hiR⟩ := (hA'uv (β γ) (hβB γ).1 i hiR).symm.trans hu
        cases t γ <;> simp [hu, hv]
      · have hP : ∃ γ' : OmegaOne, i ∈ F (β γ') := ⟨γ, hiF⟩
        rw [dite_eq_right_of_eq_false (eq_false hiR), dite_eq_left_of_eq_true (eq_true hP)]
        have hγ_eq : Classical.choose hP = γ := by
          by_contra hne
          exact (Finset.disjoint_left.1 (hβ_disj _ _ hne))
            (Finset.mem_sdiff.2 ⟨Classical.choose_spec hP, hiR⟩)
            (Finset.mem_sdiff.2 ⟨hiF, hiR⟩)
        rw [hγ_eq]
    have hinj : Injective (f ∘ φ) := by
      intro t₁ t₂ hEq
      change f (φ t₁) = f (φ t₂) at hEq
      funext γ
      by_contra hne
      have hdisj := (hdata (β γ)).2
      rcases Bool.eq_false_or_eq_true (t₁ γ) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (t₂ γ) with h2 | h2
      · exact hne (h1.trans h2.symm)
      · have hm₁ : f (φ t₁) ∈ f '' {z | ∀ i ∈ F (β γ), z i = u (β γ) i} :=
          ⟨φ t₁, fun i hi ↦ by simpa [h1] using hφ_agree t₁ γ i hi, rfl⟩
        have hm₂ : f (φ t₂) ∈ f '' {z | ∀ i ∈ F (β γ), z i = v (β γ) i} :=
          ⟨φ t₂, fun i hi ↦ by simpa [h2] using hφ_agree t₂ γ i hi, rfl⟩
        rw [hEq] at hm₁
        exact (disjoint_left.1 hdisj) hm₁ hm₂
      · have hm₁ : f (φ t₁) ∈ f '' {z | ∀ i ∈ F (β γ), z i = v (β γ) i} :=
          ⟨φ t₁, fun i hi ↦ by simpa [h1] using hφ_agree t₁ γ i hi, rfl⟩
        have hm₂ : f (φ t₂) ∈ f '' {z | ∀ i ∈ F (β γ), z i = u (β γ) i} :=
          ⟨φ t₂, fun i hi ↦ by simpa [h2] using hφ_agree t₂ γ i hi, rfl⟩
        rw [hEq] at hm₁
        exact (disjoint_left.1 hdisj) hm₂ hm₁
      · exact hne (h1.trans h2.symm)
    exact ⟨f ∘ φ, ((hf.comp hφ_cont).isClosedEmbedding hinj).isEmbedding⟩

/-! ### Obstructions on `OmegaOne → Bool` and hereditary pullbacks -/

/-- A single-coordinate subbasic set `{y | y α = true}` is open in `OmegaOne → Bool`. -/
private theorem isOpen_coord_eq_true (α : OmegaOne) :
    IsOpen {y : OmegaOne → Bool | y α = true} :=
  (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (A := fun _ : OmegaOne ↦ Bool) α)

/-- The constant-true point lies in the closure of the finitely supported functions in
`OmegaOne → Bool`. -/
private theorem const_true_mem_closure_finite_support :
    (fun _ : OmegaOne ↦ true) ∈
      closure {x : OmegaOne → Bool | {α : OmegaOne | x α = true}.Finite} := by
  classical
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  rcases hU with ⟨F, t, ht, hFt⟩
  let x : OmegaOne → Bool := fun α ↦ decide (α ∈ F)
  refine ⟨x, hFt fun α hαF ↦ ?_, ?_⟩
  · have hx : x α = true := by simp [x, Finset.mem_coe.1 hαF]
    rw [hx]
    exact mem_of_mem_nhds (ht α)
  · change {α : OmegaOne | x α = true}.Finite
    have hEq : {α : OmegaOne | x α = true} = (F : Set OmegaOne) := by
      ext α; simp [x]
    rw [hEq]
    exact F.finite_toSet

/-- The Cantor cube `OmegaOne → Bool` does not have countable tightness. -/
theorem not_countablyTight_cantorCube_omegaOne : ¬ CountablyTightSpace (OmegaOne → Bool) := by
  intro hct
  let A : Set (OmegaOne → Bool) := {x | {α : OmegaOne | x α = true}.Finite}
  let p : OmegaOne → Bool := fun _ ↦ true
  obtain ⟨C, hCA, hCc, hpC⟩ := hct.out A p const_true_mem_closure_finite_support
  let S : Set OmegaOne := ⋃ x ∈ C, {α : OmegaOne | x α = true}
  have hSc : S.Countable := hCc.biUnion fun x hxC ↦ (hCA hxC).countable
  have hnot_univ : ∃ α₀ : OmegaOne, α₀ ∉ S := by
    by_contra h
    push Not at h
    exact not_countable_univ (hSc.mono fun α _ ↦ h α)
  rcases hnot_univ with ⟨α₀, hα₀⟩
  let V : Set (OmegaOne → Bool) := {y | y α₀ = true}
  have hVo : IsOpen V := isOpen_coord_eq_true α₀
  obtain ⟨y, hyV, hyC⟩ := mem_closure_iff.1 hpC V hVo rfl
  exact hα₀ (mem_iUnion₂.2 ⟨y, hyC, hyV⟩)

/-- The Cantor cube `OmegaOne → Bool` is not completely normal. -/
theorem not_completelyNormal_cantorCube_omegaOne : ¬ CompletelyNormalSpace (OmegaOne → Bool) := by
  classical
  intro hcn
  let c : ℕ ↪ OmegaOne := Infinite.natEmbedding OmegaOne
  let U₀ : Set OmegaOne := (range c)ᶜ
  let a : ℕ → (OmegaOne → Bool) := fun n α ↦ decide (α = c n)
  let b : OmegaOne → (OmegaOne → Bool) := fun β α ↦ decide (α = β)
  let s : Set (OmegaOne → Bool) := range a
  let t : Set (OmegaOne → Bool) := b '' U₀
  have hst : Disjoint (closure s) t := by
    rw [disjoint_left]
    rintro _ hx ⟨β, hβU₀, rfl⟩
    let W : Set (OmegaOne → Bool) := {y | y β = true}
    have hWo : IsOpen W := isOpen_coord_eq_true β
    have hbW : b β ∈ W := by simp [W, b]
    obtain ⟨_, hyW, ⟨n, rfl⟩⟩ := mem_closure_iff.1 hx W hWo hbW
    have hEq : β = c n := of_decide_eq_true hyW
    exact hβU₀ ⟨n, hEq.symm⟩
  have hts : Disjoint s (closure t) := by
    rw [disjoint_left]
    rintro _ ⟨n, rfl⟩ hx
    let W : Set (OmegaOne → Bool) := {y | y (c n) = true}
    have hWo : IsOpen W := isOpen_coord_eq_true (c n)
    have haW : a n ∈ W := by simp [W, a]
    obtain ⟨_, hyW, ⟨β, hβU₀, rfl⟩⟩ := mem_closure_iff.1 hx W hWo haW
    have hEq : c n = β := of_decide_eq_true hyW
    exact hβU₀ ⟨n, hEq⟩
  have hsep : Disjoint (𝓝ˢ s) (𝓝ˢ t) := hcn.completely_normal hst hts
  rcases Filter.disjoint_iff.1 hsep with ⟨O₁, hO₁, O₂, hO₂, hdisj⟩
  have hFn : ∀ n : ℕ, ∃ F : Finset OmegaOne, {z : OmegaOne → Bool | ∀ α ∈ F, z α = a n α} ⊆ O₁ := by
    intro n
    have hnhd : O₁ ∈ 𝓝 (a n) := mem_nhdsSet_iff_forall.1 hO₁ (a n) ⟨n, rfl⟩
    rw [nhds_pi, Filter.mem_pi'] at hnhd
    rcases hnhd with ⟨F, q, hq, hFq⟩
    refine ⟨F, fun z hz ↦ hFq fun α hα ↦ ?_⟩
    rw [hz α hα]
    exact mem_of_mem_nhds (hq α)
  choose F hF using hFn
  let S : Set OmegaOne := range c ∪ ⋃ n : ℕ, (F n : Set OmegaOne)
  have hSc : S.Countable :=
    (countable_range c).union (Set.countable_iUnion fun n ↦ (F n).countable_toSet)
  have hexβ : ∃ β : OmegaOne, β ∉ S := by
    by_contra h
    push Not at h
    exact not_countable_univ (hSc.mono fun β _ ↦ h β)
  rcases hexβ with ⟨β, hβS⟩
  have hβU₀ : β ∈ U₀ := fun h ↦ hβS (Or.inl h)
  have hβF : ∀ n : ℕ, β ∉ F n := fun n h ↦ hβS (Or.inr (mem_iUnion.2 ⟨n, h⟩))
  have hnhd₂ : O₂ ∈ 𝓝 (b β) := mem_nhdsSet_iff_forall.1 hO₂ (b β) ⟨β, hβU₀, rfl⟩
  rw [nhds_pi, Filter.mem_pi'] at hnhd₂
  rcases hnhd₂ with ⟨G, q, hq, hGq⟩
  have hGsub : {z : OmegaOne → Bool | ∀ α ∈ G, z α = b β α} ⊆ O₂ := fun z hz ↦
    hGq fun α hα ↦ by rw [hz α hα]; exact mem_of_mem_nhds (hq α)
  have hfin_pre : (c ⁻¹' (G : Set OmegaOne)).Finite := G.finite_toSet.preimage c.injective.injOn
  have hex_n : ∃ n : ℕ, c n ∉ G := by
    by_contra h
    push Not at h
    exact infinite_univ (hfin_pre.subset fun n _ ↦ h n)
  rcases hex_n with ⟨n, hnG⟩
  let z : OmegaOne → Bool := fun α ↦ decide (α = c n ∨ α = β)
  have hzO₁ : z ∈ O₁ := hF n fun α hα ↦ by
    have hne : α ≠ β := fun h ↦ hβF n (h ▸ hα)
    simp [z, a, hne]
  have hzO₂ : z ∈ O₂ := hGsub fun α hα ↦ by
    have hne : α ≠ c n := fun h ↦ hnG (h ▸ hα)
    simp [z, b, hne]
  exact (disjoint_left.1 hdisj) hzO₁ hzO₂

/-- The Cantor cube `OmegaOne → Bool` is not radial. -/
theorem not_radial_cantorCube_omegaOne : ¬ RadialSpace (OmegaOne → Bool) := by
  classical
  intro hr
  let A : Set (OmegaOne → Bool) := {x | {α : OmegaOne | x α = true}.Finite}
  let p : OmegaOne → Bool := fun _ ↦ true
  obtain ⟨S, _, hSlin, _, hSA, htend⟩ := hr.out A p const_true_mem_closure_finite_support
  let leS : S → S → Prop := hSlin.le
  have hpick : ∀ α : OmegaOne, ∃ s : S, ∀ t : S, leS s t → t.val α = true := by
    intro α
    have hmem := (tendsto_nhds.1 htend) {y : OmegaOne → Bool | y α = true}
      (isOpen_coord_eq_true α) rfl
    exact (@mem_atTop_sets S hSlin.toPreorder _ _).1 hmem
  choose s hs using hpick
  let c : ℕ ↪ OmegaOne := Infinite.natEmbedding OmegaOne
  by_cases hbd : ∃ t₀ : S, ∀ n : ℕ, leS (s (c n)) t₀
  · rcases hbd with ⟨t₀, ht₀⟩
    have hsub : range c ⊆ {α : OmegaOne | t₀.val α = true} := by
      rintro _ ⟨n, rfl⟩
      exact hs (c n) t₀ (ht₀ n)
    exact (infinite_range_of_injective c.injective) ((hSA t₀.property).subset hsub)
  · push Not at hbd
    let J : Set OmegaOne := ⋃ n : ℕ, {α : OmegaOne | (s (c n)).val α = true}
    have hJc : J.Countable :=
      Set.countable_iUnion fun n ↦ (hSA (s (c n)).property).countable
    have hexβ : ∃ β : OmegaOne, β ∉ J := by
      by_contra h
      push Not at h
      exact not_countable_univ (hJc.mono fun β _ ↦ h β)
    rcases hexβ with ⟨β, hβJ⟩
    obtain ⟨n, hn⟩ := hbd (s β)
    have hle : leS (s β) (s (c n)) := (hSlin.le_total (s β) (s (c n))).resolve_right hn
    have htrue : (s (c n)).val β = true := hs β (s (c n)) hle
    exact hβJ (mem_iUnion.2 ⟨n, htrue⟩)

/-- The Cantor cube `OmegaOne → Bool` is not scattered. -/
theorem not_scattered_cantorCube_omegaOne : ¬ ScatteredSpace (OmegaOne → Bool) := by
  classical
  intro hs
  obtain ⟨x, -, U, hU_nhds, hUsub⟩ :=
    (scatteredSpace_iff_exists_isolated.1 hs) Set.univ Set.univ_nonempty
  rw [nhds_pi, Filter.mem_pi'] at hU_nhds
  rcases hU_nhds with ⟨F, t, ht, hFt⟩
  obtain ⟨β, hβF⟩ := Infinite.exists_notMem_finset F
  let y : OmegaOne → Bool := Function.update x β (!x β)
  have hyU : y ∈ U := hFt fun α hαF ↦ by
    have hne : α ≠ β := fun h ↦ hβF (h ▸ hαF)
    rw [show y α = x α from Function.update_of_ne hne _ _]
    exact mem_of_mem_nhds (ht α)
  have hyx : y = x := mem_singleton_iff.1 (hUsub ⟨hyU, trivial⟩)
  have h := congrFun hyx β
  simp [y] at h

/-- Countable tightness pulls back along a topological embedding. -/
private theorem countablyTight_of_isEmbedding {Y : Type v} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace X] [hct : CountablyTightSpace X]
    {e : Y → X} (he : IsEmbedding e) : CountablyTightSpace Y := ⟨fun A y hy ↦ by
  have hy' : e y ∈ closure (e '' A) :=
    image_closure_subset_closure_image he.continuous (mem_image_of_mem e hy)
  obtain ⟨C, hCA, hCc, hmem⟩ := hct.out (e '' A) (e y) hy'
  refine ⟨e ⁻¹' C, ?_, hCc.preimage he.injective, ?_⟩
  · intro a ha
    rcases hCA ha with ⟨b, hbA, hba⟩
    exact (he.injective hba) ▸ hbA
  · rw [he.closure_eq_preimage_closure_image]
    have hEq : e '' (e ⁻¹' C) = C := by
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hzC
        rcases hCA hzC with ⟨a, _, rfl⟩
        exact ⟨a, hzC, rfl⟩
    rw [hEq]
    exact hmem⟩

/-- Complete normality pulls back along a topological embedding. -/
private theorem completelyNormal_of_isEmbedding {Y : Type v} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace X] [hcn : CompletelyNormalSpace X]
    {e : Y → X} (he : IsEmbedding e) : CompletelyNormalSpace Y := ⟨fun s t hst hts ↦ by
  have h1 : Disjoint (closure (e '' s)) (e '' t) := by
    rw [disjoint_left]
    rintro _ hx ⟨a, hat, rfl⟩
    have ha : a ∈ closure s := by
      rw [he.closure_eq_preimage_closure_image]
      exact hx
    exact (disjoint_left.1 hst) ha hat
  have h2 : Disjoint (e '' s) (closure (e '' t)) := by
    rw [disjoint_left]
    rintro _ ⟨a, has, rfl⟩ hx
    have ha : a ∈ closure t := by
      rw [he.closure_eq_preimage_closure_image]
      exact hx
    exact (disjoint_left.1 hts) has ha
  have hsep : Disjoint (𝓝ˢ (e '' s)) (𝓝ˢ (e '' t)) := hcn.completely_normal h1 h2
  rcases Filter.disjoint_iff.1 hsep with ⟨U, hU, V, hV, hUV⟩
  refine Filter.disjoint_iff.2 ⟨e ⁻¹' U, ?_, e ⁻¹' V, ?_, hUV.preimage e⟩
  · exact mem_nhdsSet_iff_forall.2 fun a ha ↦
      he.continuous.continuousAt (mem_nhdsSet_iff_forall.1 hU (e a) (mem_image_of_mem e ha))
  · exact mem_nhdsSet_iff_forall.2 fun a ha ↦
      he.continuous.continuousAt (mem_nhdsSet_iff_forall.1 hV (e a) (mem_image_of_mem e ha))⟩

/-- Radiality pulls back along a topological embedding. -/
private theorem radial_of_isEmbedding {Y : Type v} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace X] [hr : RadialSpace X]
    {e : Y → X} (he : IsEmbedding e) : RadialSpace Y :=
  RadialSpace.of_net.{v, u} fun A y hy ↦ by
    classical
    have hy' : e y ∈ closure (e '' A) :=
      image_closure_subset_closure_image he.continuous (mem_image_of_mem e hy)
    obtain ⟨S, hSne, hSlin, hSwf, hSA, htend⟩ := hr.out (e '' A) (e y) hy'
    let g : S → Y := fun s ↦ Classical.choose (hSA s.property)
    have hgA : ∀ s : S, g s ∈ A := fun s ↦ (Classical.choose_spec (hSA s.property)).1
    have hge : ∀ s : S, e (g s) = s.val := fun s ↦ (Classical.choose_spec (hSA s.property)).2
    have hgtend : Tendsto g atTop (𝓝 y) := by
      rw [he.tendsto_nhds_iff]
      simpa only [Function.comp_def, hge] using htend
    exact ⟨S, hSne, hSlin, hSwf, g, hgA, hgtend⟩

/-- Scatteredness pulls back along a topological embedding. -/
private theorem scattered_of_isEmbedding {Y : Type v} {X : Type u}
    [TopologicalSpace Y] [TopologicalSpace X] [hs : ScatteredSpace X]
    {e : Y → X} (he : IsEmbedding e) : ScatteredSpace Y :=
  scatteredSpace_iff_exists_isolated.2 fun A hAne ↦ by
    obtain ⟨z, ⟨y, hyA, rfl⟩, U, hU_nhds, hUsub⟩ :=
      (scatteredSpace_iff_exists_isolated.1 hs) (e '' A) (hAne.image e)
    refine ⟨y, hyA, e ⁻¹' U, he.continuous.continuousAt hU_nhds, fun y' ⟨hy'U, hy'A⟩ ↦ ?_⟩
    exact mem_singleton_iff.2 (he.injective (mem_singleton_iff.1
      (hUsub ⟨hy'U, mem_image_of_mem e hy'A⟩)))

/-! ### Main ZFC theorems on dyadic compacta -/

/-- **Arhangel'skii–Ponomarev (1968)**: every countably tight dyadic compactum is metrizable. -/
theorem dyadic_countableTightness_metrizable {X : Type u} [TopologicalSpace X]
    [DyadicSpace X] [CountablyTightSpace X] :
    MetrizableSpace X := by
  by_contra hnm
  obtain ⟨e, he⟩ := dyadic_not_metrizable_contains_cantorCube_omegaOne (X := X) hnm
  exact not_countablyTight_cantorCube_omegaOne (countablyTight_of_isEmbedding he)

/-- **Efimov (1965)**: every completely normal dyadic compactum is metrizable. -/
theorem dyadic_completelyNormal_metrizable {X : Type u} [TopologicalSpace X]
    [DyadicSpace X] [CompletelyNormalSpace X] :
    MetrizableSpace X := by
  by_contra hnm
  obtain ⟨e, he⟩ := dyadic_not_metrizable_contains_cantorCube_omegaOne (X := X) hnm
  exact not_completelyNormal_cantorCube_omegaOne (completelyNormal_of_isEmbedding he)

/-- **Efimov / Gerlits**: every radial dyadic compactum is metrizable. -/
theorem dyadic_radial_metrizable {X : Type u} [TopologicalSpace X]
    [DyadicSpace X] [RadialSpace X] :
    MetrizableSpace X := by
  by_contra hnm
  obtain ⟨e, he⟩ := dyadic_not_metrizable_contains_cantorCube_omegaOne (X := X) hnm
  exact not_radial_cantorCube_omegaOne (radial_of_isEmbedding he)

/-- **Efimov (1965)**: every scattered dyadic compactum is countable. -/
theorem dyadic_scattered_countable {X : Type u} [TopologicalSpace X]
    [DyadicSpace X] [ScatteredSpace X] :
    Countable X := by
  have : CompactSpace X := dyadic_compact
  have : T2Space X := dyadic_t2
  have : MetrizableSpace X := by
    by_contra hnm
    obtain ⟨e, he⟩ := dyadic_not_metrizable_contains_cantorCube_omegaOne (X := X) hnm
    exact not_scattered_cantorCube_omegaOne (scattered_of_isEmbedding he)
  exact compact_t2_scattered_firstCountable_countable

end TopologyByExample.CompactHausdorff
