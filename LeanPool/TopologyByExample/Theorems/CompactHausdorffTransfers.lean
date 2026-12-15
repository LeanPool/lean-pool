/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Order.Basic
public import LeanPool.TopologyByExample.Operators.Sum
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffClasses
public import LeanPool.TopologyByExample.Theorems.StoneCechClosedCopies

/-!
# General Compact Hausdorff theorems and operator transfers

This file proves four additional general ZFC implications for compact Hausdorff spaces:

* `finite_t1_linearlyOrderable`: every finite `T₁` space is linearly orderable.
* `linearlyOrderable_countablyTight_firstCountable`: every countably tight linearly orderable
  space is first countable.
* `dyadic_infinite_hasNontrivialConvergentSequence`: every infinite dyadic space contains a
  nontrivial convergent sequence.
* `dyadic_firstCountable_metrizable`: every first-countable dyadic space is metrizable
  (Arhangel'skii–Efimov).

It also establishes exact disjoint-sum (`X ⊕ Y`) transfer theorems for all twelve compact
Hausdorff study properties, together with high-leverage product (`X × Y`) transfers.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal TopologicalSpace Function

namespace TopologyByExample.CompactHausdorff

universe u v

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Helper embeddings -/

private theorem isEmbedding_prodMkLeft (y₀ : Y) :
    IsEmbedding (fun x : X ↦ (x, y₀)) :=
  { eq_induced := by
      have h : induced (fun x : X ↦ (x, y₀)) (inferInstance : TopologicalSpace (X × Y)) =
          induced (Prod.fst ∘ fun x : X ↦ (x, y₀)) ‹TopologicalSpace X› ⊓
          induced (Prod.snd ∘ fun x : X ↦ (x, y₀)) ‹TopologicalSpace Y› := by
        rw [instTopologicalSpaceProd, induced_inf, induced_compose, induced_compose]
      rw [h]
      have h1 : induced (Prod.fst ∘ fun x : X ↦ (x, y₀)) ‹TopologicalSpace X› =
          ‹TopologicalSpace X› := induced_id
      have h2 : induced (Prod.snd ∘ fun x : X ↦ (x, y₀)) ‹TopologicalSpace Y› = ⊤ :=
        induced_const
      rw [h1, h2, inf_top_eq]
    injective := fun _ _ h ↦ (Prod.mk.inj h).1 }

/-- Right slice embedding `y ↦ (x₀, y)` into `X × Y`. -/
theorem isEmbedding_prodMkRight (x₀ : X) :
    IsEmbedding (fun y : Y ↦ (x₀, y)) :=
  { eq_induced := by
      have h : induced (fun y : Y ↦ (x₀, y)) (inferInstance : TopologicalSpace (X × Y)) =
          induced (Prod.fst ∘ fun y : Y ↦ (x₀, y)) ‹TopologicalSpace X› ⊓
          induced (Prod.snd ∘ fun y : Y ↦ (x₀, y)) ‹TopologicalSpace Y› := by
        rw [instTopologicalSpaceProd, induced_inf, induced_compose, induced_compose]
      rw [h]
      have h1 : induced (Prod.fst ∘ fun y : Y ↦ (x₀, y)) ‹TopologicalSpace X› = ⊤ :=
        induced_const
      have h2 : induced (Prod.snd ∘ fun y : Y ↦ (x₀, y)) ‹TopologicalSpace Y› =
          ‹TopologicalSpace Y› := induced_id
      rw [h1, h2, top_inf_eq]
    injective := fun _ _ h ↦ (Prod.mk.inj h).2 }

private theorem isTopologicalBasis_preimage_inducing {A B : Type u}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf : IsInducing f)
    {C : Set (Set B)} (hC : IsTopologicalBasis C) :
    IsTopologicalBasis ((fun U ↦ f ⁻¹' U) '' C) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, hUC, rfl⟩
    exact (hC.isOpen hUC).preimage hf.continuous
  · intro a W haW hWo
    rw [hf.isOpen_iff] at hWo
    obtain ⟨V, hVo, rfl⟩ := hWo
    obtain ⟨U, hUC, haU, hUV⟩ := hC.isOpen_iff.1 hVo (f a) haW
    exact ⟨f ⁻¹' U, ⟨U, hUC, rfl⟩, haU, preimage_mono hUV⟩

/-! ### Four additional general ZFC theorems -/

/-- Every finite `T₁` space is discrete and therefore carries an order topology for any linear
order on its underlying set (pulled back along an equivalence with `Fin n`). -/
theorem finite_t1_linearlyOrderable [Finite X] [T1Space X] :
    ∃ o : LinearOrder X, letI := o; OrderTopology X := by
  have hdiscX : DiscreteTopology X := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let o : LinearOrder X := LinearOrder.lift' e e.injective
  refine ⟨o, ?_⟩
  let _ : LinearOrder X := o
  have hdisc_order : @DiscreteTopology X (Preorder.topology X) := by
    let _ : TopologicalSpace X := Preorder.topology X
    have : OrderTopology X := ⟨rfl⟩
    have : T1Space X := inferInstance
    infer_instance
  refine ⟨?_⟩
  have h1 : (‹TopologicalSpace X› : TopologicalSpace X) = ⊥ :=
    @DiscreteTopology.eq_bot X ‹TopologicalSpace X› hdiscX
  have h2 : Preorder.topology X = ⊥ :=
    @DiscreteTopology.eq_bot X (Preorder.topology X) hdisc_order
  exact h1.trans h2.symm

/-- Every countably tight linearly orderable space is first countable: for each point `x`, both the
left open rays `{y | y < x}` and the right open rays `{y | x < y}` yield countable one-sided
neighbourhood bases at `x`. -/
theorem linearlyOrderable_countablyTight_firstCountable
    (hLO : ∃ o : LinearOrder X, letI := o; OrderTopology X) [CountablyTightSpace X] :
    FirstCountableTopology X := by
  rcases hLO with ⟨o, hOrd⟩
  let _ : LinearOrder X := o
  have : OrderTopology X := hOrd
  refine ⟨fun x ↦ ?_⟩
  have hleft : ∃ L : Set (Set X), L.Countable ∧ (∀ U ∈ L, U ∈ 𝓝 x) ∧
      ∀ a < x, ∃ U ∈ L, U ⊆ Ioi a := by
    by_cases hx : x ∈ closure (Iio x)
    · obtain ⟨A, hAsub, hAc, hxA⟩ := CountablyTightSpace.out (Iio x) x hx
      refine ⟨(fun a ↦ Ioi a) '' A, hAc.image _, ?_, ?_⟩
      · rintro _ ⟨a, haA, rfl⟩
        exact isOpen_Ioi.mem_nhds (hAsub haA)
      · intro a ha
        obtain ⟨b, hba, hbA⟩ := mem_closure_iff.1 hxA (Ioi a) isOpen_Ioi ha
        exact ⟨Ioi b, ⟨b, hbA, rfl⟩, Ioi_subset_Ioi (le_of_lt hba)⟩
    · refine ⟨{Ici x}, countable_singleton _, ?_, ?_⟩
      · intro U hU
        rw [mem_singleton_iff.1 hU]
        have hopen : IsOpen (closure (Iio x))ᶜ := isClosed_closure.isOpen_compl
        refine Filter.mem_of_superset (hopen.mem_nhds hx) ?_
        intro y hy
        change x ≤ y
        by_contra hlt
        exact hy (subset_closure (lt_of_not_ge hlt))
      · intro a ha
        exact ⟨Ici x, rfl, fun y (hy : x ≤ y) ↦ lt_of_lt_of_le ha hy⟩
  have hright : ∃ R : Set (Set X), R.Countable ∧ (∀ V ∈ R, V ∈ 𝓝 x) ∧
      ∀ b, x < b → ∃ V ∈ R, V ⊆ Iio b := by
    by_cases hx : x ∈ closure (Ioi x)
    · obtain ⟨B, hBsub, hBc, hxB⟩ := CountablyTightSpace.out (Ioi x) x hx
      refine ⟨(fun b ↦ Iio b) '' B, hBc.image _, ?_, ?_⟩
      · rintro _ ⟨b, hbB, rfl⟩
        exact isOpen_Iio.mem_nhds (hBsub hbB)
      · intro b hb
        obtain ⟨c, hcb, hcB⟩ := mem_closure_iff.1 hxB (Iio b) isOpen_Iio hb
        exact ⟨Iio c, ⟨c, hcB, rfl⟩, Iio_subset_Iio (le_of_lt hcb)⟩
    · refine ⟨{Iic x}, countable_singleton _, ?_, ?_⟩
      · intro V hV
        rw [mem_singleton_iff.1 hV]
        have hopen : IsOpen (closure (Ioi x))ᶜ := isClosed_closure.isOpen_compl
        refine Filter.mem_of_superset (hopen.mem_nhds hx) ?_
        intro y hy
        change y ≤ x
        by_contra hgt
        exact hy (subset_closure (lt_of_not_ge hgt))
      · intro b hb
        exact ⟨Iic x, rfl, fun y (hy : y ≤ x) ↦ lt_of_le_of_lt hy hb⟩
  obtain ⟨L, hLc, hLn, hLcov⟩ := hleft
  obtain ⟨R, hRc, hRn, hRcov⟩ := hright
  let L' : Set (Set X) := insert Set.univ L
  let R' : Set (Set X) := insert Set.univ R
  have hL'c : L'.Countable := hLc.insert _
  have hR'c : R'.Countable := hRc.insert _
  let B : Set (Set X) := (fun p : Set X × Set X ↦ p.fst ∩ p.snd) '' (L' ×ˢ R')
  have hBc : B.Countable := (hL'c.prod hR'c).image _
  have hBn : ∀ W ∈ B, W ∈ 𝓝 x := by
    rintro _ ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
    have hUn : U ∈ 𝓝 x := by
      rcases mem_insert_iff.1 hU with rfl | hUL
      · exact Filter.univ_mem
      · exact hLn U hUL
    have hVn : V ∈ 𝓝 x := by
      rcases mem_insert_iff.1 hV with rfl | hVR
      · exact Filter.univ_mem
      · exact hRn V hVR
    exact Filter.inter_mem hUn hVn
  have hbasis : (𝓝 x).HasBasis (fun W ↦ W ∈ B) id := by
    refine ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨W, hWB, hWs⟩ ↦ Filter.mem_of_superset (hBn W hWB) hWs⟩⟩
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hs
    have htop : ‹TopologicalSpace X› =
        TopologicalSpace.generateFrom {t : Set X | ∃ a, t = Ioi a ∨ t = Iio a} :=
      OrderTopology.topology_eq_generate_intervals (α := X)
    have hbas := isTopologicalBasis_of_subbasis htop
    obtain ⟨t, ⟨S, ⟨hSf, hSr⟩, rfl⟩, hxt, htU⟩ := hbas.isOpen_iff.1 hUo x hxU
    have hSmem : ∀ r ∈ S, x ∈ r ∧ ∃ a : X, r = Ioi a ∨ r = Iio a :=
      fun r hr ↦ ⟨mem_sInter.1 hxt r hr, hSr hr⟩
    let A : Set X := {a | a < x ∧ Ioi a ∈ S}
    let C : Set X := {b | x < b ∧ Iio b ∈ S}
    have hAf : A.Finite := by
      refine (hSf.preimage ?_).subset (fun a ha ↦ ha.2)
      intro a₁ _ a₂ _ h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : a₂ ∈ Ioi a₁ := hlt
        rw [h] at this
        exact lt_irrefl a₂ this
      · have : a₁ ∈ Ioi a₂ := hgt
        rw [← h] at this
        exact lt_irrefl a₁ this
    have hCf : C.Finite := by
      refine (hSf.preimage ?_).subset (fun b hb ↦ hb.2)
      intro b₁ _ b₂ _ h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : b₁ ∈ Iio b₂ := hlt
        rw [← h] at this
        exact lt_irrefl b₁ this
      · have : b₂ ∈ Iio b₁ := hgt
        rw [h] at this
        exact lt_irrefl b₂ this
    have hUleft : ∃ U₀ ∈ L', ∀ a ∈ A, U₀ ⊆ Ioi a := by
      by_cases hAne : A.Nonempty
      · obtain ⟨a₀, ha₀A, ha₀max⟩ := hAf.exists_maximal hAne
        obtain ⟨U₀, hU₀L, hU₀sub⟩ := hLcov a₀ ha₀A.1
        refine ⟨U₀, mem_insert_of_mem _ hU₀L, fun a ha ↦ ?_⟩
        have hle : a ≤ a₀ := by
          by_contra hlt
          exact not_le.2 (lt_of_not_ge hlt) (ha₀max ha (le_of_lt (lt_of_not_ge hlt)))
        exact hU₀sub.trans (Ioi_subset_Ioi hle)
      · exact ⟨Set.univ, mem_insert _ _, fun a ha ↦ False.elim (hAne ⟨a, ha⟩)⟩
    have hVright : ∃ V₀ ∈ R', ∀ b ∈ C, V₀ ⊆ Iio b := by
      by_cases hCne : C.Nonempty
      · obtain ⟨b₀, hb₀C, hb₀min⟩ := hCf.exists_minimal hCne
        obtain ⟨V₀, hV₀R, hV₀sub⟩ := hRcov b₀ hb₀C.1
        refine ⟨V₀, mem_insert_of_mem _ hV₀R, fun b hb ↦ ?_⟩
        have hle : b₀ ≤ b := by
          by_contra hlt
          exact not_le.2 (lt_of_not_ge hlt) (hb₀min hb (le_of_lt (lt_of_not_ge hlt)))
        exact hV₀sub.trans (Iio_subset_Iio hle)
      · exact ⟨Set.univ, mem_insert _ _, fun b hb ↦ False.elim (hCne ⟨b, hb⟩)⟩
    obtain ⟨U₀, hU₀, hU₀A⟩ := hUleft
    obtain ⟨V₀, hV₀, hV₀C⟩ := hVright
    refine ⟨U₀ ∩ V₀, ⟨⟨U₀, V₀⟩, ⟨hU₀, hV₀⟩, rfl⟩, fun y hy ↦ hUs (htU ?_)⟩
    intro r hrS
    obtain ⟨hxr, a, rfl | rfl⟩ := hSmem r hrS
    · exact hU₀A a ⟨hxr, hrS⟩ hy.1
    · exact hV₀C a ⟨hxr, hrS⟩ hy.2
  have hcb : (𝓝 x).HasCountableBasis (fun W ↦ W ∈ B) id := ⟨hbasis, hBc⟩
  exact hcb.isCountablyGenerated

/-- Helper: the finite-support points in a Cantor cube `ι → Bool` are dense. -/
private theorem dense_finiteSupport_cantor (ι : Type u) :
    Dense {z : ι → Bool | {i : ι | z i = true}.Finite} := by
  classical
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hUo
  obtain ⟨S, u, hux, hSU⟩ := hUo x hxU
  let z : ι → Bool := fun i ↦ if i ∈ S then x i else false
  refine ⟨z, ?_, ?_⟩
  · refine hSU ?_
    intro i hiS
    have hzi : z i = x i := by simp only [z, Finset.mem_coe.1 hiS, ite_true]
    rw [hzi]
    exact (hux i hiS).2
  · refine S.finite_toSet.subset ?_
    intro i hi
    by_contra hiS
    have hiS' : i ∉ S := fun h ↦ hiS (Finset.mem_coe.2 h)
    have hzi : z i = false := by simp only [z, hiS', ite_false]
    change z i = true at hi
    rw [hzi] at hi
    exact Bool.false_ne_true hi

/-- Every infinite dyadic space contains a nontrivial convergent sequence. -/
theorem dyadic_infinite_hasNontrivialConvergentSequence [DyadicSpace X] (hinf : ¬Finite X) :
    HasNontrivialConvergentSequence X := by
  classical
  have : Infinite X := not_finite_iff_infinite.1 hinf
  obtain ⟨hComp, hT2, hdyad⟩ := DyadicSpace.out (X := X)
  rcases hdyad with hemp | ⟨ι, f, hf_cont, hf_surj⟩
  · exact False.elim (hemp.false (Classical.arbitrary X))
  let D : Set (ι → Bool) := {z | {i : ι | z i = true}.Finite}
  have hD_dense : Dense D := dense_finiteSupport_cantor ι
  have hIm_inf : (f '' D).Infinite := by
    intro hfin
    have hcl : IsClosed (f '' D) := hfin.isClosed
    have hsub : range f ⊆ f '' D := by
      have h1 : f '' (Set.univ : Set (ι → Bool)) ⊆ closure (f '' D) := by
        rw [← hD_dense.closure_eq]
        exact image_closure_subset_closure_image hf_cont
      rw [image_univ, hcl.closure_eq] at h1
      exact h1
    have huniv : (Set.univ : Set X) ⊆ f '' D := by
      rwa [hf_surj.range_eq] at hsub
    exact hinf (Set.finite_univ_iff.1 (hfin.subset huniv))
  let emb := hIm_inf.natEmbedding
  choose d hdD hfd using fun n : ℕ ↦ (emb n).property
  have hfd_inj : Injective (fun n ↦ f (d n)) := by
    intro m n hmn
    exact emb.injective (Subtype.ext ((hfd m).symm.trans (hmn.trans (hfd n))))
  let J : Set ι := ⋃ n : ℕ, {i : ι | d n i = true}
  have hJc : J.Countable := countable_iUnion fun n ↦ (hdD n).countable
  have : Countable J := hJc.to_subtype
  let ιMap : (J → Bool) → (ι → Bool) := fun g i ↦ if h : i ∈ J then g ⟨i, h⟩ else false
  have hι_cont : Continuous ιMap := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ J
    · have : (fun g : J → Bool ↦ ιMap g i) = fun g ↦ g ⟨i, hi⟩ := by
        funext g; simp [ιMap, hi]
      rw [this]
      exact continuous_apply (⟨i, hi⟩ : J)
    · have : (fun g : J → Bool ↦ ιMap g i) = fun _ ↦ false := by
        funext g; simp [ιMap, hi]
      rw [this]
      exact continuous_const
  let g : ℕ → (J → Bool) := fun n j ↦ d n j.val
  have hιg' : ∀ n, ιMap (g n) = d n := by
    intro n
    funext i
    by_cases hi : i ∈ J
    · simp [ιMap, hi, g]
    · have hfalse : d n i = false := by
        cases hval : d n i with
        | false => rfl
        | true => exact False.elim (hi (mem_iUnion.2 ⟨n, hval⟩))
      rw [hfalse]
      simp [ιMap, hi]
  have : SecondCountableTopology (J → Bool) := inferInstance
  have : CompactSpace (J → Bool) := inferInstance
  have : SeqCompactSpace (J → Bool) := inferInstance
  obtain ⟨z, _, φ, hφ_mono, hφ_tend⟩ := isSeqCompact_univ (x := g) (fun _ ↦ trivial)
  have hftend : Tendsto (fun n ↦ f (d (φ n))) atTop (𝓝 (f (ιMap z))) := by
    have hcomp_tend := (hf_cont.comp hι_cont).continuousAt.tendsto.comp hφ_tend
    simpa only [Function.comp_def, hιg'] using hcomp_tend
  exact ⟨⟨fun n ↦ f (d (φ n)), f (ιMap z), hfd_inj.comp hφ_mono.injective, hftend⟩⟩

/-- Every continuous surjection from a compact second-countable space onto a Hausdorff space makes
the target second-countable. -/
private theorem secondCountable_of_compact_surj {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [SecondCountableTopology K] [T2Space X] (g : K → X) (hg : Continuous g)
    (hsurj : Surjective g) : SecondCountableTopology X := by
  obtain ⟨B₀, hB₀c, _, hB₀bas⟩ := exists_countable_basis K
  let B : Set (Set K) := (fun F : Finset B₀ ↦ ⋃ U ∈ F, U.val) '' Set.univ
  have : Countable B₀ := hB₀c.to_subtype
  have hBc : B.Countable := (countable_univ (α := Finset B₀)).image _
  let V : Set (Set X) := (fun U : Set K ↦ (g '' Uᶜ)ᶜ) '' B
  have hVc : V.Countable := hBc.image _
  refine ⟨⟨V, hVc, ?_⟩⟩
  refine IsTopologicalBasis.eq_generateFrom ?_
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, ⟨F, _, rfl⟩, rfl⟩
    have hUo : IsOpen (⋃ W ∈ F, W.val) :=
      isOpen_biUnion fun W _ ↦ hB₀bas.isOpen W.property
    exact (hUo.isClosed_compl.isCompact.image hg).isClosed.isOpen_compl
  · intro x W hxW hWo
    have hfib : IsCompact (g ⁻¹' {x}) := (isClosed_singleton.preimage hg).isCompact
    have hsub : g ⁻¹' {x} ⊆ g ⁻¹' W := fun k hk ↦ by
      rw [mem_preimage, mem_singleton_iff.1 hk]
      exact hxW
    have hcov : ∀ k ∈ g ⁻¹' {x}, ∃ U : B₀, k ∈ U.val ∧ U.val ⊆ g ⁻¹' W := by
      intro k hk
      obtain ⟨U, hUB, hkU, hUW⟩ := hB₀bas.isOpen_iff.1 (hWo.preimage hg) k (hsub hk)
      exact ⟨⟨U, hUB⟩, hkU, hUW⟩
    choose U hUmem hUsub using hcov
    obtain ⟨F, hFcov⟩ := hfib.elim_finite_subcover
      (fun k : g ⁻¹' {x} ↦ (U k.val k.property).val)
      (fun k ↦ hB₀bas.isOpen (U k.val k.property).property)
      (fun k hk ↦ mem_iUnion.2 ⟨⟨k, hk⟩, hUmem k hk⟩)
    let F' : Finset B₀ := F.image fun k ↦ U k.val k.property
    let U₀ : Set K := ⋃ T ∈ F', T.val
    have hU₀B : U₀ ∈ B := ⟨F', trivial, rfl⟩
    have hfibU₀ : g ⁻¹' {x} ⊆ U₀ := by
      intro k hk
      obtain ⟨j, hjF, hkj⟩ := mem_iUnion₂.1 (hFcov hk)
      exact mem_iUnion₂.2 ⟨U j.val j.property, Finset.mem_image_of_mem _ hjF, hkj⟩
    have hU₀W : U₀ ⊆ g ⁻¹' W := by
      intro k hk
      obtain ⟨T, hTF', hkT⟩ := mem_iUnion₂.1 hk
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hTF'
      exact hUsub j.val j.property hkT
    refine ⟨(g '' U₀ᶜ)ᶜ, ⟨U₀, hU₀B, rfl⟩, ?_, ?_⟩
    · rintro ⟨k, hkU₀c, hgk⟩
      exact hkU₀c (hfibU₀ hgk)
    · intro y hy
      obtain ⟨k, rfl⟩ := hsurj y
      have hkU₀ : k ∈ U₀ := by
        by_contra hkc
        exact hy ⟨k, hkc, rfl⟩
      exact hU₀W hkU₀

/-- Every first-countable dyadic compactum is metrizable (Arhangel'skii–Efimov): each fibre
`f ⁻¹' {x}` is a closed `G_δ` in `ι → Bool` and hence depends on countably many coordinates;
closing under finite-support points produces a countable coordinate set `J ⊆ ι` on which `f`
already surjects onto `X`. -/
theorem dyadic_firstCountable_metrizable [DyadicSpace X] [FirstCountableTopology X] :
    MetrizableSpace X := by
  classical
  obtain ⟨hComp, hT2, hdyad⟩ := DyadicSpace.out (X := X)
  rcases hdyad with hemp | ⟨ι, f, hf_cont, hf_surj⟩
  · have : SecondCountableTopology X := inferInstance
    exact metrizableSpace_of_t3_secondCountable X
  -- Step 1: Every point fibre `f ⁻¹' {x}` depends on countably many coordinates `C x ⊆ ι`.
  have hdep : ∀ x : X, ∃ C : Set ι, C.Countable ∧
      ∀ y z : ι → Bool, f y = x → (∀ i ∈ C, z i = y i) → f z = x := by
    intro x
    obtain ⟨S, hS_bas, _⟩ := Filter.exists_antitone_basis (𝓝 x)
    have hUex : ∀ n : ℕ, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ S n := fun n ↦ by
      obtain ⟨U, hUS, hUo, hxU⟩ := mem_nhds_iff.1 (hS_bas.mem_of_mem (i := n) trivial)
      exact ⟨U, hUo, hxU, hUS⟩
    choose U hUo hxU hUS using hUex
    have hUeq : (⋂ n : ℕ, U n) = {x} := by
      ext y
      simp only [mem_iInter, mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        obtain ⟨W, hWo, hxW, hyW⟩ :=
          t1Space_iff_exists_open.1 (inferInstance : T1Space X) (Ne.symm hne)
        obtain ⟨n, _, hnW⟩ := hS_bas.mem_iff.1 (hWo.mem_nhds hxW)
        exact hyW (hnW (hUS n (hy n)))
      · rintro rfl n
        exact hxU n
    have hstep : ∀ n : ℕ, ∃ T : Finset ι,
        ∀ y z : ι → Bool, f y = x → (∀ i ∈ T, z i = y i) → f z ∈ U n := by
      intro n
      have hfib : IsCompact (f ⁻¹' {x}) := (isClosed_singleton.preimage hf_cont).isCompact
      have hopen : IsOpen (f ⁻¹' U n) := (hUo n).preimage hf_cont
      have hsub : f ⁻¹' {x} ⊆ f ⁻¹' U n := fun y hy ↦ by
        have hfx : f y = x := hy
        change f y ∈ U n
        rw [hfx]
        exact hxU n
      have hloc : ∀ y ∈ f ⁻¹' {x}, ∃ F : Finset ι,
          ∀ z : ι → Bool, (∀ i ∈ F, z i = y i) → f z ∈ U n := by
        intro y hy
        obtain ⟨F, u, huy, hFU⟩ := (isOpen_pi_iff.1 hopen) y (hsub hy)
        refine ⟨F, fun z hz ↦ hFU ?_⟩
        intro i hiF
        rw [hz i hiF]
        exact (huy i hiF).2
      choose F hF using hloc
      let W : (f ⁻¹' {x}) → Set (ι → Bool) :=
        fun y ↦ {z : ι → Bool | ∀ i ∈ F y.val y.property, z i = y.val i}
      have hWo : ∀ y, IsOpen (W y) := fun y ↦ by
        have : W y = ⋂ i ∈ F y.val y.property,
            (fun z : ι → Bool ↦ z i) ⁻¹' ({y.val i} : Set Bool) := by
          ext z; simp [W]
        rw [this]
        exact isOpen_biInter_finset fun i _ ↦
          (isOpen_discrete ({y.val i} : Set Bool)).preimage (continuous_apply i)
      obtain ⟨G, hGcov⟩ := hfib.elim_finite_subcover W hWo
        (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, fun _ _ ↦ rfl⟩)
      refine ⟨G.biUnion (fun y ↦ F y.val y.property), fun y z hfy hzy ↦ ?_⟩
      obtain ⟨w, hwG, hyw⟩ := mem_iUnion₂.1 (hGcov hfy)
      refine hF w.val w.property z fun i hiF ↦ ?_
      have hiT : i ∈ G.biUnion (fun y ↦ F y.val y.property) :=
        Finset.mem_biUnion.2 ⟨w, hwG, hiF⟩
      rw [hzy i hiT, hyw i hiF]
    choose T hT using hstep
    refine ⟨⋃ n : ℕ, (T n : Set ι), countable_iUnion fun n ↦ (T n).countable_toSet,
      fun y z hfy hzy ↦ ?_⟩
    have hmem : f z ∈ ⋂ n, U n := mem_iInter.2 fun n ↦
      hT n y z hfy fun i hi ↦ hzy i (mem_iUnion.2 ⟨n, hi⟩)
    rwa [hUeq, mem_singleton_iff] at hmem
  choose C hCc hCdep using hdep
  -- Step 2: Close a countable coordinate set `J` under finite-support points.
  let suppPoint : Finset ι → (ι → Bool) := fun F i ↦ decide (i ∈ F)
  let J : ℕ → Set ι := Nat.rec ∅ (fun _ Jn ↦
    Jn ∪ ⋃ F ∈ {F : Finset ι | (F : Set ι) ⊆ Jn}, C (f (suppPoint F)))
  have hJc : ∀ n, (J n).Countable := by
    intro n
    induction n with
    | zero => exact countable_empty
    | succ n ih =>
      have hfin_c : {F : Finset ι | (F : Set ι) ⊆ J n}.Countable := by
        have h1 : {s : Set ι | s.Finite ∧ s ⊆ J n}.Countable :=
          Set.countable_ofPred_finite_subset ih
        refine (h1.preimage (f := fun F : Finset ι ↦ (F : Set ι)) Finset.coe_injective).mono ?_
        intro F hF
        exact ⟨F.finite_toSet, hF⟩
      exact ih.union (hfin_c.biUnion fun F _ ↦ hCc (f (suppPoint F)))
  have hJmono : ∀ n, J n ⊆ J (n + 1) := fun _ ↦ subset_union_left
  have hJle : ∀ {m n}, m ≤ n → J m ⊆ J n := by
    intro m n hmn
    induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hJmono _)
  let Jinf : Set ι := ⋃ n, J n
  have hJinf_c : Jinf.Countable := countable_iUnion hJc
  let r : (ι → Bool) → (ι → Bool) := fun z i ↦ if i ∈ Jinf then z i else false
  have hr_cont : Continuous r := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ Jinf
    · have : (fun z : ι → Bool ↦ r z i) = fun z ↦ z i := by funext z; simp [r, hi]
      rw [this]
      exact continuous_apply i
    · have : (fun z : ι → Bool ↦ r z i) = fun _ ↦ false := by funext z; simp [r, hi]
      rw [this]
      exact continuous_const
  let E : Set (ι → Bool) := {z | {i : ι | r z i = true}.Finite}
  have hE_dense : Dense E := by
    refine (dense_finiteSupport_cantor ι).mono ?_
    intro z hz
    refine hz.subset ?_
    intro i hi
    change r z i = true at hi
    by_cases hJ : i ∈ Jinf
    · have hri : r z i = z i := by simp [r, hJ]
      change z i = true
      rw [← hri]
      exact hi
    · have hri : r z i = false := by simp [r, hJ]
      rw [hri] at hi
      exact False.elim (Bool.false_ne_true hi)
  have hagree : ∀ z ∈ E, f z = f (r z) := by
    intro z hz
    let F : Finset ι := hz.toFinset
    have hFsub : (F : Set ι) ⊆ Jinf := by
      intro i hi
      have hri : r z i = true := hz.mem_toFinset.1 hi
      by_contra hnot
      have hrf : r z i = false := by simp [r, hnot]
      rw [hrf] at hri
      exact Bool.false_ne_true hri
    have hF_in_n : ∃ n : ℕ, (F : Set ι) ⊆ J n := by
      have hchoose : ∀ i ∈ F, ∃ n, i ∈ J n := fun i hi ↦ mem_iUnion.1 (hFsub hi)
      choose idx hidx using hchoose
      let N : ℕ := F.attach.sup (fun i ↦ idx i.val i.property)
      refine ⟨N, fun i hi ↦ hJle (Finset.le_sup (f := fun j : F ↦ idx j.val j.property)
        (Finset.mem_attach F ⟨i, hi⟩)) (hidx i hi)⟩
    obtain ⟨n, hn⟩ := hF_in_n
    have hr_eq : r z = suppPoint F := by
      funext i
      by_cases hi : i ∈ F
      · have hri : r z i = true := hz.mem_toFinset.1 hi
        simp [hri, suppPoint, hi]
      · have hri : r z i = false := by
          cases hval : r z i with
          | false => rfl
          | true => exact False.elim (hi (hz.mem_toFinset.2 hval))
        simp [hri, suppPoint, hi]
    have hCsub : C (f (r z)) ⊆ Jinf := by
      rw [hr_eq]
      refine Subset.trans ?_ (subset_iUnion J (n + 1))
      refine Subset.trans ?_ subset_union_right
      exact subset_biUnion_of_mem (u := fun G : Finset ι ↦ C (f (suppPoint G))) hn
    refine hCdep (f (r z)) (r z) z rfl fun i hiC ↦ ?_
    have hiJ : i ∈ Jinf := hCsub hiC
    simp [r, hiJ]
  have hfr : f = f ∘ r := Continuous.ext_on hE_dense hf_cont (hf_cont.comp hr_cont) hagree
  -- Step 3: Factor `f` through the compact second-countable cube `Jinf → Bool`.
  have : Countable Jinf := hJinf_c.to_subtype
  let ιMap : (Jinf → Bool) → (ι → Bool) := fun g i ↦ if h : i ∈ Jinf then g ⟨i, h⟩ else false
  have hι_cont : Continuous ιMap := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ Jinf
    · have : (fun g : Jinf → Bool ↦ ιMap g i) = fun g ↦ g ⟨i, hi⟩ := by
        funext g; simp [ιMap, hi]
      rw [this]
      exact continuous_apply (⟨i, hi⟩ : Jinf)
    · have : (fun g : Jinf → Bool ↦ ιMap g i) = fun _ ↦ false := by
        funext g; simp [ιMap, hi]
      rw [this]
      exact continuous_const
  have hsurj' : Surjective (f ∘ ιMap) := by
    intro x
    obtain ⟨z, rfl⟩ := hf_surj x
    refine ⟨fun j ↦ z j.val, ?_⟩
    have hrz : ιMap (fun j ↦ z j.val) = r z := by
      funext i
      by_cases hi : i ∈ Jinf <;> simp [ιMap, r, hi]
    change f (ιMap (fun j ↦ z j.val)) = f z
    rw [hrz]
    exact (congrFun hfr z).symm
  have : SecondCountableTopology (Jinf → Bool) := inferInstance
  have : CompactSpace (Jinf → Bool) := inferInstance
  have : SecondCountableTopology X :=
    secondCountable_of_compact_surj (f ∘ ιMap) (hf_cont.comp hι_cont) hsurj'
  exact metrizableSpace_of_t3_secondCountable X

/-! ### Disjoint-sum (`X ⊕ Y`) transfer theorems -/

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem cardinalityAtMostContinuum_sum_iff_sameUniv :
    #(X ⊕ Y) ≤ 𝔠 ↔ #X ≤ 𝔠 ∧ #Y ≤ 𝔠 := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  constructor
  · intro h
    exact ⟨le_self_add.trans h, le_add_self.trans h⟩
  · rintro ⟨hX, hY⟩
    exact (add_le_add hX hY).trans (by
      rw [Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)])

private theorem weightAtMostContinuum_sum_iff_sameUniv :
    WeightAtMostContinuum (X ⊕ Y) ↔ WeightAtMostContinuum X ∧ WeightAtMostContinuum Y := by
  constructor
  · intro ⟨⟨B, hBbas, hBcard⟩⟩
    refine ⟨⟨⟨(fun U ↦ Sum.inl ⁻¹' U) '' B,
        isTopologicalBasis_preimage_inducing (IsEmbedding.inl (Y := Y)).isInducing hBbas,
        Cardinal.mk_image_le.trans hBcard⟩⟩,
      ⟨⟨(fun U ↦ Sum.inr ⁻¹' U) '' B,
        isTopologicalBasis_preimage_inducing (IsEmbedding.inr (X := X)).isInducing hBbas,
        Cardinal.mk_image_le.trans hBcard⟩⟩⟩
  · rintro ⟨⟨⟨BX, hBX, hBXc⟩⟩, ⟨⟨BY, hBY, hBYc⟩⟩⟩
    let B : Set (Set (X ⊕ Y)) :=
      ((fun U ↦ Sum.inl '' U) '' BX) ∪ ((fun V ↦ Sum.inr '' V) '' BY)
    refine ⟨⟨B, ?_, ?_⟩⟩
    · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ (⟨U, hU, rfl⟩ | ⟨V, hV, rfl⟩)
        · exact (IsOpenEmbedding.inl (Y := Y)).isOpenMap _ (hBX.isOpen hU)
        · exact (IsOpenEmbedding.inr (X := X)).isOpenMap _ (hBY.isOpen hV)
      · rintro (x | y) W hxW hWo
        · obtain ⟨U, hUB, hxU, hUW⟩ := hBX.isOpen_iff.1 (hWo.preimage continuous_inl) x hxW
          refine ⟨Sum.inl '' U, Or.inl ⟨U, hUB, rfl⟩, ⟨x, hxU, rfl⟩, ?_⟩
          rintro _ ⟨z, hzU, rfl⟩; exact hUW hzU
        · obtain ⟨V, hVB, hyV, hVW⟩ := hBY.isOpen_iff.1 (hWo.preimage continuous_inr) y hxW
          refine ⟨Sum.inr '' V, Or.inr ⟨V, hVB, rfl⟩, ⟨y, hyV, rfl⟩, ?_⟩
          rintro _ ⟨z, hzV, rfl⟩; exact hVW hzV
    · calc
        #B ≤ #((fun U : Set X ↦ Sum.inl '' U) '' BX) + #((fun V : Set Y ↦ Sum.inr '' V) '' BY) :=
          Cardinal.mk_union_le _ _
        _ ≤ #BX + #BY := add_le_add Cardinal.mk_image_le Cardinal.mk_image_le
        _ ≤ 𝔠 + 𝔠 := add_le_add hBXc hBYc
        _ = 𝔠 := Cardinal.add_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)

private theorem countablyTightSpace_sum_iff_sameUniv :
    CountablyTightSpace (X ⊕ Y) ↔ CountablyTightSpace X ∧ CountablyTightSpace Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨h⟩
    refine ⟨⟨fun A x hx ↦ ?_⟩, ⟨fun B y hy ↦ ?_⟩⟩
    · have hx' : Sum.inl x ∈ closure (Sum.inl '' A : Set (X ⊕ Y)) := by
        rw [hinl.closure_eq_preimage_closure_image] at hx
        exact hx
      obtain ⟨C, hCsub, hCc, hxC⟩ := h (Sum.inl '' A) (Sum.inl x) hx'
      refine ⟨Sum.inl ⁻¹' C, fun a ha ↦ ?_, hCc.preimage Sum.inl_injective, ?_⟩
      · obtain ⟨b, hbA, hba⟩ := hCsub ha
        exact Sum.inl.inj hba ▸ hbA
      · rw [hinl.closure_eq_preimage_closure_image]
        have heq : Sum.inl '' (Sum.inl ⁻¹' C) = C := by
          ext z
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hz
            obtain ⟨a, _, rfl⟩ := hCsub hz
            exact ⟨a, hz, rfl⟩
        change Sum.inl x ∈ closure (Sum.inl '' (Sum.inl ⁻¹' C))
        rwa [heq]
    · have hy' : Sum.inr y ∈ closure (Sum.inr '' B : Set (X ⊕ Y)) := by
        rw [hinr.closure_eq_preimage_closure_image] at hy
        exact hy
      obtain ⟨C, hCsub, hCc, hyC⟩ := h (Sum.inr '' B) (Sum.inr y) hy'
      refine ⟨Sum.inr ⁻¹' C, fun b hb ↦ ?_, hCc.preimage Sum.inr_injective, ?_⟩
      · obtain ⟨a, haB, hab⟩ := hCsub hb
        exact Sum.inr.inj hab ▸ haB
      · rw [hinr.closure_eq_preimage_closure_image]
        have heq : Sum.inr '' (Sum.inr ⁻¹' C) = C := by
          ext z
          constructor
          · rintro ⟨b, hb, rfl⟩; exact hb
          · intro hz
            obtain ⟨b, _, rfl⟩ := hCsub hz
            exact ⟨b, hz, rfl⟩
        change Sum.inr y ∈ closure (Sum.inr '' (Sum.inr ⁻¹' C))
        rwa [heq]
  · rintro ⟨⟨hX⟩, ⟨hY⟩⟩
    refine ⟨fun A z hz ↦ ?_⟩
    cases z with
    | inl x =>
      have hx : x ∈ closure (Sum.inl ⁻¹' A) := by
        rw [mem_closure_iff] at hz ⊢
        intro U hUo hxU
        obtain ⟨w, hwU, hwA⟩ := hz (Sum.inl '' U)
          ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo) ⟨x, hxU, rfl⟩
        obtain ⟨a, haU, rfl⟩ := hwU
        exact ⟨a, haU, hwA⟩
      obtain ⟨C, hCsub, hCc, hxC⟩ := hX (Sum.inl ⁻¹' A) x hx
      refine ⟨Sum.inl '' C, image_subset_iff.2 hCsub, hCc.image _, ?_⟩
      rw [hinl.closure_eq_preimage_closure_image] at hxC
      exact hxC
    | inr y =>
      have hy : y ∈ closure (Sum.inr ⁻¹' A) := by
        rw [mem_closure_iff] at hz ⊢
        intro V hVo hyV
        obtain ⟨w, hwV, hwA⟩ := hz (Sum.inr '' V)
          ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) ⟨y, hyV, rfl⟩
        obtain ⟨b, hbV, rfl⟩ := hwV
        exact ⟨b, hbV, hwA⟩
      obtain ⟨C, hCsub, hCc, hyC⟩ := hY (Sum.inr ⁻¹' A) y hy
      refine ⟨Sum.inr '' C, image_subset_iff.2 hCsub, hCc.image _, ?_⟩
      rw [hinr.closure_eq_preimage_closure_image] at hyC
      exact hyC

private theorem radialSpace_sum_iff_sameUniv :
    RadialSpace (X ⊕ Y) ↔ RadialSpace X ∧ RadialSpace Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨h⟩
    refine ⟨⟨fun A x hx ↦ ?_⟩, ⟨fun B y hy ↦ ?_⟩⟩
    · have hx' : Sum.inl x ∈ closure (Sum.inl '' A : Set (X ⊕ Y)) := by
        rw [hinl.closure_eq_preimage_closure_image] at hx
        exact hx
      obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := h (Sum.inl '' A) (Sum.inl x) hx'
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      have hmem : ∀ s : S, ∃ a ∈ A, Sum.inl a = s.val := fun s ↦ hSsub s.property
      choose f hfA hfeq using hmem
      refine exists_wellOrdered_subset_of_net (I := S) (f := f) hfA ?_
      rw [hinl.tendsto_nhds_iff]
      simpa only [Function.comp_def, hfeq] using hStend
    · have hy' : Sum.inr y ∈ closure (Sum.inr '' B : Set (X ⊕ Y)) := by
        rw [hinr.closure_eq_preimage_closure_image] at hy
        exact hy
      obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := h (Sum.inr '' B) (Sum.inr y) hy'
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      have hmem : ∀ s : S, ∃ b ∈ B, Sum.inr b = s.val := fun s ↦ hSsub s.property
      choose f hfB hfeq using hmem
      refine exists_wellOrdered_subset_of_net (I := S) (f := f) hfB ?_
      rw [hinr.tendsto_nhds_iff]
      simpa only [Function.comp_def, hfeq] using hStend
  · rintro ⟨⟨hX⟩, ⟨hY⟩⟩
    refine ⟨fun A z hz ↦ ?_⟩
    cases z with
    | inl x =>
      have hx : x ∈ closure (Sum.inl ⁻¹' A) := by
        rw [mem_closure_iff] at hz ⊢
        intro U hUo hxU
        obtain ⟨w, hwU, hwA⟩ := hz (Sum.inl '' U)
          ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo) ⟨x, hxU, rfl⟩
        obtain ⟨a, haU, rfl⟩ := hwU
        exact ⟨a, haU, hwA⟩
      obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := hX (Sum.inl ⁻¹' A) x hx
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      exact exists_wellOrdered_subset_of_net (I := S) (f := fun s : S ↦ Sum.inl s.val)
        (fun s ↦ hSsub s.property) (continuous_inl.continuousAt.tendsto.comp hStend)
    | inr y =>
      have hy : y ∈ closure (Sum.inr ⁻¹' A) := by
        rw [mem_closure_iff] at hz ⊢
        intro V hVo hyV
        obtain ⟨w, hwV, hwA⟩ := hz (Sum.inr '' V)
          ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) ⟨y, hyV, rfl⟩
        obtain ⟨b, hbV, rfl⟩ := hwV
        exact ⟨b, hbV, hwA⟩
      obtain ⟨S, hSne, hSlo, hSwf, hSsub, hStend⟩ := hY (Sum.inr ⁻¹' A) y hy
      let _ : LinearOrder S := hSlo
      have : WellFoundedLT S := hSwf
      have : Nonempty S := hSne
      exact exists_wellOrdered_subset_of_net (I := S) (f := fun s : S ↦ Sum.inr s.val)
        (fun s ↦ hSsub s.property) (continuous_inr.continuousAt.tendsto.comp hStend)

private theorem hasNontrivialConvergentSequence_sum_iff_sameUniv :
    HasNontrivialConvergentSequence (X ⊕ Y) ↔
      HasNontrivialConvergentSequence X ∨ HasNontrivialConvergentSequence Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨⟨f, z, hfinj, hftend⟩⟩
    cases z with
    | inl x =>
      have hev : ∀ᶠ n in atTop, f n ∈ range (Sum.inl : X → X ⊕ Y) :=
        (tendsto_nhds.1 hftend) _ (IsOpenEmbedding.inl (Y := Y)).isOpen_range ⟨x, rfl⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      choose g hg using fun n : ℕ ↦ hN (n + N) (Nat.le_add_left N n)
      refine Or.inl ⟨⟨g, x, ?_, ?_⟩⟩
      · intro m n hmn
        have : f (m + N) = f (n + N) := by rw [← hg m, ← hg n, hmn]
        exact Nat.add_right_cancel (hfinj this)
      · rw [hinl.tendsto_nhds_iff]
        have hshift : Tendsto (fun n ↦ f (n + N)) atTop (𝓝 (Sum.inl x)) :=
          hftend.comp (tendsto_add_atTop_nat N)
        simpa only [Function.comp_def, hg] using hshift
    | inr y =>
      have hev : ∀ᶠ n in atTop, f n ∈ range (Sum.inr : Y → X ⊕ Y) :=
        (tendsto_nhds.1 hftend) _ (IsOpenEmbedding.inr (X := X)).isOpen_range ⟨y, rfl⟩
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      choose g hg using fun n : ℕ ↦ hN (n + N) (Nat.le_add_left N n)
      refine Or.inr ⟨⟨g, y, ?_, ?_⟩⟩
      · intro m n hmn
        have : f (m + N) = f (n + N) := by rw [← hg m, ← hg n, hmn]
        exact Nat.add_right_cancel (hfinj this)
      · rw [hinr.tendsto_nhds_iff]
        have hshift : Tendsto (fun n ↦ f (n + N)) atTop (𝓝 (Sum.inr y)) :=
          hftend.comp (tendsto_add_atTop_nat N)
        simpa only [Function.comp_def, hg] using hshift
  · rintro (⟨⟨f, x, hfinj, hftend⟩⟩ | ⟨⟨g, y, hginj, hgtend⟩⟩)
    · exact ⟨⟨Sum.inl ∘ f, Sum.inl x, Sum.inl_injective.comp hfinj,
        continuous_inl.continuousAt.tendsto.comp hftend⟩⟩
    · exact ⟨⟨Sum.inr ∘ g, Sum.inr y, Sum.inr_injective.comp hginj,
        continuous_inr.continuousAt.tendsto.comp hgtend⟩⟩

/-- Helper: `Ultrafilter.map q` is a topological embedding when `q : ℕ → ℕ` is injective. -/
private theorem isEmbedding_ultrafilter_map {q : ℕ → ℕ} (hq : Injective q) :
    IsEmbedding (Ultrafilter.map q) := by
  obtain ⟨r, hr⟩ := hq.hasLeftInverse
  have hcont : Continuous (Ultrafilter.map q) := StoneCechNaturals.continuous_map_nat q
  have hinj : Injective (Ultrafilter.map q) := fun u v huv ↦ by
    have h1 := congrArg (Ultrafilter.map r) huv
    simpa only [Ultrafilter.map_map, hr.comp_eq_id, Ultrafilter.map_id] using h1
  exact (hcont.isClosedEmbedding hinj).isEmbedding

private theorem containsBetaNat_sum_iff_sameUniv :
    ContainsBetaNat (X ⊕ Y) ↔ ContainsBetaNat X ∨ ContainsBetaNat Y := by
  constructor
  · intro ⟨⟨e, he⟩⟩
    let A : Set ℕ := {n : ℕ | e (pure n) ∈ range (Sum.inl : X → X ⊕ Y)}
    have hinf : A.Infinite ∨ Aᶜ.Infinite := by
      by_contra h
      push Not at h
      have : (Set.univ : Set ℕ).Finite := by
        rw [← union_compl_self A]
        exact h.1.union h.2
      exact infinite_univ this
    rcases hinf with hAinf | hAcinf
    · let embA := Set.Infinite.natEmbedding A hAinf
      let q : ℕ → ℕ := fun n ↦ (embA n).val
      have hq_inj : Injective q := fun m n h ↦ embA.injective (Subtype.ext h)
      have hq_mem : ∀ n, e (pure (q n)) ∈ range (Sum.inl : X → X ⊕ Y) := fun n ↦
        (embA n).property
      have hmap_emb : IsEmbedding (Ultrafilter.map q) := isEmbedding_ultrafilter_map hq_inj
      have hsub : range (e ∘ Ultrafilter.map q) ⊆ range (Sum.inl : X → X ⊕ Y) := by
        rintro _ ⟨u, rfl⟩
        have hu_mem : u ∈ closure (range (pure : ℕ → Ultrafilter ℕ)) :=
          (denseRange_pure (α := ℕ)).closure_eq.symm ▸ trivial
        have hmap_mem : Ultrafilter.map q u ∈ closure (Ultrafilter.map q '' range pure) :=
          image_closure_subset_closure_image hmap_emb.continuous ⟨u, hu_mem, rfl⟩
        have he_mem : e (Ultrafilter.map q u) ∈
            closure (e '' (Ultrafilter.map q '' range pure)) :=
          image_closure_subset_closure_image he.continuous ⟨_, hmap_mem, rfl⟩
        have him_sub : e '' (Ultrafilter.map q '' range pure) ⊆
            range (Sum.inl : X → X ⊕ Y) := by
          rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
          simpa only [Ultrafilter.map_pure] using hq_mem n
        exact ((IsClosedEmbedding.inl (Y := Y)).isClosed_range.closure_subset_iff.2 him_sub) he_mem
      choose g hg using fun u : Ultrafilter ℕ ↦ hsub ⟨u, rfl⟩
      refine Or.inl ⟨⟨g, ?_⟩⟩
      have hcomp : Sum.inl ∘ g = e ∘ Ultrafilter.map q := funext hg
      exact (IsEmbedding.inl (Y := Y)).of_comp_iff.1 (hcomp ▸ he.comp hmap_emb)
    · let embAc := Set.Infinite.natEmbedding Aᶜ hAcinf
      let q : ℕ → ℕ := fun n ↦ (embAc n).val
      have hq_inj : Injective q := fun m n h ↦ embAc.injective (Subtype.ext h)
      have hq_mem : ∀ n, e (pure (q n)) ∈ range (Sum.inr : Y → X ⊕ Y) := fun n ↦ by
        cases hval : e (pure (q n)) with
        | inl x =>
          exact False.elim ((embAc n).property ⟨x, hval.symm⟩)
        | inr y => exact ⟨y, rfl⟩
      have hmap_emb : IsEmbedding (Ultrafilter.map q) := isEmbedding_ultrafilter_map hq_inj
      have hsub : range (e ∘ Ultrafilter.map q) ⊆ range (Sum.inr : Y → X ⊕ Y) := by
        rintro _ ⟨u, rfl⟩
        have hu_mem : u ∈ closure (range (pure : ℕ → Ultrafilter ℕ)) :=
          (denseRange_pure (α := ℕ)).closure_eq.symm ▸ trivial
        have hmap_mem : Ultrafilter.map q u ∈ closure (Ultrafilter.map q '' range pure) :=
          image_closure_subset_closure_image hmap_emb.continuous ⟨u, hu_mem, rfl⟩
        have he_mem : e (Ultrafilter.map q u) ∈
            closure (e '' (Ultrafilter.map q '' range pure)) :=
          image_closure_subset_closure_image he.continuous ⟨_, hmap_mem, rfl⟩
        have him_sub : e '' (Ultrafilter.map q '' range pure) ⊆
            range (Sum.inr : Y → X ⊕ Y) := by
          rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
          simpa only [Ultrafilter.map_pure] using hq_mem n
        exact ((IsClosedEmbedding.inr (X := X)).isClosed_range.closure_subset_iff.2 him_sub) he_mem
      choose g hg using fun u : Ultrafilter ℕ ↦ hsub ⟨u, rfl⟩
      refine Or.inr ⟨⟨g, ?_⟩⟩
      have hcomp : Sum.inr ∘ g = e ∘ Ultrafilter.map q := funext hg
      exact (IsEmbedding.inr (X := X)).of_comp_iff.1 (hcomp ▸ he.comp hmap_emb)
  · rintro (⟨⟨e, he⟩⟩ | ⟨⟨e, he⟩⟩)
    · exact ⟨⟨Sum.inl ∘ e, (IsEmbedding.inl (Y := Y)).comp he⟩⟩
    · exact ⟨⟨Sum.inr ∘ e, (IsEmbedding.inr (X := X)).comp he⟩⟩

/-- Helper: every subspace `S ⊆ X ⊕ Y` is homeomorphic to `(Sum.inl ⁻¹' S) ⊕ (Sum.inr ⁻¹' S)`. -/
private def subtypeSumHomeomorph (S : Set (X ⊕ Y)) :
    S ≃ₜ ((Sum.inl ⁻¹' S : Set X) ⊕ (Sum.inr ⁻¹' S : Set Y)) where
  toFun s := match h : s.val with
    | Sum.inl x => Sum.inl ⟨x, by simpa only [mem_preimage, ← h] using s.property⟩
    | Sum.inr y => Sum.inr ⟨y, by simpa only [mem_preimage, ← h] using s.property⟩
  invFun t := match t with
    | Sum.inl x => ⟨Sum.inl x.val, x.property⟩
    | Sum.inr y => ⟨Sum.inr y.val, y.property⟩
  left_inv s := by
    rcases s with ⟨x | y, hs⟩ <;> rfl
  right_inv t := by
    rcases t with ⟨x, hx⟩ | ⟨y, hy⟩ <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    intro W hWo
    rw [isOpen_sum_iff] at hWo
    obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1 hWo.1
    obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.1 hWo.2
    rw [isOpen_induced_iff]
    refine ⟨Sum.inl '' U ∪ Sum.inr '' V,
      ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo).union
        ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo), ?_⟩
    ext ⟨x | y, hs⟩
    · simp only [mem_preimage, mem_union, mem_image, Sum.inl.injEq, reduceCtorEq, exists_eq_right,
        and_false, exists_false, or_false]
      change x ∈ U ↔ Sum.inl (⟨x, hs⟩ : (Sum.inl ⁻¹' S : Set X)) ∈ W
      have : (⟨x, hs⟩ : (Sum.inl ⁻¹' S : Set X)) ∈ Subtype.val ⁻¹' U ↔
          (⟨x, hs⟩ : (Sum.inl ⁻¹' S : Set X)) ∈ Sum.inl ⁻¹' W := by
        rw [hUeq]
      exact this
    · simp only [mem_preimage, mem_union, mem_image, reduceCtorEq, and_false, exists_false,
        Sum.inr.injEq, exists_eq_right, false_or]
      change y ∈ V ↔ Sum.inr (⟨y, hs⟩ : (Sum.inr ⁻¹' S : Set Y)) ∈ W
      have : (⟨y, hs⟩ : (Sum.inr ⁻¹' S : Set Y)) ∈ Subtype.val ⁻¹' V ↔
          (⟨y, hs⟩ : (Sum.inr ⁻¹' S : Set Y)) ∈ Sum.inr ⁻¹' W := by
        rw [hVeq]
      exact this
  continuous_invFun := by
    refine continuous_sum_dom.2 ⟨?_, ?_⟩
    · exact Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_inr.comp continuous_subtype_val) _

/-- Helper: `S ≃ₜ (Sum.inl '' S : Set (X ⊕ Y))`. -/
private def subtypeInlImageHomeomorph (S : Set X) :
    S ≃ₜ (Sum.inl '' S : Set (X ⊕ Y)) where
  toFun x := ⟨Sum.inl x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun z := ⟨match h : z.val with
    | Sum.inl x => x
    | Sum.inr _ => False.elim (by
        rcases z.property with ⟨a, _, ha⟩
        exact Sum.inl_ne_inr (ha.trans h)),
    by
      rcases z with ⟨zval, a, ha, rfl⟩
      exact ha⟩
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨zval, a, ha, rfl⟩
    rfl
  continuous_toFun := Continuous.subtype_mk (continuous_inl.comp continuous_subtype_val) _
  continuous_invFun := by
    rw [continuous_def]
    intro W hWo
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.1 hWo
    rw [isOpen_induced_iff]
    refine ⟨Sum.inl '' U, (IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo, ?_⟩
    ext ⟨zval, a, ha, rfl⟩
    simp only [mem_preimage, mem_image, Sum.inl.injEq, exists_eq_right]

/-- Helper: `T ≃ₜ (Sum.inr '' T : Set (X ⊕ Y))`. -/
private def subtypeInrImageHomeomorph (T : Set Y) :
    T ≃ₜ (Sum.inr '' T : Set (X ⊕ Y)) where
  toFun y := ⟨Sum.inr y.val, ⟨y.val, y.property, rfl⟩⟩
  invFun z := ⟨match h : z.val with
    | Sum.inr y => y
    | Sum.inl _ => False.elim (by
        rcases z.property with ⟨b, _, hb⟩
        exact Sum.inr_ne_inl (hb.trans h)),
    by
      rcases z with ⟨zval, b, hb, rfl⟩
      exact hb⟩
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨zval, b, hb, rfl⟩
    rfl
  continuous_toFun := Continuous.subtype_mk (continuous_inr.comp continuous_subtype_val) _
  continuous_invFun := by
    rw [continuous_def]
    intro W hWo
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hWo
    rw [isOpen_induced_iff]
    refine ⟨Sum.inr '' V, (IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo, ?_⟩
    ext ⟨zval, b, hb, rfl⟩
    simp only [mem_preimage, mem_image, Sum.inr.injEq, exists_eq_right]

private theorem hereditarilyParacompactSpace_sum_iff_sameUniv :
    HereditarilyParacompactSpace (X ⊕ Y) ↔
      HereditarilyParacompactSpace X ∧ HereditarilyParacompactSpace Y := by
  constructor
  · intro ⟨h⟩
    refine ⟨⟨fun S ↦ ?_⟩, ⟨fun T ↦ ?_⟩⟩
    · have : ParacompactSpace (Sum.inl '' S : Set (X ⊕ Y)) := h (Sum.inl '' S)
      exact (Homeomorph.paracompactSpace_iff (subtypeInlImageHomeomorph (Y := Y) S)).2 inferInstance
    · have : ParacompactSpace (Sum.inr '' T : Set (X ⊕ Y)) := h (Sum.inr '' T)
      exact (Homeomorph.paracompactSpace_iff (subtypeInrImageHomeomorph (X := X) T)).2 inferInstance
  · rintro ⟨⟨hX⟩, ⟨hY⟩⟩
    refine ⟨fun S ↦ ?_⟩
    have : ParacompactSpace (Sum.inl ⁻¹' S : Set X) := hX _
    have : ParacompactSpace (Sum.inr ⁻¹' S : Set Y) := hY _
    have : ParacompactSpace ((Sum.inl ⁻¹' S : Set X) ⊕ (Sum.inr ⁻¹' S : Set Y)) :=
      paracompactSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
    exact (Homeomorph.paracompactSpace_iff (subtypeSumHomeomorph S)).2 inferInstance

private theorem hereditarilySeparableSpace_sum_iff_sameUniv :
    HereditarilySeparableSpace (X ⊕ Y) ↔
      HereditarilySeparableSpace X ∧ HereditarilySeparableSpace Y := by
  constructor
  · intro ⟨h⟩
    refine ⟨⟨fun S ↦ ?_⟩, ⟨fun T ↦ ?_⟩⟩
    · have : SeparableSpace (Sum.inl '' S : Set (X ⊕ Y)) := h (Sum.inl '' S)
      exact (Homeomorph.separableSpace_iff (subtypeInlImageHomeomorph (Y := Y) S)).2 inferInstance
    · have : SeparableSpace (Sum.inr '' T : Set (X ⊕ Y)) := h (Sum.inr '' T)
      exact (Homeomorph.separableSpace_iff (subtypeInrImageHomeomorph (X := X) T)).2 inferInstance
  · rintro ⟨⟨hX⟩, ⟨hY⟩⟩
    refine ⟨fun S ↦ ?_⟩
    have : SeparableSpace (Sum.inl ⁻¹' S : Set X) := hX _
    have : SeparableSpace (Sum.inr ⁻¹' S : Set Y) := hY _
    have : SeparableSpace ((Sum.inl ⁻¹' S : Set X) ⊕ (Sum.inr ⁻¹' S : Set Y)) :=
      separableSpace_sum_iff.2 ⟨inferInstance, inferInstance⟩
    exact (Homeomorph.separableSpace_iff (subtypeSumHomeomorph S)).2 inferInstance

private theorem fSpace_sum_iff_sameUniv :
    FSpace (X ⊕ Y) ↔ FSpace X ∧ FSpace Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨h⟩
    refine ⟨⟨fun f g hdisj ↦ ?_⟩, ⟨fun f g hdisj ↦ ?_⟩⟩
    · let f' : C(X ⊕ Y, ℝ) := ⟨Sum.elim f (fun _ ↦ 0), f.continuous.sumElim continuous_const⟩
      let g' : C(X ⊕ Y, ℝ) := ⟨Sum.elim g (fun _ ↦ 0), g.continuous.sumElim continuous_const⟩
      have hdisj' : Disjoint {z | f' z ≠ 0} {z | g' z ≠ 0} := by
        rw [disjoint_left]
        rintro (x | y) hf hg
        · exact (disjoint_left.1 hdisj) hf hg
        · exact hf rfl
      have hcl := h f' g' hdisj'
      rw [disjoint_left]
      intro x hxf hxg
      have h1 : Sum.inl x ∈ closure {z | f' z ≠ 0} := by
        have hsub : Sum.inl '' {a | f a ≠ 0} ⊆ {z | f' z ≠ 0} := by
          rintro _ ⟨a, ha, rfl⟩; exact ha
        rw [hinl.closure_eq_preimage_closure_image] at hxf
        exact closure_mono hsub hxf
      have h2 : Sum.inl x ∈ closure {z | g' z ≠ 0} := by
        have hsub : Sum.inl '' {a | g a ≠ 0} ⊆ {z | g' z ≠ 0} := by
          rintro _ ⟨a, ha, rfl⟩; exact ha
        rw [hinl.closure_eq_preimage_closure_image] at hxg
        exact closure_mono hsub hxg
      exact (disjoint_left.1 hcl) h1 h2
    · let f' : C(X ⊕ Y, ℝ) := ⟨Sum.elim (fun _ ↦ 0) f, continuous_const.sumElim f.continuous⟩
      let g' : C(X ⊕ Y, ℝ) := ⟨Sum.elim (fun _ ↦ 0) g, continuous_const.sumElim g.continuous⟩
      have hdisj' : Disjoint {z | f' z ≠ 0} {z | g' z ≠ 0} := by
        rw [disjoint_left]
        rintro (x | y) hf hg
        · exact hf rfl
        · exact (disjoint_left.1 hdisj) hf hg
      have hcl := h f' g' hdisj'
      rw [disjoint_left]
      intro y hyf hyg
      have h1 : Sum.inr y ∈ closure {z | f' z ≠ 0} := by
        have hsub : Sum.inr '' {b | f b ≠ 0} ⊆ {z | f' z ≠ 0} := by
          rintro _ ⟨b, hb, rfl⟩; exact hb
        rw [hinr.closure_eq_preimage_closure_image] at hyf
        exact closure_mono hsub hyf
      have h2 : Sum.inr y ∈ closure {z | g' z ≠ 0} := by
        have hsub : Sum.inr '' {b | g b ≠ 0} ⊆ {z | g' z ≠ 0} := by
          rintro _ ⟨b, hb, rfl⟩; exact hb
        rw [hinr.closure_eq_preimage_closure_image] at hyg
        exact closure_mono hsub hyg
      exact (disjoint_left.1 hcl) h1 h2
  · rintro ⟨⟨hX⟩, ⟨hY⟩⟩
    refine ⟨fun f g hdisj ↦ ?_⟩
    rw [disjoint_left]
    rintro (x | y) hxf hxg
    · let fx : C(X, ℝ) := ⟨f ∘ Sum.inl, f.continuous.comp continuous_inl⟩
      let gx : C(X, ℝ) := ⟨g ∘ Sum.inl, g.continuous.comp continuous_inl⟩
      have hdx : Disjoint {a | fx a ≠ 0} {a | gx a ≠ 0} := by
        rw [disjoint_left]
        intro a ha1 ha2
        exact (disjoint_left.1 hdisj) ha1 ha2
      have hx1 : x ∈ closure {a | fx a ≠ 0} := by
        rw [mem_closure_iff] at hxf ⊢
        intro U hUo hxU
        obtain ⟨z, hzU, hzf⟩ := hxf (Sum.inl '' U)
          ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo) ⟨x, hxU, rfl⟩
        obtain ⟨a, haU, rfl⟩ := hzU
        exact ⟨a, haU, hzf⟩
      have hx2 : x ∈ closure {a | gx a ≠ 0} := by
        rw [mem_closure_iff] at hxg ⊢
        intro U hUo hxU
        obtain ⟨z, hzU, hzg⟩ := hxg (Sum.inl '' U)
          ((IsOpenEmbedding.inl (Y := Y)).isOpenMap _ hUo) ⟨x, hxU, rfl⟩
        obtain ⟨a, haU, rfl⟩ := hzU
        exact ⟨a, haU, hzg⟩
      exact (disjoint_left.1 (hX fx gx hdx)) hx1 hx2
    · let fy : C(Y, ℝ) := ⟨f ∘ Sum.inr, f.continuous.comp continuous_inr⟩
      let gy : C(Y, ℝ) := ⟨g ∘ Sum.inr, g.continuous.comp continuous_inr⟩
      have hdy : Disjoint {b | fy b ≠ 0} {b | gy b ≠ 0} := by
        rw [disjoint_left]
        intro b hb1 hb2
        exact (disjoint_left.1 hdisj) hb1 hb2
      have hy1 : y ∈ closure {b | fy b ≠ 0} := by
        rw [mem_closure_iff] at hxf ⊢
        intro V hVo hyV
        obtain ⟨z, hzV, hzf⟩ := hxf (Sum.inr '' V)
          ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) ⟨y, hyV, rfl⟩
        obtain ⟨b, hbV, rfl⟩ := hzV
        exact ⟨b, hbV, hzf⟩
      have hy2 : y ∈ closure {b | gy b ≠ 0} := by
        rw [mem_closure_iff] at hxg ⊢
        intro V hVo hyV
        obtain ⟨z, hzV, hzg⟩ := hxg (Sum.inr '' V)
          ((IsOpenEmbedding.inr (X := X)).isOpenMap _ hVo) ⟨y, hyV, rfl⟩
        obtain ⟨b, hbV, rfl⟩ := hzV
        exact ⟨b, hbV, hzg⟩
      exact (disjoint_left.1 (hY fy gy hdy)) hy1 hy2

private theorem dyadicSpace_sum_iff_sameUniv :
    DyadicSpace (X ⊕ Y) ↔ DyadicSpace X ∧ DyadicSpace Y := by
  classical
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨⟨hComp, hT2, hdyad⟩⟩
    have : CompactSpace (X ⊕ Y) := hComp
    have : T2Space (X ⊕ Y) := hT2
    have hCompX : CompactSpace X :=
      ⟨hinl.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inl (Y := Y)).isClosed_range.isCompact)⟩
    have hCompY : CompactSpace Y :=
      ⟨hinr.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inr (X := X)).isClosed_range.isCompact)⟩
    have hT2X : T2Space X := (IsEmbedding.inl (Y := Y)).t2Space
    have hT2Y : T2Space Y := (IsEmbedding.inr (X := X)).t2Space
    rcases hdyad with hemp | ⟨ι, f, hf_cont, hf_surj⟩
    · exact ⟨⟨⟨hCompX, hT2X, Or.inl ⟨fun x ↦ hemp.false (Sum.inl x)⟩⟩⟩,
        ⟨⟨hCompY, hT2Y, Or.inl ⟨fun y ↦ hemp.false (Sum.inr y)⟩⟩⟩⟩
    · refine ⟨⟨⟨hCompX, hT2X, ?_⟩⟩, ⟨⟨hCompY, hT2Y, ?_⟩⟩⟩
      · by_cases hXne : Nonempty X
        · rcases hXne with ⟨x₀⟩
          let U : Set (ι → Bool) := f ⁻¹' range (Sum.inl : X → X ⊕ Y)
          have hUo : IsOpen U := (IsOpenEmbedding.inl (Y := Y)).isOpen_range.preimage hf_cont
          have hUc : IsClosed U := (IsClosedEmbedding.inl (Y := Y)).isClosed_range.preimage hf_cont
          let g : (ι → Bool) → X := fun z ↦ match f z with
            | Sum.inl x => x
            | Sum.inr _ => x₀
          have hg_cont : Continuous g := by
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hz : z ∈ U
            · obtain ⟨x, hx⟩ := hz
              have hev : (fun w ↦ Sum.inl (g w) : (ι → Bool) → X ⊕ Y) =ᶠ[𝓝 z] f := by
                filter_upwards [hUo.mem_nhds ⟨x, hx⟩] with w ⟨a, ha⟩
                simp only [g, ← ha]
              rw [ContinuousAt, hinl.tendsto_nhds_iff]
              have hval : Sum.inl (g z) = f z := by simp only [g, ← hx]
              rw [hval]
              exact hf_cont.continuousAt.tendsto.congr' hev.symm
            · have hev : g =ᶠ[𝓝 z] fun _ ↦ x₀ := by
                filter_upwards [hUc.isOpen_compl.mem_nhds hz] with w hw
                cases hfw : f w with
                | inl a => exact False.elim (hw ⟨a, hfw.symm⟩)
                | inr b => simp only [g, hfw]
              exact continuousAt_const.congr hev.symm
          have hg_surj : Surjective g := fun x ↦ by
            obtain ⟨z, hz⟩ := hf_surj (Sum.inl x)
            exact ⟨z, by simp only [g, hz]⟩
          exact Or.inr ⟨ι, g, hg_cont, hg_surj⟩
        · exact Or.inl (not_nonempty_iff.1 hXne)
      · by_cases hYne : Nonempty Y
        · rcases hYne with ⟨y₀⟩
          let V : Set (ι → Bool) := f ⁻¹' range (Sum.inr : Y → X ⊕ Y)
          have hVo : IsOpen V := (IsOpenEmbedding.inr (X := X)).isOpen_range.preimage hf_cont
          have hVc : IsClosed V := (IsClosedEmbedding.inr (X := X)).isClosed_range.preimage hf_cont
          let g : (ι → Bool) → Y := fun z ↦ match f z with
            | Sum.inl _ => y₀
            | Sum.inr y => y
          have hg_cont : Continuous g := by
            rw [continuous_iff_continuousAt]
            intro z
            by_cases hz : z ∈ V
            · obtain ⟨y, hy⟩ := hz
              have hev : (fun w ↦ Sum.inr (g w) : (ι → Bool) → X ⊕ Y) =ᶠ[𝓝 z] f := by
                filter_upwards [hVo.mem_nhds ⟨y, hy⟩] with w ⟨b, hb⟩
                simp only [g, ← hb]
              rw [ContinuousAt, hinr.tendsto_nhds_iff]
              have hval : Sum.inr (g z) = f z := by simp only [g, ← hy]
              rw [hval]
              exact hf_cont.continuousAt.tendsto.congr' hev.symm
            · have hev : g =ᶠ[𝓝 z] fun _ ↦ y₀ := by
                filter_upwards [hVc.isOpen_compl.mem_nhds hz] with w hw
                cases hfw : f w with
                | inl a => simp only [g, hfw]
                | inr b => exact False.elim (hw ⟨b, hfw.symm⟩)
              exact continuousAt_const.congr hev.symm
          have hg_surj : Surjective g := fun y ↦ by
            obtain ⟨z, hz⟩ := hf_surj (Sum.inr y)
            exact ⟨z, by simp only [g, hz]⟩
          exact Or.inr ⟨ι, g, hg_cont, hg_surj⟩
        · exact Or.inl (not_nonempty_iff.1 hYne)
  · rintro ⟨⟨⟨hCX, hT2X, hDX⟩⟩, ⟨⟨hCY, hT2Y, hDY⟩⟩⟩
    have : CompactSpace X := hCX
    have : CompactSpace Y := hCY
    have : T2Space X := hT2X
    have : T2Space Y := hT2Y
    refine ⟨⟨inferInstance, inferInstance, ?_⟩⟩
    rcases hDX with hempX | ⟨ιX, fX, hfXc, hfXs⟩
    · rcases hDY with hempY | ⟨ιY, fY, hfYc, hfYs⟩
      · exact Or.inl inferInstance
      · exact Or.inr ⟨ιY, Sum.inr ∘ fY, continuous_inr.comp hfYc, fun z ↦ match z with
          | Sum.inl x => hempX.elim x
          | Sum.inr y => by obtain ⟨w, rfl⟩ := hfYs y; exact ⟨w, rfl⟩⟩
    · rcases hDY with hempY | ⟨ιY, fY, hfYc, hfYs⟩
      · exact Or.inr ⟨ιX, Sum.inl ∘ fX, continuous_inl.comp hfXc, fun z ↦ match z with
          | Sum.inl x => by obtain ⟨w, rfl⟩ := hfXs x; exact ⟨w, rfl⟩
          | Sum.inr y => hempY.elim y⟩
      · let f1 : (Option (ιX ⊕ ιY) → Bool) → X ⊕ Y :=
          fun h ↦ Sum.inl (fX fun i ↦ h (some (Sum.inl i)))
        let f2 : (Option (ιX ⊕ ιY) → Bool) → X ⊕ Y :=
          fun h ↦ Sum.inr (fY fun j ↦ h (some (Sum.inr j)))
        let f : (Option (ιX ⊕ ιY) → Bool) → X ⊕ Y := fun h ↦ if h none then f1 h else f2 h
        have hf1_cont : Continuous f1 :=
          continuous_inl.comp (hfXc.comp (continuous_pi fun i ↦
            continuous_apply (some (Sum.inl i))))
        have hf2_cont : Continuous f2 :=
          continuous_inr.comp (hfYc.comp (continuous_pi fun j ↦
            continuous_apply (some (Sum.inr j))))
        have hf_cont : Continuous f := by
          rw [continuous_iff_continuousAt]
          intro h
          by_cases hn : h none = true
          · have hopen : IsOpen
                ((fun w : Option (ιX ⊕ ιY) → Bool ↦ w none) ⁻¹' ({true} : Set Bool)) :=
              (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply none)
            have hev : f =ᶠ[𝓝 h] f1 := by
              filter_upwards [hopen.mem_nhds hn] with w hw
              have hwt : w none = true := hw
              simp [f, hwt]
            exact hf1_cont.continuousAt.congr hev.symm
          · have hfalse : h none = false := Bool.eq_false_iff.2 hn
            have hopen : IsOpen
                ((fun w : Option (ιX ⊕ ιY) → Bool ↦ w none) ⁻¹' ({false} : Set Bool)) :=
              (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply none)
            have hev : f =ᶠ[𝓝 h] f2 := by
              filter_upwards [hopen.mem_nhds hfalse] with w hw
              have hwf : w none = false := hw
              simp [f, hwf]
            exact hf2_cont.continuousAt.congr hev.symm
        have hf_surj : Surjective f := by
          rintro (x | y)
          · obtain ⟨w, rfl⟩ := hfXs x
            refine ⟨fun k ↦ match k with
              | none => true
              | some (Sum.inl i) => w i
              | some (Sum.inr _) => false, ?_⟩
            simp [f, f1]
          · obtain ⟨w, rfl⟩ := hfYs y
            refine ⟨fun k ↦ match k with
              | none => false
              | some (Sum.inl _) => false
              | some (Sum.inr j) => w j, ?_⟩
            simp [f, f2]
        exact Or.inr ⟨Option (ιX ⊕ ιY), f, hf_cont, hf_surj⟩

private theorem eberleinCompactSpace_sum_iff_sameUniv :
    EberleinCompactSpace (X ⊕ Y) ↔ EberleinCompactSpace X ∧ EberleinCompactSpace Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨⟨hComp, hT2, Γ, e, he, hc0⟩⟩
    have : CompactSpace (X ⊕ Y) := hComp
    have : T2Space (X ⊕ Y) := hT2
    have hCompX : CompactSpace X :=
      ⟨hinl.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inl (Y := Y)).isClosed_range.isCompact)⟩
    have hCompY : CompactSpace Y :=
      ⟨hinr.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inr (X := X)).isClosed_range.isCompact)⟩
    exact ⟨⟨⟨hCompX, (IsEmbedding.inl (Y := Y)).t2Space, Γ, e ∘ Sum.inl,
        he.comp (IsEmbedding.inl (Y := Y)), fun x ε hε ↦ hc0 (Sum.inl x) ε hε⟩⟩,
      ⟨⟨hCompY, (IsEmbedding.inr (X := X)).t2Space, Γ, e ∘ Sum.inr,
        he.comp (IsEmbedding.inr (X := X)), fun y ε hε ↦ hc0 (Sum.inr y) ε hε⟩⟩⟩
  · rintro ⟨⟨⟨hCX, hT2X, ΓX, eX, heX, hc0X⟩⟩, ⟨⟨hCY, hT2Y, ΓY, eY, heY, hc0Y⟩⟩⟩
    have : CompactSpace X := hCX
    have : CompactSpace Y := hCY
    have : T2Space X := hT2X
    have : T2Space Y := hT2Y
    let e : (X ⊕ Y) → (Option (ΓX ⊕ ΓY) → ℝ) := fun z k ↦ match z, k with
      | Sum.inl _, none => 0
      | Sum.inl x, some (Sum.inl γ) => eX x γ
      | Sum.inl _, some (Sum.inr _) => 0
      | Sum.inr _, none => 1
      | Sum.inr _, some (Sum.inl _) => 0
      | Sum.inr y, some (Sum.inr γ) => eY y γ
    have he_cont : Continuous e := by
      refine continuous_pi fun k ↦ ?_
      cases k with
      | none =>
        refine continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
      | some k' =>
        cases k' with
        | inl γ =>
          refine continuous_sum_dom.2 ⟨(continuous_apply γ).comp heX.continuous, continuous_const⟩
        | inr γ =>
          refine continuous_sum_dom.2 ⟨continuous_const, (continuous_apply γ).comp heY.continuous⟩
    have he_inj : Injective e := by
      rintro (x₁ | y₁) (x₂ | y₂) h
      · congr 1
        refine heX.injective (funext fun γ ↦ ?_)
        exact congrFun h (some (Sum.inl γ))
      · have h01 : (0 : ℝ) = 1 := congrFun h none
        exact False.elim (zero_ne_one h01)
      · have h10 : (1 : ℝ) = 0 := congrFun h none
        exact False.elim (one_ne_zero h10)
      · congr 1
        refine heY.injective (funext fun γ ↦ ?_)
        exact congrFun h (some (Sum.inr γ))
    have hc0 : ∀ (z : X ⊕ Y) (ε : ℝ), 0 < ε → {k | ε ≤ |e z k|}.Finite := by
      rintro (x | y) ε hε
      · refine ((hc0X x ε hε).image (fun γ ↦ some (Sum.inl γ))).subset ?_
        rintro (k | k') hk
        · have : ε ≤ |(0 : ℝ)| := hk
          rw [abs_zero] at this
          exact False.elim (not_lt_of_ge this hε)
        · cases k' with
          | inl γ => exact ⟨γ, hk, rfl⟩
          | inr γ =>
            have : ε ≤ |(0 : ℝ)| := hk
            rw [abs_zero] at this
            exact False.elim (not_lt_of_ge this hε)
      · refine (((hc0Y y ε hε).image (fun γ ↦ some (Sum.inr γ))).insert none).subset ?_
        rintro (k | k') hk
        · exact mem_insert _ _
        · cases k' with
          | inl γ =>
            have : ε ≤ |(0 : ℝ)| := hk
            rw [abs_zero] at this
            exact False.elim (not_lt_of_ge this hε)
          | inr γ => exact mem_insert_of_mem _ ⟨γ, hk, rfl⟩
    exact ⟨⟨inferInstance, inferInstance, Option (ΓX ⊕ ΓY), e,
      (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

private theorem corsonCompactSpace_sum_iff_sameUniv :
    CorsonCompactSpace (X ⊕ Y) ↔ CorsonCompactSpace X ∧ CorsonCompactSpace Y := by
  have hinl := (IsEmbedding.inl (X := X) (Y := Y)).isInducing
  have hinr := (IsEmbedding.inr (X := X) (Y := Y)).isInducing
  constructor
  · intro ⟨⟨hComp, hT2, Γ, e, he, hsupp⟩⟩
    have : CompactSpace (X ⊕ Y) := hComp
    have : T2Space (X ⊕ Y) := hT2
    have hCompX : CompactSpace X :=
      ⟨hinl.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inl (Y := Y)).isClosed_range.isCompact)⟩
    have hCompY : CompactSpace Y :=
      ⟨hinr.isCompact_iff.2 (by
        simpa only [image_univ] using (IsClosedEmbedding.inr (X := X)).isClosed_range.isCompact)⟩
    exact ⟨⟨⟨hCompX, (IsEmbedding.inl (Y := Y)).t2Space, Γ, e ∘ Sum.inl,
        he.comp (IsEmbedding.inl (Y := Y)), fun x ↦ hsupp (Sum.inl x)⟩⟩,
      ⟨⟨hCompY, (IsEmbedding.inr (X := X)).t2Space, Γ, e ∘ Sum.inr,
        he.comp (IsEmbedding.inr (X := X)), fun y ↦ hsupp (Sum.inr y)⟩⟩⟩
  · rintro ⟨⟨⟨hCX, hT2X, ΓX, eX, heX, hsuppX⟩⟩, ⟨⟨hCY, hT2Y, ΓY, eY, heY, hsuppY⟩⟩⟩
    have : CompactSpace X := hCX
    have : CompactSpace Y := hCY
    have : T2Space X := hT2X
    have : T2Space Y := hT2Y
    let e : (X ⊕ Y) → (Option (ΓX ⊕ ΓY) → ℝ) := fun z k ↦ match z, k with
      | Sum.inl _, none => 0
      | Sum.inl x, some (Sum.inl γ) => eX x γ
      | Sum.inl _, some (Sum.inr _) => 0
      | Sum.inr _, none => 1
      | Sum.inr _, some (Sum.inl _) => 0
      | Sum.inr y, some (Sum.inr γ) => eY y γ
    have he_cont : Continuous e := by
      refine continuous_pi fun k ↦ ?_
      cases k with
      | none =>
        refine continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
      | some k' =>
        cases k' with
        | inl γ =>
          refine continuous_sum_dom.2 ⟨(continuous_apply γ).comp heX.continuous, continuous_const⟩
        | inr γ =>
          refine continuous_sum_dom.2 ⟨continuous_const, (continuous_apply γ).comp heY.continuous⟩
    have he_inj : Injective e := by
      rintro (x₁ | y₁) (x₂ | y₂) h
      · congr 1
        refine heX.injective (funext fun γ ↦ ?_)
        exact congrFun h (some (Sum.inl γ))
      · exact False.elim (zero_ne_one (congrFun h none))
      · exact False.elim (one_ne_zero (congrFun h none))
      · congr 1
        refine heY.injective (funext fun γ ↦ ?_)
        exact congrFun h (some (Sum.inr γ))
    have hsupp : ∀ z : X ⊕ Y, {k | e z k ≠ 0}.Countable := by
      rintro (x | y)
      · refine ((hsuppX x).image (fun γ ↦ some (Sum.inl γ))).mono ?_
        rintro (k | k') hk
        · exact False.elim (hk rfl)
        · cases k' with
          | inl γ => exact ⟨γ, hk, rfl⟩
          | inr γ => exact False.elim (hk rfl)
      · refine (((hsuppY y).image (fun γ ↦ some (Sum.inr γ))).insert none).mono ?_
        rintro (k | k') hk
        · exact mem_insert _ _
        · cases k' with
          | inl γ => exact False.elim (hk rfl)
          | inr γ => exact mem_insert_of_mem _ ⟨γ, hk, rfl⟩
    exact ⟨⟨inferInstance, inferInstance, Option (ΓX ⊕ ΓY), e,
      (he_cont.isClosedEmbedding he_inj).isEmbedding, hsupp⟩⟩

/-! ### Product (`X × Y`) transfer theorems -/

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem cardinalityAtMostContinuum_prod_sameUniv (hX : #X ≤ 𝔠) (hY : #Y ≤ 𝔠) :
    #(X × Y) ≤ 𝔠 := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hX hY).trans (by
    rw [Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)])

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem cardinalityAtMostContinuum_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    #(X × Y) ≤ 𝔠 ↔ #X ≤ 𝔠 ∧ #Y ≤ 𝔠 := by
  refine ⟨fun h ↦ ?_, fun ⟨hX, hY⟩ ↦ cardinalityAtMostContinuum_prod_sameUniv hX hY⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact ⟨(Cardinal.mk_le_of_injective (f := fun x : X ↦ (x, y₀)) fun _ _ h ↦
      (Prod.mk.inj h).1).trans h,
    (Cardinal.mk_le_of_injective (f := fun y : Y ↦ (x₀, y)) fun _ _ h ↦
      (Prod.mk.inj h).2).trans h⟩

private theorem weightAtMostContinuum_prod_sameUniv [WeightAtMostContinuum X]
    [WeightAtMostContinuum Y] :
    WeightAtMostContinuum (X × Y) := by
  obtain ⟨BX, hBX, hBXc⟩ := WeightAtMostContinuum.out (X := X)
  obtain ⟨BY, hBY, hBYc⟩ := WeightAtMostContinuum.out (X := Y)
  refine ⟨⟨image2 (· ×ˢ ·) BX BY, hBX.prod hBY, ?_⟩⟩
  have hle : #(image2 (· ×ˢ ·) BX BY) ≤ #(↑BX × ↑BY) := by
    have hsurj : Surjective (fun p : ↑BX × ↑BY ↦
        (⟨p.fst.val ×ˢ p.snd.val, ⟨p.fst.val, p.fst.property, p.snd.val, p.snd.property, rfl⟩⟩ :
          image2 (· ×ˢ ·) BX BY)) := by
      rintro ⟨_, U, hU, V, hV, rfl⟩
      exact ⟨⟨⟨U, hU⟩, ⟨V, hV⟩⟩, rfl⟩
    exact Cardinal.mk_le_of_surjective hsurj
  calc
    #(image2 (· ×ˢ ·) BX BY) ≤ #(↑BX × ↑BY) := hle
    _ = #BX * #BY := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' hBXc hBYc
    _ = 𝔠 := Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_continuum)

private theorem weightAtMostContinuum_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    WeightAtMostContinuum (X × Y) ↔ WeightAtMostContinuum X ∧ WeightAtMostContinuum Y := by
  refine ⟨fun ⟨⟨B, hB, hBc⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ weightAtMostContinuum_prod_sameUniv⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h1 : IsEmbedding (fun x : X ↦ (x, y₀)) := isEmbedding_prodMkLeft y₀
  have h2 : IsEmbedding (fun y : Y ↦ (x₀, y)) := isEmbedding_prodMkRight x₀
  refine ⟨⟨⟨(fun U ↦ (fun x : X ↦ (x, y₀)) ⁻¹' U) '' B,
      isTopologicalBasis_preimage_inducing h1.isInducing hB,
      Cardinal.mk_image_le.trans hBc⟩⟩,
    ⟨⟨(fun U ↦ (fun y : Y ↦ (x₀, y)) ⁻¹' U) '' B,
      isTopologicalBasis_preimage_inducing h2.isInducing hB,
      Cardinal.mk_image_le.trans hBc⟩⟩⟩

private theorem dyadicSpace_prod_sameUniv [DyadicSpace X] [DyadicSpace Y] :
    DyadicSpace (X × Y) := by
  obtain ⟨hCX, hT2X, hDX⟩ := DyadicSpace.out (X := X)
  obtain ⟨hCY, hT2Y, hDY⟩ := DyadicSpace.out (X := Y)
  have : CompactSpace X := hCX
  have : CompactSpace Y := hCY
  have : T2Space X := hT2X
  have : T2Space Y := hT2Y
  refine ⟨⟨inferInstance, inferInstance, ?_⟩⟩
  rcases hDX with hempX | ⟨ιX, fX, hfXc, hfXs⟩
  · exact Or.inl ⟨fun p ↦ hempX.false p.fst⟩
  · rcases hDY with hempY | ⟨ιY, fY, hfYc, hfYs⟩
    · exact Or.inl ⟨fun p ↦ hempY.false p.snd⟩
    · let f : ((ιX ⊕ ιY) → Bool) → X × Y := fun h ↦
        (fX (fun i ↦ h (Sum.inl i)), fY (fun j ↦ h (Sum.inr j)))
      have hf_cont : Continuous f :=
        (hfXc.comp (continuous_pi fun i ↦ continuous_apply (Sum.inl i))).prodMk
          (hfYc.comp (continuous_pi fun j ↦ continuous_apply (Sum.inr j)))
      have hf_surj : Surjective f := fun ⟨x, y⟩ ↦ by
        obtain ⟨u, rfl⟩ := hfXs x
        obtain ⟨v, rfl⟩ := hfYs y
        exact ⟨Sum.elim u v, rfl⟩
      exact Or.inr ⟨ιX ⊕ ιY, f, hf_cont, hf_surj⟩

private theorem dyadicSpace_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    DyadicSpace (X × Y) ↔ DyadicSpace X ∧ DyadicSpace Y := by
  refine ⟨fun ⟨⟨hComp, hT2, hdyad⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ dyadicSpace_prod_sameUniv⟩
  have : CompactSpace (X × Y) := hComp
  have : T2Space (X × Y) := hT2
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hCX : CompactSpace X := ⟨by
    have heq : (Prod.fst '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, y₀), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_fst⟩
  have hCY : CompactSpace Y := ⟨by
    have heq : (Prod.snd '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x₀, y), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_snd⟩
  have hT2X : T2Space X := (isEmbedding_prodMkLeft y₀).t2Space
  have hT2Y : T2Space Y := (isEmbedding_prodMkRight x₀).t2Space
  rcases hdyad with hemp | ⟨ι, f, hf_cont, hf_surj⟩
  · exact False.elim (hemp.false (x₀, y₀))
  · exact ⟨⟨⟨hCX, hT2X, Or.inr ⟨ι, Prod.fst ∘ f, continuous_fst.comp hf_cont,
        Prod.fst_surjective.comp hf_surj⟩⟩⟩,
      ⟨⟨hCY, hT2Y, Or.inr ⟨ι, Prod.snd ∘ f, continuous_snd.comp hf_cont,
        Prod.snd_surjective.comp hf_surj⟩⟩⟩⟩

private theorem eberleinCompactSpace_prod_sameUniv [EberleinCompactSpace X]
    [EberleinCompactSpace Y] :
    EberleinCompactSpace (X × Y) := by
  obtain ⟨hCX, hT2X, ΓX, eX, heX, hc0X⟩ := EberleinCompactSpace.out (X := X)
  obtain ⟨hCY, hT2Y, ΓY, eY, heY, hc0Y⟩ := EberleinCompactSpace.out (X := Y)
  have : CompactSpace X := hCX
  have : CompactSpace Y := hCY
  have : T2Space X := hT2X
  have : T2Space Y := hT2Y
  let e : (X × Y) → ((ΓX ⊕ ΓY) → ℝ) := fun p k ↦ match k with
    | Sum.inl γ => eX p.fst γ
    | Sum.inr γ => eY p.snd γ
  have he_cont : Continuous e := by
    refine continuous_pi fun k ↦ ?_
    cases k with
    | inl γ => exact ((continuous_apply γ).comp heX.continuous).comp continuous_fst
    | inr γ => exact ((continuous_apply γ).comp heY.continuous).comp continuous_snd
  have he_inj : Injective e := fun p q h ↦ Prod.ext
    (heX.injective (funext fun γ ↦ congrFun h (Sum.inl γ)))
    (heY.injective (funext fun γ ↦ congrFun h (Sum.inr γ)))
  have hc0 : ∀ (p : X × Y) (ε : ℝ), 0 < ε → {k | ε ≤ |e p k|}.Finite := fun p ε hε ↦ by
    refine (((hc0X p.fst ε hε).image Sum.inl).union ((hc0Y p.snd ε hε).image Sum.inr)).subset ?_
    rintro (γ | γ) hγ
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨γ, hγ, rfl⟩
  exact ⟨⟨inferInstance, inferInstance, ΓX ⊕ ΓY, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hc0⟩⟩

private theorem eberleinCompactSpace_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    EberleinCompactSpace (X × Y) ↔ EberleinCompactSpace X ∧ EberleinCompactSpace Y := by
  refine ⟨fun ⟨⟨hComp, hT2, Γ, e, he, hc0⟩⟩ ↦ ?_,
    fun ⟨_, _⟩ ↦ eberleinCompactSpace_prod_sameUniv⟩
  have : CompactSpace (X × Y) := hComp
  have : T2Space (X × Y) := hT2
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h1 : IsEmbedding (fun x : X ↦ (x, y₀)) := isEmbedding_prodMkLeft y₀
  have h2 : IsEmbedding (fun y : Y ↦ (x₀, y)) := isEmbedding_prodMkRight x₀
  have hCX : CompactSpace X := ⟨by
    have heq : (Prod.fst '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, y₀), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_fst⟩
  have hCY : CompactSpace Y := ⟨by
    have heq : (Prod.snd '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x₀, y), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_snd⟩
  exact ⟨⟨⟨hCX, h1.t2Space, Γ, e ∘ fun x ↦ (x, y₀), he.comp h1, fun x ε hε ↦ hc0 (x, y₀) ε hε⟩⟩,
    ⟨⟨hCY, h2.t2Space, Γ, e ∘ fun y ↦ (x₀, y), he.comp h2, fun y ε hε ↦ hc0 (x₀, y) ε hε⟩⟩⟩

private theorem corsonCompactSpace_prod_sameUniv [CorsonCompactSpace X] [CorsonCompactSpace Y] :
    CorsonCompactSpace (X × Y) := by
  obtain ⟨hCX, hT2X, ΓX, eX, heX, hsuppX⟩ := CorsonCompactSpace.out (X := X)
  obtain ⟨hCY, hT2Y, ΓY, eY, heY, hsuppY⟩ := CorsonCompactSpace.out (X := Y)
  have : CompactSpace X := hCX
  have : CompactSpace Y := hCY
  have : T2Space X := hT2X
  have : T2Space Y := hT2Y
  let e : (X × Y) → ((ΓX ⊕ ΓY) → ℝ) := fun p k ↦ match k with
    | Sum.inl γ => eX p.fst γ
    | Sum.inr γ => eY p.snd γ
  have he_cont : Continuous e := by
    refine continuous_pi fun k ↦ ?_
    cases k with
    | inl γ => exact ((continuous_apply γ).comp heX.continuous).comp continuous_fst
    | inr γ => exact ((continuous_apply γ).comp heY.continuous).comp continuous_snd
  have he_inj : Injective e := fun p q h ↦ Prod.ext
    (heX.injective (funext fun γ ↦ congrFun h (Sum.inl γ)))
    (heY.injective (funext fun γ ↦ congrFun h (Sum.inr γ)))
  have hsupp : ∀ p : X × Y, {k | e p k ≠ 0}.Countable := fun p ↦ by
    refine (((hsuppX p.fst).image Sum.inl).union ((hsuppY p.snd).image Sum.inr)).mono ?_
    rintro (γ | γ) hγ
    · exact Or.inl ⟨γ, hγ, rfl⟩
    · exact Or.inr ⟨γ, hγ, rfl⟩
  exact ⟨⟨inferInstance, inferInstance, ΓX ⊕ ΓY, e,
    (he_cont.isClosedEmbedding he_inj).isEmbedding, hsupp⟩⟩

private theorem corsonCompactSpace_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    CorsonCompactSpace (X × Y) ↔ CorsonCompactSpace X ∧ CorsonCompactSpace Y := by
  refine ⟨fun ⟨⟨hComp, hT2, Γ, e, he, hsupp⟩⟩ ↦ ?_, fun ⟨_, _⟩ ↦ corsonCompactSpace_prod_sameUniv⟩
  have : CompactSpace (X × Y) := hComp
  have : T2Space (X × Y) := hT2
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have h1 : IsEmbedding (fun x : X ↦ (x, y₀)) := isEmbedding_prodMkLeft y₀
  have h2 : IsEmbedding (fun y : Y ↦ (x₀, y)) := isEmbedding_prodMkRight x₀
  have hCX : CompactSpace X := ⟨by
    have heq : (Prod.fst '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x, y₀), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_fst⟩
  have hCY : CompactSpace Y := ⟨by
    have heq : (Prod.snd '' (Set.univ : Set (X × Y))) = Set.univ := by
      ext y; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(x₀, y), trivial, rfl⟩⟩
    exact heq ▸ isCompact_univ.image continuous_snd⟩
  exact ⟨⟨⟨hCX, h1.t2Space, Γ, e ∘ fun x ↦ (x, y₀), he.comp h1, fun x ↦ hsupp (x, y₀)⟩⟩,
    ⟨⟨hCY, h2.t2Space, Γ, e ∘ fun y ↦ (x₀, y), he.comp h2, fun y ↦ hsupp (x₀, y)⟩⟩⟩

private theorem containsBetaNat_prod_left_sameUniv [Nonempty Y] [ContainsBetaNat X] :
    ContainsBetaNat (X × Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨e, he⟩ := ContainsBetaNat.out (X := X)
  exact ⟨⟨(fun x ↦ (x, y₀)) ∘ e, (isEmbedding_prodMkLeft y₀).comp he⟩⟩

private theorem containsBetaNat_prod_right_sameUniv [Nonempty X] [ContainsBetaNat Y] :
    ContainsBetaNat (X × Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨e, he⟩ := ContainsBetaNat.out (X := Y)
  exact ⟨⟨(fun y ↦ (x₀, y)) ∘ e, (isEmbedding_prodMkRight x₀).comp he⟩⟩

private theorem hasNontrivialConvergentSequence_prod_iff_sameUniv [Nonempty X] [Nonempty Y] :
    HasNontrivialConvergentSequence (X × Y) ↔
      HasNontrivialConvergentSequence X ∨ HasNontrivialConvergentSequence Y := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  constructor
  · intro ⟨⟨f, ⟨x, y⟩, hfinj, hftend⟩⟩
    have hf1 : Tendsto (fun n ↦ (f n).fst) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hftend
    have hf2 : Tendsto (fun n ↦ (f n).snd) atTop (𝓝 y) :=
      continuous_snd.continuousAt.tendsto.comp hftend
    by_cases hinf1 : (range (fun n ↦ (f n).fst)).Infinite
    · have hex : ∀ N : ℕ, ∃ m > N, ∀ k ≤ N, (f m).fst ≠ (f k).fst := by
        intro N
        let used : Set X := (fun k ↦ (f k).fst) '' Iic N
        have hused_fin : used.Finite := (finite_Iic N).image _
        obtain ⟨a, ⟨m, rfl⟩, ha_not⟩ := (hinf1.sdiff hused_fin).nonempty
        refine ⟨m, ?_, fun k hk heq ↦ ha_not ⟨k, hk, heq.symm⟩⟩
        by_contra hle
        exact ha_not ⟨m, not_lt.1 hle, rfl⟩
      choose next hnext_gt hnext_ne using hex
      let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
      refine Or.inl ⟨⟨fun n ↦ (f (φ n)).fst, x, ?_, hf1.comp hφ_mono.tendsto_atTop⟩⟩
      intro m n hmn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have hle : φ m ≤ φ (m + k) := hφ_mono.monotone (Nat.le_add_right m k)
        exact False.elim (hnext_ne (φ (m + k)) (φ m) hle hmn.symm)
      · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have hle : φ n ≤ φ (n + k) := hφ_mono.monotone (Nat.le_add_right n k)
        exact False.elim (hnext_ne (φ (n + k)) (φ n) hle hmn)
    · have hfin1 : (range (fun n ↦ (f n).fst)).Finite := not_infinite.1 hinf1
      have : Finite (range (fun n ↦ (f n).fst)) := hfin1.to_subtype
      obtain ⟨a, hfib_inf⟩ := Finite.exists_infinite_fiber (f := fun n ↦
        (⟨(f n).fst, ⟨n, rfl⟩⟩ : range (fun n ↦ (f n).fst)))
      let S : Set ℕ := {n | (f n).fst = a.val}
      have hSinf : S.Infinite := by
        refine (Set.infinite_coe_iff.1 hfib_inf).mono ?_
        intro n hn
        exact congrArg Subtype.val hn
      let φ : ℕ → ℕ := Nat.nth (· ∈ S)
      have hφ_mono : StrictMono φ := Nat.nth_strictMono hSinf
      have hφ_mem : ∀ n, (f (φ n)).fst = a.val := fun n ↦ Nat.nth_mem_of_infinite hSinf n
      refine Or.inr ⟨⟨fun n ↦ (f (φ n)).snd, y, ?_, hf2.comp hφ_mono.tendsto_atTop⟩⟩
      intro m n hmn
      have hprod : f (φ m) = f (φ n) := Prod.ext ((hφ_mem m).trans (hφ_mem n).symm) hmn
      exact hφ_mono.injective (hfinj hprod)
  · rintro (⟨⟨f, x, hfinj, hftend⟩⟩ | ⟨⟨g, y, hginj, hgtend⟩⟩)
    · refine ⟨⟨fun n ↦ (f n, y₀), (x, y₀), fun m n h ↦ hfinj (Prod.mk.inj h).1,
        hftend.prodMk_nhds tendsto_const_nhds⟩⟩
    · refine ⟨⟨fun n ↦ (x₀, g n), (x₀, y), fun m n h ↦ hginj (Prod.mk.inj h).2,
        tendsto_const_nhds.prodMk_nhds hgtend⟩⟩

/-! ### Universe-polymorphic wrappers for disjoint sums and products -/

section CrossUniverse

variable {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]

private def uliftSumHomeomorph : (ULift.{v} A ⊕ ULift.{u} B) ≃ₜ (A ⊕ B) :=
  Homeomorph.sumCongr Homeomorph.ulift Homeomorph.ulift

private def uliftProdHomeomorph : (ULift.{v} A × ULift.{u} B) ≃ₜ (A × B) :=
  Homeomorph.prodCongr Homeomorph.ulift Homeomorph.ulift

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- `#(A ⊕ B) ≤ 𝔠 ↔ #A ≤ 𝔠 ∧ #B ≤ 𝔠`. -/
theorem cardinalityAtMostContinuum_sum_iff :
    #(A ⊕ B) ≤ 𝔠 ↔ #A ≤ 𝔠 ∧ #B ≤ 𝔠 := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  rw [← cardinalityAtMostContinuum_iff (uliftSumHomeomorph (A := A) (B := B)),
    cardinalityAtMostContinuum_sum_iff_sameUniv,
    cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := A)),
    cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := B))]

/-- Weight at most `𝔠` is preserved and reflected by disjoint sums. -/
theorem weightAtMostContinuum_sum_iff :
    WeightAtMostContinuum (A ⊕ B) ↔ WeightAtMostContinuum A ∧ WeightAtMostContinuum B := by
  rw [← Homeomorph.weightAtMostContinuum_iff (uliftSumHomeomorph (A := A) (B := B)),
    weightAtMostContinuum_sum_iff_sameUniv,
    Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := A)),
    Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := B))]

/-- Countable tightness is preserved and reflected by disjoint sums. -/
theorem countablyTightSpace_sum_iff :
    CountablyTightSpace (A ⊕ B) ↔ CountablyTightSpace A ∧ CountablyTightSpace B := by
  rw [← Homeomorph.countablyTightSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    countablyTightSpace_sum_iff_sameUniv,
    Homeomorph.countablyTightSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.countablyTightSpace_iff (Homeomorph.ulift (X := B))]

/-- Radiality is preserved and reflected by disjoint sums. -/
theorem radialSpace_sum_iff :
    RadialSpace (A ⊕ B) ↔ RadialSpace A ∧ RadialSpace B := by
  rw [← Homeomorph.radialSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    radialSpace_sum_iff_sameUniv,
    Homeomorph.radialSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.radialSpace_iff (Homeomorph.ulift (X := B))]

/-- A disjoint sum has a nontrivial convergent sequence iff at least one summand does. -/
theorem hasNontrivialConvergentSequence_sum_iff :
    HasNontrivialConvergentSequence (A ⊕ B) ↔
      HasNontrivialConvergentSequence A ∨ HasNontrivialConvergentSequence B := by
  rw [← Homeomorph.hasNontrivialConvergentSequence_iff (uliftSumHomeomorph (A := A) (B := B)),
    hasNontrivialConvergentSequence_sum_iff_sameUniv,
    Homeomorph.hasNontrivialConvergentSequence_iff (Homeomorph.ulift (X := A)),
    Homeomorph.hasNontrivialConvergentSequence_iff (Homeomorph.ulift (X := B))]

/-- A disjoint sum contains a copy of `βℕ` iff at least one summand does. -/
theorem containsBetaNat_sum_iff :
    ContainsBetaNat (A ⊕ B) ↔ ContainsBetaNat A ∨ ContainsBetaNat B := by
  rw [← Homeomorph.containsBetaNat_iff (uliftSumHomeomorph (A := A) (B := B)),
    containsBetaNat_sum_iff_sameUniv,
    Homeomorph.containsBetaNat_iff (Homeomorph.ulift (X := A)),
    Homeomorph.containsBetaNat_iff (Homeomorph.ulift (X := B))]

/-- Hereditary paracompactness is preserved and reflected by disjoint sums. -/
theorem hereditarilyParacompactSpace_sum_iff :
    HereditarilyParacompactSpace (A ⊕ B) ↔
      HereditarilyParacompactSpace A ∧ HereditarilyParacompactSpace B := by
  rw [← Homeomorph.hereditarilyParacompactSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    hereditarilyParacompactSpace_sum_iff_sameUniv,
    Homeomorph.hereditarilyParacompactSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.hereditarilyParacompactSpace_iff (Homeomorph.ulift (X := B))]

/-- Hereditary separability is preserved and reflected by disjoint sums. -/
theorem hereditarilySeparableSpace_sum_iff :
    HereditarilySeparableSpace (A ⊕ B) ↔
      HereditarilySeparableSpace A ∧ HereditarilySeparableSpace B := by
  rw [← Homeomorph.hereditarilySeparableSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    hereditarilySeparableSpace_sum_iff_sameUniv,
    Homeomorph.hereditarilySeparableSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.hereditarilySeparableSpace_iff (Homeomorph.ulift (X := B))]

/-- Being an F-space is preserved and reflected by disjoint sums. -/
theorem fSpace_sum_iff :
    FSpace (A ⊕ B) ↔ FSpace A ∧ FSpace B := by
  rw [← Homeomorph.fSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    fSpace_sum_iff_sameUniv,
    Homeomorph.fSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.fSpace_iff (Homeomorph.ulift (X := B))]

/-- Dyadicity is preserved and reflected by disjoint sums. -/
theorem dyadicSpace_sum_iff :
    DyadicSpace (A ⊕ B) ↔ DyadicSpace A ∧ DyadicSpace B := by
  rw [← Homeomorph.dyadicSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    dyadicSpace_sum_iff_sameUniv,
    Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := B))]

/-- Eberlein compactness is preserved and reflected by disjoint sums. -/
theorem eberleinCompactSpace_sum_iff :
    EberleinCompactSpace (A ⊕ B) ↔ EberleinCompactSpace A ∧ EberleinCompactSpace B := by
  rw [← Homeomorph.eberleinCompactSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    eberleinCompactSpace_sum_iff_sameUniv,
    Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := B))]

/-- Corson compactness is preserved and reflected by disjoint sums. -/
theorem corsonCompactSpace_sum_iff :
    CorsonCompactSpace (A ⊕ B) ↔ CorsonCompactSpace A ∧ CorsonCompactSpace B := by
  rw [← Homeomorph.corsonCompactSpace_iff (uliftSumHomeomorph (A := A) (B := B)),
    corsonCompactSpace_sum_iff_sameUniv,
    Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := B))]

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- The product of two spaces of cardinality at most `𝔠` has cardinality at most `𝔠`. -/
theorem cardinalityAtMostContinuum_prod (hA : #A ≤ 𝔠) (hB : #B ≤ 𝔠) :
    #(A × B) ≤ 𝔠 := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  rw [← cardinalityAtMostContinuum_iff (uliftProdHomeomorph (A := A) (B := B))]
  exact cardinalityAtMostContinuum_prod_sameUniv
    ((cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := A))).2 hA)
    ((cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := B))).2 hB)

omit [TopologicalSpace A] [TopologicalSpace B] in
/-- For nonempty spaces, `#(A × B) ≤ 𝔠 ↔ #A ≤ 𝔠 ∧ #B ≤ 𝔠`. -/
theorem cardinalityAtMostContinuum_prod_iff [Nonempty A] [Nonempty B] :
    #(A × B) ≤ 𝔠 ↔ #A ≤ 𝔠 ∧ #B ≤ 𝔠 := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  rw [← cardinalityAtMostContinuum_iff (uliftProdHomeomorph (A := A) (B := B)),
    cardinalityAtMostContinuum_prod_iff_sameUniv,
    cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := A)),
    cardinalityAtMostContinuum_iff (Homeomorph.ulift (X := B))]

/-- The product of two spaces of weight at most `𝔠` has weight at most `𝔠`. -/
theorem weightAtMostContinuum_prod [WeightAtMostContinuum A] [WeightAtMostContinuum B] :
    WeightAtMostContinuum (A × B) := by
  have : WeightAtMostContinuum (ULift.{v} A) :=
    (Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := A))).2 inferInstance
  have : WeightAtMostContinuum (ULift.{u} B) :=
    (Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := B))).2 inferInstance
  exact (Homeomorph.weightAtMostContinuum_iff (uliftProdHomeomorph (A := A) (B := B))).1
    weightAtMostContinuum_prod_sameUniv

/-- For nonempty spaces, `WeightAtMostContinuum (A × B) ↔ WeightAtMostContinuum A ∧
WeightAtMostContinuum B`. -/
theorem weightAtMostContinuum_prod_iff [Nonempty A] [Nonempty B] :
    WeightAtMostContinuum (A × B) ↔ WeightAtMostContinuum A ∧ WeightAtMostContinuum B := by
  rw [← Homeomorph.weightAtMostContinuum_iff (uliftProdHomeomorph (A := A) (B := B)),
    weightAtMostContinuum_prod_iff_sameUniv,
    Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := A)),
    Homeomorph.weightAtMostContinuum_iff (Homeomorph.ulift (X := B))]

/-- The product of two dyadic spaces is dyadic. -/
theorem dyadicSpace_prod [DyadicSpace A] [DyadicSpace B] : DyadicSpace (A × B) := by
  have : DyadicSpace (ULift.{v} A) :=
    (Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := A))).2 inferInstance
  have : DyadicSpace (ULift.{u} B) :=
    (Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := B))).2 inferInstance
  exact (Homeomorph.dyadicSpace_iff (uliftProdHomeomorph (A := A) (B := B))).1
    dyadicSpace_prod_sameUniv

/-- For nonempty spaces, `DyadicSpace (A × B) ↔ DyadicSpace A ∧ DyadicSpace B`. -/
theorem dyadicSpace_prod_iff [Nonempty A] [Nonempty B] :
    DyadicSpace (A × B) ↔ DyadicSpace A ∧ DyadicSpace B := by
  rw [← Homeomorph.dyadicSpace_iff (uliftProdHomeomorph (A := A) (B := B)),
    dyadicSpace_prod_iff_sameUniv,
    Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.dyadicSpace_iff (Homeomorph.ulift (X := B))]

/-- The product of two Eberlein compacta is Eberlein compact. -/
theorem eberleinCompactSpace_prod [EberleinCompactSpace A] [EberleinCompactSpace B] :
    EberleinCompactSpace (A × B) := by
  have : EberleinCompactSpace (ULift.{v} A) :=
    (Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := A))).2 inferInstance
  have : EberleinCompactSpace (ULift.{u} B) :=
    (Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := B))).2 inferInstance
  exact (Homeomorph.eberleinCompactSpace_iff (uliftProdHomeomorph (A := A) (B := B))).1
    eberleinCompactSpace_prod_sameUniv

/-- For nonempty spaces, `EberleinCompactSpace (A × B) ↔ EberleinCompactSpace A ∧
EberleinCompactSpace B`. -/
theorem eberleinCompactSpace_prod_iff [Nonempty A] [Nonempty B] :
    EberleinCompactSpace (A × B) ↔ EberleinCompactSpace A ∧ EberleinCompactSpace B := by
  rw [← Homeomorph.eberleinCompactSpace_iff (uliftProdHomeomorph (A := A) (B := B)),
    eberleinCompactSpace_prod_iff_sameUniv,
    Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.eberleinCompactSpace_iff (Homeomorph.ulift (X := B))]

/-- The product of two Corson compacta is Corson compact. -/
theorem corsonCompactSpace_prod [CorsonCompactSpace A] [CorsonCompactSpace B] :
    CorsonCompactSpace (A × B) := by
  have : CorsonCompactSpace (ULift.{v} A) :=
    (Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := A))).2 inferInstance
  have : CorsonCompactSpace (ULift.{u} B) :=
    (Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := B))).2 inferInstance
  exact (Homeomorph.corsonCompactSpace_iff (uliftProdHomeomorph (A := A) (B := B))).1
    corsonCompactSpace_prod_sameUniv

/-- For nonempty spaces, `CorsonCompactSpace (A × B) ↔ CorsonCompactSpace A ∧
CorsonCompactSpace B`. -/
theorem corsonCompactSpace_prod_iff [Nonempty A] [Nonempty B] :
    CorsonCompactSpace (A × B) ↔ CorsonCompactSpace A ∧ CorsonCompactSpace B := by
  rw [← Homeomorph.corsonCompactSpace_iff (uliftProdHomeomorph (A := A) (B := B)),
    corsonCompactSpace_prod_iff_sameUniv,
    Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := A)),
    Homeomorph.corsonCompactSpace_iff (Homeomorph.ulift (X := B))]

/-- If `A` contains `βℕ` and `B` is nonempty, then `A × B` contains `βℕ`. -/
theorem containsBetaNat_prod_left [Nonempty B] [ContainsBetaNat A] :
    ContainsBetaNat (A × B) := by
  have : ContainsBetaNat (ULift.{v} A) :=
    (Homeomorph.containsBetaNat_iff (Homeomorph.ulift (X := A))).2 inferInstance
  exact (Homeomorph.containsBetaNat_iff (uliftProdHomeomorph (A := A) (B := B))).1
    containsBetaNat_prod_left_sameUniv

/-- If `B` contains `βℕ` and `A` is nonempty, then `A × B` contains `βℕ`. -/
theorem containsBetaNat_prod_right [Nonempty A] [ContainsBetaNat B] :
    ContainsBetaNat (A × B) := by
  have : ContainsBetaNat (ULift.{u} B) :=
    (Homeomorph.containsBetaNat_iff (Homeomorph.ulift (X := B))).2 inferInstance
  exact (Homeomorph.containsBetaNat_iff (uliftProdHomeomorph (A := A) (B := B))).1
    containsBetaNat_prod_right_sameUniv

/-- For nonempty spaces, `A × B` has a nontrivial convergent sequence iff `A` or `B` does. -/
theorem hasNontrivialConvergentSequence_prod_iff [Nonempty A] [Nonempty B] :
    HasNontrivialConvergentSequence (A × B) ↔
      HasNontrivialConvergentSequence A ∨ HasNontrivialConvergentSequence B := by
  rw [← Homeomorph.hasNontrivialConvergentSequence_iff (uliftProdHomeomorph (A := A) (B := B)),
    hasNontrivialConvergentSequence_prod_iff_sameUniv,
    Homeomorph.hasNontrivialConvergentSequence_iff (Homeomorph.ulift (X := A)),
    Homeomorph.hasNontrivialConvergentSequence_iff (Homeomorph.ulift (X := B))]

end CrossUniverse

end TopologyByExample.CompactHausdorff
