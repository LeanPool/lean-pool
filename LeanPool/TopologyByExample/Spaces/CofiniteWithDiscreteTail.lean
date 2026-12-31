/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Irreducible
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# The cofinite line with a discrete tail

The carrier is `ℝ ⊕ ℕ`. A set `U` is open if it is empty or `inl ⁻¹' U` has finite complement
in `ℝ`, with no restriction on the `ℕ` summand.

Equivalently, the closed sets are the whole space and the sets whose intersection with the `ℝ`
summand is finite. Every singleton is closed (so the space is T₁), the `ℕ` summand is a
countably infinite closed discrete subspace, and any two nonempty open sets meet in the `ℝ`
summand (so the space is hyperconnected).

Because every nonempty open set `U` meets `ℝ` in a cofinite set of cardinality `𝔠`, any two
distinct points of `U` can be joined by an injective map `γ : [0, 1] → U` sending `(0, 1)` into
the `ℝ` summand; every proper closed set meets `γ([0, 1])` in a finite set, so `γ` is continuous.
Thus every open set is arc connected, and the space is both arc connected and locally arc
connected. On the other hand, the countable open cover `U n = range inl ∪ {inr n}` admits no
point-finite open refinement, so the space is not countably metacompact.

## Main statements

* `TopologyByExample.CofiniteWithDiscreteTail`: the space `ℝ ⊕ ℕ` with the topology above.
* `TopologyByExample.CofiniteWithDiscreteTail.t1Space`: the space is T₁.
* `TopologyByExample.CofiniteWithDiscreteTail.preirreducibleSpace`: the space is hyperconnected.
* `TopologyByExample.CofiniteWithDiscreteTail.arcConnectedSpace`: the space is arc connected.
* `TopologyByExample.CofiniteWithDiscreteTail.locallyArcConnectedSpace`: the space is locally arc
  connected.
* `TopologyByExample.CofiniteWithDiscreteTail.not_biconnectedSpace`: the space is not biconnected.
* `TopologyByExample.CofiniteWithDiscreteTail.not_countablyMetacompactSpace`: the space is not
  countably metacompact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace unitInterval
open scoped Cardinal

namespace TopologyByExample

/-- The disjoint union `ℝ ⊕ ℕ` equipped with the cofinite topology on the real summand and no
restriction on the natural-number tail. -/
def CofiniteWithDiscreteTail : Type := ℝ ⊕ ℕ

namespace CofiniteWithDiscreteTail

/-- Inclusion of the real summand into `CofiniteWithDiscreteTail`. -/
def inl (r : ℝ) : CofiniteWithDiscreteTail := Sum.inl r

/-- Inclusion of the natural-number tail into `CofiniteWithDiscreteTail`. -/
def inr (n : ℕ) : CofiniteWithDiscreteTail := Sum.inr n

/-- The inclusion of the real summand is injective. -/
theorem inl_injective : Function.Injective inl := fun _ _ h ↦ Sum.inl.inj h

/-- The inclusion of the natural-number tail is injective. -/
theorem inr_injective : Function.Injective inr := fun _ _ h ↦ Sum.inr.inj h

/-- Points in the real summand and the natural-number tail are distinct. -/
theorem inl_ne_inr (r : ℝ) (n : ℕ) : inl r ≠ inr n := Sum.inl_ne_inr

/-- Every point lies in either the real summand or the natural-number tail. -/
theorem eq_inl_or_inr (x : CofiniteWithDiscreteTail) :
    (∃ r : ℝ, x = inl r) ∨ (∃ n : ℕ, x = inr n) := by
  cases x with
  | inl r => exact Or.inl ⟨r, rfl⟩
  | inr n => exact Or.inr ⟨n, rfl⟩

/-- The topology on `ℝ ⊕ ℕ` in which a nonempty set is open iff its intersection with `ℝ` is
cofinite. -/
instance : TopologicalSpace CofiniteWithDiscreteTail where
  IsOpen U := U = ∅ ∨ (univ \ (inl ⁻¹' U)).Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · exact Or.inl (empty_inter t)
    rcases ht with rfl | ht
    · exact Or.inl (inter_empty s)
    refine Or.inr ?_
    rw [preimage_inter, sdiff_inter]
    exact hs.union ht
  isOpen_sUnion S hS := by
    rcases (⋃₀ S).eq_empty_or_nonempty with h | ⟨x, s, hsS, hxs⟩
    · exact Or.inl h
    rcases hS s hsS with rfl | hs
    · exact absurd hxs (notMem_empty x)
    refine Or.inr (hs.subset ?_)
    exact sdiff_subset_sdiff_right (preimage_mono (subset_sUnion_of_mem hsS))

/-- A set in `CofiniteWithDiscreteTail` is open iff it is empty or its intersection with `ℝ` has
finite complement. -/
theorem isOpen_iff {U : Set CofiniteWithDiscreteTail} :
    IsOpen U ↔ U = ∅ ∨ (inl ⁻¹' U)ᶜ.Finite := by
  change (U = ∅ ∨ (univ \ (inl ⁻¹' U)).Finite) ↔ _
  rw [compl_eq_univ_sdiff]

/-- A set in `CofiniteWithDiscreteTail` is closed iff it is the whole space or its intersection
with `ℝ` is finite. -/
theorem isClosed_iff {F : Set CofiniteWithDiscreteTail} :
    IsClosed F ↔ F = univ ∨ (inl ⁻¹' F).Finite := by
  rw [← isOpen_compl_iff, isOpen_iff, compl_empty_iff, preimage_compl, compl_compl]

/-- The space is nonempty. -/
instance : Nonempty CofiniteWithDiscreteTail := ⟨inl 0⟩

/-- The space has at least two points. -/
instance : Nontrivial CofiniteWithDiscreteTail :=
  ⟨inl 0, inl 1, fun h ↦ zero_ne_one (inl_injective h)⟩

/-- Every singleton is closed because its intersection with `ℝ` has at most one point. -/
instance : T1Space CofiniteWithDiscreteTail where
  t1 x := isClosed_iff.2 (Or.inr ((subsingleton_singleton (a := x)).preimage inl_injective).finite)

/-- The space is T₁. -/
theorem t1Space : T1Space CofiniteWithDiscreteTail := inferInstance

/-- Any two nonempty open sets have cofinite intersections with `ℝ`, so they meet. -/
instance : PreirreducibleSpace CofiniteWithDiscreteTail where
  isPreirreducible_univ U V hU hV hU' hV' := by
    have hUf : (inl ⁻¹' U)ᶜ.Finite :=
      (isOpen_iff.1 hU).resolve_left (hU'.mono inter_subset_right).ne_empty
    have hVf : (inl ⁻¹' V)ᶜ.Finite :=
      (isOpen_iff.1 hV).resolve_left (hV'.mono inter_subset_right).ne_empty
    have hunion : ((inl ⁻¹' U)ᶜ ∪ (inl ⁻¹' V)ᶜ).Finite := hUf.union hVf
    obtain ⟨r, hr⟩ := hunion.exists_notMem
    simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not] at hr
    exact ⟨inl r, trivial, hr.1, hr.2⟩

/-- The space is hyperconnected. -/
theorem preirreducibleSpace : PreirreducibleSpace CofiniteWithDiscreteTail := inferInstance

/-- An injective map from `[0, 1]` sending `(0, 1)` into the real summand is continuous. -/
theorem continuous_of_injective_interior {γ : I → CofiniteWithDiscreteTail}
    (hγ : Function.Injective γ)
    (hint : ∀ t : I, t ≠ 0 → t ≠ 1 → ∃ r : ℝ, γ t = inl r) :
    Continuous γ := by
  refine continuous_iff_isClosed.2 fun F hF ↦ ?_
  rcases isClosed_iff.1 hF with rfl | hfin
  · simp
  have hsub : γ ⁻¹' F ⊆ ({0, 1} : Set I) ∪ γ ⁻¹' (inl '' (inl ⁻¹' F)) := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inl (Or.inl h0)
    by_cases h1 : t = 1
    · exact Or.inl (Or.inr h1)
    obtain ⟨r, hr⟩ := hint t h0 h1
    refine Or.inr ?_
    rw [mem_preimage, hr]
    exact ⟨r, by rwa [mem_preimage, ← hr], rfl⟩
  have hfin_pre : (γ ⁻¹' F).Finite := by
    refine ((toFinite ({0, 1} : Set I)).union ?_).subset hsub
    exact (hfin.image inl).preimage hγ.injOn
  exact hfin_pre.isClosed

/-- Every open subset of `CofiniteWithDiscreteTail` is arc connected in its subspace topology. -/
theorem arcConnectedSpace_of_isOpen {U : Set CofiniteWithDiscreteTail} (hU : IsOpen U) :
    ArcConnectedSpace U := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  have hU_ne : U.Nonempty := ⟨x.val, x.property⟩
  have hU_fin : (inl ⁻¹' U)ᶜ.Finite := (isOpen_iff.1 hU).resolve_left hU_ne.ne_empty
  set G : Set ℝ := (inl ⁻¹' U)ᶜ ∪ (inl ⁻¹' {x.val, y.val})
  have hG : G.Finite := hU_fin.union
    ((toFinite ({x.val, y.val} : Set CofiniteWithDiscreteTail)).preimage inl_injective.injOn)
  have hmk : #(Gᶜ : Set ℝ) = #ℝ :=
    Cardinal.mk_compl_of_infinite G
      (hG.mk_lt_aleph0.trans_le (Cardinal.aleph0_le_continuum.trans Cardinal.mk_real.ge))
  obtain ⟨e⟩ : Nonempty (I ↪ (Gᶜ : Set ℝ)) := by
    rw [← Cardinal.lift_mk_le', Cardinal.mk_unitInterval, Cardinal.lift_continuum, hmk,
      Cardinal.lift_uzero]
    exact Cardinal.mk_real.ge
  have he (t : I) :
      inl (e t : ℝ) ∈ U ∧ inl (e t : ℝ) ≠ x.val ∧ inl (e t : ℝ) ≠ y.val := by
    have ht := (e t).property
    simp only [G, mem_compl_iff, mem_union, mem_preimage, mem_insert_iff, mem_singleton_iff,
      not_or, not_not] at ht
    exact ⟨ht.1, ht.2.1, ht.2.2⟩
  let g : I → CofiniteWithDiscreteTail :=
    fun t ↦ if t = 0 then x.val else if t = 1 then y.val else inl (e t : ℝ)
  have hxy_val : x.val ≠ y.val := fun h ↦ hxy (Subtype.ext h)
  have hg_inj : Function.Injective g := by
    intro s t hst
    by_cases hs0 : s = 0 <;> by_cases hs1 : s = 1 <;>
      by_cases ht0 : t = 0 <;> by_cases ht1 : t = 1
    all_goals simp only [g, hs0, hs1, ht0, ht1, one_ne_zero, ↓reduceIte] at hst
    all_goals first
      | exact hs0.trans ht0.symm
      | exact hs1.trans ht1.symm
      | exact absurd hst hxy_val
      | exact absurd hst.symm hxy_val
      | exact absurd hst.symm (he t).2.1
      | exact absurd hst.symm (he t).2.2
      | exact absurd hst (he s).2.1
      | exact absurd hst (he s).2.2
      | exact e.injective (Subtype.ext (inl_injective hst))
  have hg_cont : Continuous g := by
    refine continuous_of_injective_interior hg_inj fun t h0 h1 ↦ ?_
    exact ⟨(e t : ℝ), by simp [g, h0, h1]⟩
  have hg_mem (t : I) : g t ∈ U := by
    by_cases h0 : t = 0
    · simp [g, h0]
    by_cases h1 : t = 1
    · simp [g, h1]
    simpa [g, h0, h1] using (he t).1
  let f : I → U := fun t ↦ ⟨g t, hg_mem t⟩
  have hf_cont : Continuous f := hg_cont.subtype_mk hg_mem
  have hf_inj : Function.Injective f := fun s t h ↦ hg_inj (congrArg Subtype.val h)
  refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, hf_inj⟩
  · exact Subtype.ext (by simp [f, g])
  · exact Subtype.ext (by simp [f, g])

/-- The space is arc connected. -/
instance : ArcConnectedSpace CofiniteWithDiscreteTail :=
  (Homeomorph.arcConnectedSpace_iff (Homeomorph.Set.univ CofiniteWithDiscreteTail)).1
    (arcConnectedSpace_of_isOpen isOpen_univ)

/-- The space is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace CofiniteWithDiscreteTail := inferInstance

/-- Every open set is arc connected, so the space is locally arc connected. -/
instance : LocallyArcConnectedSpace CofiniteWithDiscreteTail where
  exists_open _ U hU hx := ⟨U, hU, hx, Subset.rfl, arcConnectedSpace_of_isOpen hU⟩

/-- The space is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace CofiniteWithDiscreteTail :=
  inferInstance

/-- The space is not biconnected, because it is arc connected and has at least two points. -/
theorem not_biconnectedSpace : ¬BiconnectedSpace CofiniteWithDiscreteTail := by
  intro _
  have : Subsingleton CofiniteWithDiscreteTail :=
    BiconnectedSpace.subsingleton_of_arcConnectedSpace
  exact not_subsingleton CofiniteWithDiscreteTail inferInstance

/-- The countable open cover `U n = range inl ∪ {inr n}` has no point-finite open refinement, so
the space is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace CofiniteWithDiscreteTail := by
  intro hcm
  let U : ℕ → Set CofiniteWithDiscreteTail := fun n ↦ range inl ∪ {inr n}
  have hUo (n : ℕ) : IsOpen (U n) := by
    refine isOpen_iff.2 (Or.inr ?_)
    have hpre : inl ⁻¹' U n = univ := by
      ext r
      simp [U]
    rw [hpre, compl_univ]
    exact finite_empty
  have hUcov : ⋃₀ range U = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases eq_inl_or_inr x with ⟨r, rfl⟩ | ⟨n, rfl⟩
    · exact mem_sUnion.2 ⟨U 0, mem_range_self 0, Or.inl (mem_range_self r)⟩
    · exact mem_sUnion.2 ⟨U n, mem_range_self n, Or.inr (mem_singleton _)⟩
  obtain ⟨V, hVo, hVcov, hVf, hVU⟩ :=
    hcm.pointFinite_refinement (range U) (countable_range U) (forall_mem_range.2 hUo) hUcov
  have hv_ex (n : ℕ) : ∃ v : V, inr n ∈ (v : Set CofiniteWithDiscreteTail) := by
    obtain ⟨w, hwV, hnw⟩ := mem_sUnion.1 (hVcov.symm ▸ mem_univ (inr n))
    exact ⟨⟨w, hwV⟩, hnw⟩
  choose v hv using hv_ex
  have hv_sub (n : ℕ) : (v n : Set CofiniteWithDiscreteTail) ⊆ U n := by
    obtain ⟨_, ⟨m, rfl⟩, hsub⟩ := hVU (v n).val (v n).property
    have hmem : inr n ∈ U m := hsub (hv n)
    rcases hmem with ⟨r, hr⟩ | heq
    · exact absurd hr (inl_ne_inr r n)
    · have hnm : n = m := inr_injective (mem_singleton_iff.1 heq)
      exact hnm ▸ hsub
  have hv_inj : Function.Injective v := by
    intro m n hmn
    have hmem : inr m ∈ U n := hv_sub n (hmn ▸ hv m)
    rcases hmem with ⟨r, hr⟩ | heq
    · exact absurd hr (inl_ne_inr r m)
    · exact inr_injective (mem_singleton_iff.1 heq)
  have hv_fin (n : ℕ) : (inl ⁻¹' (v n : Set CofiniteWithDiscreteTail))ᶜ.Finite :=
    (isOpen_iff.1 (hVo (v n).val (v n).property)).resolve_left
      (Set.Nonempty.ne_empty ⟨inr n, hv n⟩)
  let B : Set ℝ := ⋃ n : ℕ, (inl ⁻¹' (v n : Set CofiniteWithDiscreteTail))ᶜ
  have hB_count : B.Countable := countable_iUnion fun n ↦ (hv_fin n).countable
  have hB_ne : B ≠ univ := fun h ↦ not_countable_univ (h ▸ hB_count)
  obtain ⟨r, hr⟩ := (ne_univ_iff_exists_notMem B).1 hB_ne
  have hr_all (n : ℕ) : inl r ∈ (v n : Set CofiniteWithDiscreteTail) := by
    have : r ∉ (inl ⁻¹' (v n : Set CofiniteWithDiscreteTail))ᶜ :=
      fun h ↦ hr (mem_iUnion.2 ⟨n, h⟩)
    simpa only [mem_compl_iff, mem_preimage, not_not] using this
  have hinf : (range v).Infinite := infinite_range_of_injective hv_inj
  have hsub : range v ⊆ {w : V | inl r ∈ (w : Set CofiniteWithDiscreteTail)} := by
    rintro _ ⟨n, rfl⟩
    exact hr_all n
  exact hinf ((hVf (inl r)).subset hsub)

end CofiniteWithDiscreteTail

end TopologyByExample
