/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.ParacompactScattered
public import LeanPool.TopologyByExample.Theorems.ScatteredMetricGDelta

/-!
# Strong connectedness of normal, paracompact, connected, scattered spaces

We prove in ZFC that every normal, paracompact, scattered space is ultranormal (every pair of
disjoint closed subsets is separated by a clopen set). Consequently, every normal, paracompact,
connected, scattered space is strongly connected.

The proof proceeds by transfinite induction on the Cantor–Bendixson height `α` of the space.
For a space `Y` with `iteratedDerivedSet univ α = ∅`, covering `Y` by neighbourhoods isolating
each point at its Cantor–Bendixson stage and taking a locally finite open refinement yields, at
every point `x ∈ Y`, an open neighbourhood `N` whose closure `K = closure N` either has strictly
smaller Cantor–Bendixson height (when `α` is a limit ordinal) or meets the top derived set
`iteratedDerivedSet univ β` in only finitely many points (when `α = β + 1`). In the successor
case, Urysohn's lemma separates any two disjoint closed subsets of `K` by a continuous function
`g : C(K, ℝ)`, a closed subinterval `[r₀, r₃] ⊆ (0, 1)` avoids the finite image of the top
derived set, the induction hypothesis yields a clopen separator in `g ⁻¹' [r₀, r₃]`, and gluing
this with `g ⁻¹' (-∞, r₀)` produces a clopen separator in `K`. Finally, the locally finite closed
sum theorem for clopen separation (`exists_isClopen_separator_of_locallyFinite_closed_cover`)
assembles the local clopen separations into ultranormality of `Y`.

## Main statements

* `TopologyByExample.exists_isClopen_separator_of_normalSpace_of_paracompactSpace_of_scatteredSpace`
* `TopologyByExample.stronglyConnectedSpace_of_normalSpace_of_paracompactSpace_of_scatteredSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u

section Helpers

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every pair of disjoint closed subsets of `X` is separated by a clopen set. -/
private def IsUltranormalP30 (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ {A B : Set X}, IsClosed A → IsClosed B → Disjoint A B →
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B

private theorem isUltranormalP30_of_isClosedEmbedding {e : X → Y} (he : IsClosedEmbedding e)
    (hY : IsUltranormalP30 Y) : IsUltranormalP30 X := by
  intro A B hA hB hAB
  obtain ⟨U, hUclop, hAU, hUB⟩ := hY (he.isClosedMap A hA) (he.isClosedMap B hB)
    (Set.disjoint_image_of_injective he.injective hAB)
  refine ⟨e ⁻¹' U, hUclop.preimage he.continuous, fun x hx ↦ hAU ⟨x, hx, rfl⟩, ?_⟩
  exact disjoint_left.mpr fun x hxU hxB ↦ disjoint_left.mp hUB hxU ⟨x, hxB, rfl⟩

/-- A closed subspace of a normal space is normal. -/
private theorem normalSpace_of_isClosedP30 {C : Set X} [NormalSpace X] (hC : IsClosed C) :
    NormalSpace C := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  have hs' : IsClosed (Subtype.val '' s) := hC.isClosedEmbedding_subtypeVal.isClosedMap _ hs
  have ht' : IsClosed (Subtype.val '' t) := hC.isClosedEmbedding_subtypeVal.isClosedMap _ ht
  have hdisj : Disjoint (Subtype.val '' s) (Subtype.val '' t) :=
    Set.disjoint_image_of_injective Subtype.val_injective hst
  obtain ⟨U, V, hUo, hVo, hsU, htV, hUV⟩ := normal_separation hs' ht' hdisj
  refine ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hUo.preimage continuous_subtype_val,
    hVo.preimage continuous_subtype_val, fun a ha ↦ hsU ⟨a, ha, rfl⟩,
    fun b hb ↦ htV ⟨b, hb, rfl⟩, hUV.preimage Subtype.val⟩

/-- Transfinite derived sets of a subspace map into the corresponding derived sets of the ambient
space. -/
private theorem image_iteratedDerivedSet_subtype_subset (C : Set X) (α : Ordinal.{u}) :
    Subtype.val '' iteratedDerivedSet (univ : Set C) α ⊆ iteratedDerivedSet (univ : Set X) α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    simp
  | add_one β ih =>
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_succ] at hx ⊢
    obtain ⟨hacc, hmem⟩ := hx
    refine ⟨?_, ih ⟨x, hmem, rfl⟩⟩
    rw [mem_derivedSet, accPt_iff_nhds]
    intro U hU
    have hpre : Subtype.val ⁻¹' U ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨y, ⟨hyU, hyD⟩, hyx⟩ := (accPt_iff_nhds.mp hacc) (Subtype.val ⁻¹' U) hpre
    exact ⟨y.val, ⟨hyU, ih ⟨y, hyD, rfl⟩⟩, fun h ↦ hyx (Subtype.ext h)⟩
  | limit α hα ih =>
    rw [iteratedDerivedSet_limit hα]
    rintro _ ⟨x, hx, rfl⟩
    rw [iteratedDerivedSet_limit hα]
    simp only [mem_iInter] at hx ⊢
    intro β hβα
    exact ih β hβα ⟨x, hx β hβα, rfl⟩

/-- If every point of a paracompact space `Y` has an open neighbourhood whose closure is
ultranormal, then `Y` itself is ultranormal. -/
private theorem isUltranormalP30_of_locally_ultranormal [ParacompactSpace X]
    (hloc : ∀ x : X, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ IsUltranormalP30 (closure N)) :
    IsUltranormalP30 X := by
  classical
  choose N hNo hxN hNu using hloc
  obtain ⟨ι, W, hWo, hWcov, hWf, hWN⟩ := ParacompactSpace.locallyFinite_refinement X N hNo
    (eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨x, hxN x⟩)
  intro A B hA hB hAB
  refine exists_isClopen_separator_of_locallyFinite_closed_cover
    (fun i ↦ closure (W i)) (fun _ ↦ isClosed_closure) hWf.closure
    (eq_univ_of_subset (iUnion_mono fun i ↦ subset_closure) hWcov) ?_ hA hB hAB
  intro i A' B'
  obtain ⟨x, hWx⟩ := hWN i
  have hsub : closure (W i) ⊆ closure (N x) := closure_mono hWx
  let e : closure (W i) → closure (N x) := fun y ↦ ⟨y.val, hsub y.property⟩
  have he_inj : Function.Injective e := fun a b hab ↦
    Subtype.ext (congrArg (fun z : closure (N x) ↦ z.val) hab)
  have he_ind : IsInducing e :=
    Topology.IsInducing.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      Topology.IsInducing.subtypeVal
  have he_range : IsClosed (range e) := by
    have hreq : range e = (Subtype.val : closure (N x) → X) ⁻¹' closure (W i) := by
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨⟨y, hy⟩, hye⟩
        have hyz : y = z := congrArg Subtype.val hye
        exact hyz ▸ hy
      · intro hzW
        exact ⟨⟨z, hzW⟩, rfl⟩
    rw [hreq]
    exact isClosed_closure.preimage continuous_subtype_val
  exact isUltranormalP30_of_isClosedEmbedding ⟨⟨he_ind, he_inj⟩, he_range⟩ (hNu x)

/-- If a space `Y` has `iteratedDerivedSet univ α = ∅`, then every point `y ∈ Y` has a stage
`γ < α` and an open neighbourhood `U` with `U ∩ iteratedDerivedSet univ γ = {y}`. -/
private theorem exists_stage_open_isolating {α : Ordinal.{u}}
    (hα : iteratedDerivedSet (univ : Set X) α = ∅) (y : X) :
    ∃ γ : Ordinal.{u}, γ < α ∧ y ∈ iteratedDerivedSet (univ : Set X) γ ∧
      ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ U ∩ iteratedDerivedSet (univ : Set X) γ = {y} := by
  have hy_not : y ∉ iteratedDerivedSet (univ : Set X) α := by
    rw [hα]
    exact notMem_empty y
  obtain ⟨γ, hyγ, hyγ1⟩ := exists_derivative_exit y α hy_not
  have hγα : γ < α := by
    by_contra hle
    exact hy_not (iteratedDerivedSet_antitone (univ : Set X) (not_lt.mp hle) hyγ)
  have hnacc : ¬AccPt y (principal (iteratedDerivedSet (univ : Set X) γ)) := by
    intro hacc
    apply hyγ1
    rw [iteratedDerivedSet_succ]
    exact ⟨hacc, hyγ⟩
  rw [accPt_iff_nhds] at hnacc
  push Not at hnacc
  obtain ⟨V, hVnhds, hVy⟩ := hnacc
  obtain ⟨U, hUV, hUo, hyU⟩ := mem_nhds_iff.mp hVnhds
  refine ⟨γ, hγα, hyγ, U, hUo, hyU, ?_⟩
  refine subset_antisymm (fun z ⟨hzU, hzγ⟩ ↦ mem_singleton_iff.mpr (hVy z ⟨hUV hzU, hzγ⟩))
    (singleton_subset_iff.mpr ⟨hyU, hyγ⟩)

/-- If `K` is normal and paracompact, every closed subspace of `K` avoiding
`iteratedDerivedSet univ β` is ultranormal, and `K ∩ iteratedDerivedSet univ β` is finite, then
`K` itself is ultranormal. -/
private theorem isUltranormalP30_of_finite_top_derived {Y : Type u} [TopologicalSpace Y]
    {β : Ordinal.{u}}
    (ih : ∀ (Z : Type u) [TopologicalSpace Z] [NormalSpace Z] [ParacompactSpace Z],
      iteratedDerivedSet (univ : Set Z) β = ∅ → IsUltranormalP30 Z)
    {K : Set Y} [NormalSpace K] [ParacompactSpace K]
    (htop_fin : (K ∩ iteratedDerivedSet (univ : Set Y) β).Finite) :
    IsUltranormalP30 K := by
  classical
  intro A B hA hB hAB
  obtain ⟨g, hgA, hgB, -⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  let Dtop : Set K := Subtype.val ⁻¹' iteratedDerivedSet (univ : Set Y) β
  have hDtop_fin : Dtop.Finite := by
    have himg : Subtype.val '' Dtop = K ∩ iteratedDerivedSet (univ : Set Y) β := by
      ext z
      simp only [Dtop, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right,
        exists_prop, mem_inter_iff]
    exact (finite_image_iff Subtype.val_injective.injOn).mp (himg ▸ htop_fin)
  let Tpos : Set ℝ := {r ∈ g '' Dtop | 0 < r} ∪ {1}
  have hTpos_fin : Tpos.Finite := ((hDtop_fin.image g).sep _).union (finite_singleton 1)
  have hTpos_ne : hTpos_fin.toFinset.Nonempty :=
    ⟨1, hTpos_fin.mem_toFinset.mpr (Or.inr rfl)⟩
  let t₀ : ℝ := hTpos_fin.toFinset.min' hTpos_ne
  have ht₀_mem : t₀ ∈ Tpos := hTpos_fin.mem_toFinset.mp (Finset.min'_mem _ hTpos_ne)
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_mem with ⟨-, hpos⟩ | h1
    · exact hpos
    · rw [mem_singleton_iff.mp h1]
      norm_num
  have ht₀_le_one : t₀ ≤ 1 :=
    Finset.min'_le _ 1 (hTpos_fin.mem_toFinset.mpr (Or.inr rfl))
  have ht₀_avoid : ∀ z ∈ Dtop, g z ≤ 0 ∨ t₀ ≤ g z := by
    intro z hz
    by_cases hpos : 0 < g z
    · right
      exact Finset.min'_le _ (g z)
        (hTpos_fin.mem_toFinset.mpr (Or.inl ⟨⟨z, hz, rfl⟩, hpos⟩))
    · exact Or.inl (not_lt.mp hpos)
  let r₀ : ℝ := t₀ / 5
  let r₁ : ℝ := 2 * t₀ / 5
  let r₂ : ℝ := 3 * t₀ / 5
  let r₃ : ℝ := 4 * t₀ / 5
  have hr0_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr01 : r₀ < r₁ := by dsimp [r₀, r₁]; linarith
  have hr12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have hr3_lt : r₃ < t₀ := by dsimp [r₃]; linarith
  let Z : Set K := g ⁻¹' Icc r₀ r₃
  have hZcl : IsClosed Z := isClosed_Icc.preimage g.continuous
  have : NormalSpace Z := normalSpace_of_isClosedP30 hZcl
  have : ParacompactSpace Z := hZcl.isClosedEmbedding_subtypeVal.paracompactSpace
  have hZder : iteratedDerivedSet (univ : Set Z) β = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz ↦ ?_
    have hzK : z.val ∈ iteratedDerivedSet (univ : Set K) β :=
      image_iteratedDerivedSet_subtype_subset Z β ⟨z, hz, rfl⟩
    have hzY : z.val.val ∈ iteratedDerivedSet (univ : Set Y) β :=
      image_iteratedDerivedSet_subtype_subset K β ⟨z.val, hzK, rfl⟩
    have hgz : g z.val ∈ Icc r₀ r₃ := z.property
    rcases ht₀_avoid z.val hzY with hle0 | hget0
    · linarith [hgz.1]
    · linarith [hgz.2]
  have hZu : IsUltranormalP30 Z := ih Z hZder
  let gZ : Z → ℝ := fun z ↦ g z.val
  have hgZ : Continuous gZ := g.continuous.comp continuous_subtype_val
  have hZA_cl : IsClosed (gZ ⁻¹' Iic r₁) := isClosed_Iic.preimage hgZ
  have hZB_cl : IsClosed (gZ ⁻¹' Ici r₂) := isClosed_Ici.preimage hgZ
  have hZAB : Disjoint (gZ ⁻¹' Iic r₁) (gZ ⁻¹' Ici r₂) :=
    disjoint_left.mpr fun z h1 h2 ↦ by
      change g z.val ≤ r₁ at h1
      change r₂ ≤ g z.val at h2
      linarith
  obtain ⟨D, hDclop, hAD, hDB⟩ := hZu hZA_cl hZB_cl hZAB
  let C : Set K := g ⁻¹' Iio r₀ ∪ Subtype.val '' D
  have hC_eq_cl : C = g ⁻¹' Iic r₀ ∪ Subtype.val '' D := by
    ext z
    constructor
    · rintro (h | h)
      · exact Or.inl (le_of_lt h)
      · exact Or.inr h
    · rintro (h | h)
      · rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inl hlt
        · have hzZ : z ∈ Z := ⟨heq.ge, by linarith⟩
          have hzD : ⟨z, hzZ⟩ ∈ D := hAD (show g z ≤ r₁ by linarith)
          exact Or.inr ⟨⟨z, hzZ⟩, hzD, rfl⟩
      · exact Or.inr h
  have hC_closed : IsClosed C := by
    rw [hC_eq_cl]
    exact (isClosed_Iic.preimage g.continuous).union
      (hZcl.isClosedEmbedding_subtypeVal.isClosedMap _ hDclop.isClosed)
  have hC_compl_eq : Cᶜ = Subtype.val '' Dᶜ ∪ g ⁻¹' Ici r₃ := by
    ext z
    constructor
    · intro hzC
      have hge : r₀ ≤ g z := not_lt.mp fun hlt ↦ hzC (Or.inl hlt)
      by_cases hle : g z ≤ r₃
      · refine Or.inl ⟨⟨z, hge, hle⟩, fun hzD ↦ hzC (Or.inr ⟨⟨z, hge, hle⟩, hzD, rfl⟩), rfl⟩
      · exact Or.inr (le_of_lt (not_le.mp hle))
    · rintro (⟨y, hyD, rfl⟩ | hge) hzC
      · rcases hzC with hlt | ⟨y', hy'D, hyy'⟩
        · exact not_lt.mpr y.property.1 hlt
        · exact hyD ((Subtype.ext hyy') ▸ hy'D)
      · rcases hzC with hlt | ⟨y, hyD, rfl⟩
        · change g z < r₀ at hlt
          change r₃ ≤ g z at hge
          linarith
        · have hge' : r₂ ≤ g y.val := by
            change r₃ ≤ g y.val at hge
            linarith
          exact disjoint_left.mp hDB hyD hge'
  have hC_open : IsOpen C := by
    rw [← isClosed_compl_iff, hC_compl_eq]
    exact (hZcl.isClosedEmbedding_subtypeVal.isClosedMap _ hDclop.isOpen.isClosed_compl).union
      (isClosed_Ici.preimage g.continuous)
  refine ⟨C, ⟨hC_closed, hC_open⟩, ?_, ?_⟩
  · intro a ha
    have hga : g a = 0 := hgA ha
    exact Or.inl (show g a < r₀ by linarith)
  · refine disjoint_left.mpr fun b hbC hbB ↦ ?_
    have hgb : g b = 1 := hgB hbB
    rcases hbC with hlt | ⟨y, hyD, rfl⟩
    · change g b < r₀ at hlt
      linarith
    · exact disjoint_left.mp hDB hyD (show r₂ ≤ g y.val by linarith)

/-- Transfinite induction on the Cantor–Bendixson height: every normal, paracompact space whose
`α`-th iterated derived set is empty is ultranormal. -/
private theorem isUltranormalP30_of_iteratedDerivedSet_eq_empty (α : Ordinal.{u}) :
    ∀ (Y : Type u) [TopologicalSpace Y] [NormalSpace Y] [ParacompactSpace Y],
      iteratedDerivedSet (univ : Set Y) α = ∅ → IsUltranormalP30 Y := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro Y _ _ _ h0 A B _ _ _
    have hY : IsEmpty Y := ⟨fun y ↦ by
      have : y ∈ (∅ : Set Y) := h0 ▸ (by simp : y ∈ iteratedDerivedSet (univ : Set Y) 0)
      exact this⟩
    refine ⟨∅, isClopen_empty, fun x _ ↦ isEmptyElim x, empty_disjoint B⟩
  | add_one β ih =>
    intro Y _ _ _ hβ1
    classical
    choose γ hγlt hyγ U hUo hyU hUiso using exists_stage_open_isolating (X := Y) hβ1
    obtain ⟨ι, V, hVo, hVcov, hVf, hVU⟩ := ParacompactSpace.locallyFinite_refinement Y U hUo
      (eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨y, hyU y⟩)
    choose y_of hy_of using hVU
    refine isUltranormalP30_of_locally_ultranormal fun x ↦ ?_
    obtain ⟨t, htnhds, htfin⟩ := hVf x
    obtain ⟨N, hNt, hNo, hxN⟩ := mem_nhds_iff.mp htnhds
    let S : Set ι := {i : ι | (V i ∩ t).Nonempty}
    have hSfin : S.Finite := htfin
    have hcl_sub : closure N ⊆ ⋃ i ∈ S, U (y_of i) := by
      intro z hzcl
      obtain ⟨i, hzi⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ z : z ∈ ⋃ i, V i)
      obtain ⟨w, hwV, hwN⟩ := mem_closure_iff.mp hzcl (V i) (hVo i) hzi
      exact mem_biUnion ⟨w, hwV, hNt hwN⟩ (hy_of i hzi)
    let K : Set Y := closure N
    have hKcl : IsClosed K := isClosed_closure
    have : NormalSpace K := normalSpace_of_isClosedP30 hKcl
    have : ParacompactSpace K := hKcl.isClosedEmbedding_subtypeVal.paracompactSpace
    have htop_sub : K ∩ iteratedDerivedSet (univ : Set Y) β ⊆ y_of '' S := by
      intro z ⟨hzK, hzβ⟩
      obtain ⟨i, hiS, hziU⟩ := mem_iUnion₂.mp (hcl_sub hzK)
      have hγle : γ (y_of i) ≤ β := Order.le_of_lt_add_one (hγlt (y_of i))
      have hγeq : γ (y_of i) = β := by
        rcases eq_or_lt_of_le hγle with heq | hlt
        · exact heq
        · exfalso
          have hz_in : z ∈ iteratedDerivedSet (univ : Set Y) (γ (y_of i)) :=
            iteratedDerivedSet_antitone (univ : Set Y) hlt.le hzβ
          have hzy : z = y_of i :=
            mem_singleton_iff.mp ((hUiso (y_of i)).subset ⟨hziU, hz_in⟩)
          have hsucc_le : γ (y_of i) + 1 ≤ β := Order.add_one_le_of_lt hlt
          have hy_in : y_of i ∈ iteratedDerivedSet (univ : Set Y) (γ (y_of i) + 1) :=
            iteratedDerivedSet_antitone (univ : Set Y) hsucc_le (hzy ▸ hzβ)
          rw [iteratedDerivedSet_succ] at hy_in
          have hacc := accPt_iff_nhds.mp hy_in.1 (U (y_of i)) ((hUo _).mem_nhds (hyU _))
          obtain ⟨w, ⟨hwU, hwγ⟩, hwy⟩ := hacc
          exact hwy (mem_singleton_iff.mp ((hUiso (y_of i)).subset ⟨hwU, hwγ⟩))
      have hzy : z = y_of i :=
        mem_singleton_iff.mp ((hUiso (y_of i)).subset ⟨hziU, hγeq.symm ▸ hzβ⟩)
      exact ⟨i, hiS, hzy.symm⟩
    have htop_fin : (K ∩ iteratedDerivedSet (univ : Set Y) β).Finite :=
      (hSfin.image y_of).subset htop_sub
    exact ⟨N, hNo, hxN, isUltranormalP30_of_finite_top_derived ih htop_fin⟩
  | limit α hα ih =>
    intro Y _ _ _ hαempty
    classical
    choose γ hγlt hyγ U hUo hyU hUiso using exists_stage_open_isolating (X := Y) hαempty
    obtain ⟨ι, V, hVo, hVcov, hVf, hVU⟩ := ParacompactSpace.locallyFinite_refinement Y U hUo
      (eq_univ_of_forall fun y ↦ mem_iUnion.mpr ⟨y, hyU y⟩)
    choose y_of hy_of using hVU
    refine isUltranormalP30_of_locally_ultranormal fun x ↦ ?_
    obtain ⟨t, htnhds, htfin⟩ := hVf x
    obtain ⟨N, hNt, hNo, hxN⟩ := mem_nhds_iff.mp htnhds
    let S : Set ι := {i : ι | (V i ∩ t).Nonempty}
    have hSfin : S.Finite := htfin
    have hcl_sub : closure N ⊆ ⋃ i ∈ S, U (y_of i) := by
      intro z hzcl
      obtain ⟨i, hzi⟩ := mem_iUnion.mp (hVcov.symm ▸ mem_univ z : z ∈ ⋃ i, V i)
      obtain ⟨w, hwV, hwN⟩ := mem_closure_iff.mp hzcl (V i) (hVo i) hzi
      exact mem_biUnion ⟨w, hwV, hNt hwN⟩ (hy_of i hzi)
    let K : Set Y := closure N
    have hKcl : IsClosed K := isClosed_closure
    have : NormalSpace K := normalSpace_of_isClosedP30 hKcl
    have : ParacompactSpace K := hKcl.isClosedEmbedding_subtypeVal.paracompactSpace
    have hbound : ∃ β < α, ∀ i ∈ S, γ (y_of i) + 1 ≤ β := by
      rcases hSfin.toFinset.eq_empty_or_nonempty with hemp | hne
      · refine ⟨0, hα.pos, fun i hiS ↦ ?_⟩
        have : i ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr hiS
        rw [hemp] at this
        exact (Finset.notMem_empty i this).elim
      · let f : ι → Ordinal.{u} := fun i ↦ γ (y_of i) + 1
        let M : Ordinal.{u} := (hSfin.toFinset.image f).max' (hne.image f)
        have hMmem : M ∈ hSfin.toFinset.image f := Finset.max'_mem _ (hne.image f)
        obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.mem_image.mp hMmem
        refine ⟨M, ?_, fun i hiS ↦ Finset.le_max' _ (f i)
          (Finset.mem_image_of_mem f (hSfin.mem_toFinset.mpr hiS))⟩
        rw [← hi₀eq]
        exact hα.succ_lt (hγlt (y_of i₀))
    obtain ⟨β, hβα, hβge⟩ := hbound
    have hKder : iteratedDerivedSet (univ : Set K) β = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz ↦ ?_
      have hzY : z.val ∈ iteratedDerivedSet (univ : Set Y) β :=
        image_iteratedDerivedSet_subtype_subset K β ⟨z, hz, rfl⟩
      obtain ⟨i, hiS, hziU⟩ := mem_iUnion₂.mp (hcl_sub z.property)
      have hle : γ (y_of i) + 1 ≤ β := hβge i hiS
      have hz_succ : z.val ∈ iteratedDerivedSet (univ : Set Y) (γ (y_of i) + 1) :=
        iteratedDerivedSet_antitone (univ : Set Y) hle hzY
      have hz_γ : z.val ∈ iteratedDerivedSet (univ : Set Y) (γ (y_of i)) :=
        iteratedDerivedSet_antitone (univ : Set Y) (Order.le_succ _) hz_succ
      have hzy : z.val = y_of i :=
        mem_singleton_iff.mp ((hUiso (y_of i)).subset ⟨hziU, hz_γ⟩)
      rw [hzy, iteratedDerivedSet_succ] at hz_succ
      have hacc := accPt_iff_nhds.mp hz_succ.1 (U (y_of i)) ((hUo _).mem_nhds (hyU _))
      obtain ⟨w, ⟨hwU, hwγ⟩, hwy⟩ := hacc
      exact hwy (mem_singleton_iff.mp ((hUiso (y_of i)).subset ⟨hwU, hwγ⟩))
    exact ⟨N, hNo, hxN, ih β hβα K hKder⟩

end Helpers

/-- Every normal, paracompact, scattered space separates any two disjoint closed subsets by a
clopen set (ultranormality). -/
theorem exists_isClopen_separator_of_normalSpace_of_paracompactSpace_of_scatteredSpace
    {X : Type u} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X] [ScatteredSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ Disjoint U B := by
  obtain ⟨α, hα⟩ := iteratedDerivedSet_mem_fixedPoints (univ : Set X)
  have hp : Preperfect (iteratedDerivedSet (univ : Set X) α) :=
    preperfect_iff_eq_relDerivedSet.mpr (Function.mem_fixedPoints_iff.mp hα).symm
  have hempty : iteratedDerivedSet (univ : Set X) α = ∅ :=
    ScatteredSpace.eq_empty_of_preperfect _ hp
  exact isUltranormalP30_of_iteratedDerivedSet_eq_empty α X hempty hA hB hAB

/-- Every normal, paracompact, connected, scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_normalSpace_of_paracompactSpace_of_scatteredSpace
    {X : Type u} [TopologicalSpace X] [NormalSpace X] [ParacompactSpace X]
    [PreconnectedSpace X] [ScatteredSpace X] : StronglyConnectedSpace X := by
  refine ⟨fun f x y ↦ ?_⟩
  by_contra hne
  have hdisj : Disjoint (f ⁻¹' {f x}) (f ⁻¹' {f y}) :=
    disjoint_left.mpr fun z hzx hzy ↦ hne (hzx.symm.trans hzy)
  obtain ⟨U, hUclop, hxU, hUy⟩ :=
    exists_isClopen_separator_of_normalSpace_of_paracompactSpace_of_scatteredSpace
      (isClosed_singleton.preimage f.continuous)
      (isClosed_singleton.preimage f.continuous) hdisj
  rcases isClopen_iff.mp hUclop with hemp | huniv
  · have : x ∈ (∅ : Set X) := hemp ▸ hxU rfl
    exact this
  · exact disjoint_left.mp hUy (huniv.symm ▸ mem_univ y) rfl

end TopologyByExample
