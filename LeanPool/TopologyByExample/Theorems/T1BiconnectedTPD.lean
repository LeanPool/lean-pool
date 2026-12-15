/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UnitInterval
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint

/-!
# T₁ biconnected spaces are totally path disconnected

This file proves that every `T₁` biconnected space is totally path disconnected (in ZFC, with no
extra separation assumptions such as Hausdorff or unique sequential limits).

## Main statements

* `TopologyByExample.totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace`: every `T₁`
  biconnected space is totally path disconnected.
* `TopologyByExample.BiconnectedSpace.subsingleton_of_t1Space_of_pathPreconnectedSpace`: every
  `T₁`, path preconnected, biconnected space has at most one point.

## Proof outline

Suppose `γ : Path x y` is a nonconstant path (`x ≠ y`) in a `T₁` biconnected space `X`.
Restricting to the image `Y := Set.range γ` gives a `T₁` biconnected subspace with a continuous
surjection `g : I → Y` satisfying `g 0 ≠ g 1`. Let `U := localConstSet g ⊆ I` be the open set of
points at which `g` is locally constant, and `K := Uᶜ` its closed complement.

1. `K` is nonempty (otherwise `g` is locally constant on the connected space `I`, hence constant).
2. For every open preconnected `J ⊆ I` meeting `K`, `g '' (J ∩ K) = g '' J`: any point `s ∈ J \ K`
   lies in an open connected component `C` of `U ∩ J`, whose closure meets `J \ C` at a point
   `r ∈ J ∩ K`; `g` is constant on `C`, and closedness of singletons in `Y` gives `g r = g s`.
3. `Y` is hyperconnected: any nonempty open `G ⊆ Y` meets `g(K) = Y`, so `g ⁻¹' G` contains an
   open connected neighbourhood `J` of a point of `K`; then `g '' J ⊆ G` is a nondegenerate
   connected subset of `Y`, and in a biconnected space any two such subsets meet.
4. For every open preconnected `J ⊆ I` meeting `K`, `g '' J` contains a nonempty open subset `W`
   of `Y`: either `(g '' J)ᶜ` is a subsingleton (hence closed, so `g '' J` is open), or `(g '' J)ᶜ`
   is disconnected by biconnectedness, yielding nonempty open `U₁, U₂ ⊆ Y` with
   `U₁ ∩ U₂ ⊆ g '' J`, and `U₁ ∩ U₂` is nonempty by hyperconnectedness.
5. For every nonempty open `W ⊆ Y`, `{t : K | g t.val ∈ W}` is open and dense in `K`.
6. Applying the Baire category theorem on the compact Hausdorff space `K` to the countable family
   of rational open intervals `J` meeting `K` yields `t₀ ∈ K` such that `y₀ := g t₀` lies in
   `g '' J` for every rational interval `J` meeting `K`. Thus
   `K ⊆ closure (g ⁻¹' {y₀}) = g ⁻¹' {y₀}` by `T₁`, so `Y = g '' K ⊆ {y₀}`, contradicting
   `g 0 ≠ g 1`.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A connected subspace of a biconnected space is biconnected. -/
private theorem biconnectedSpace_of_isPreconnected [BiconnectedSpace X] {s : Set X}
    (hs : IsPreconnected s) : BiconnectedSpace s := by
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  refine ⟨fun a b ha hb hdisj _ ↦ ?_⟩
  have ha' : IsPreconnected ((Subtype.val : s → X) '' a) :=
    ha.image Subtype.val continuous_subtype_val.continuousOn
  have hb' : IsPreconnected ((Subtype.val : s → X) '' b) :=
    hb.image Subtype.val continuous_subtype_val.continuousOn
  have hdisj' : Disjoint ((Subtype.val : s → X) '' a) ((Subtype.val : s → X) '' b) :=
    Set.disjoint_image_of_injective Subtype.val_injective hdisj
  rcases BiconnectedSpace.subsingleton_or_subsingleton ha' hb' hdisj' with h1 | h2
  · exact Or.inl (Set.subsingleton_of_image Subtype.val_injective a h1)
  · exact Or.inr (Set.subsingleton_of_image Subtype.val_injective b h2)

/-- The set of points of `I` on some open neighbourhood of which `g` is constant. -/
private def localConstSet (g : I → Y) : Set I :=
  {t : I | ∃ V : Set I, IsOpen V ∧ t ∈ V ∧ ∀ s ∈ V, g s = g t}

omit [TopologicalSpace Y] in
/-- `localConstSet g` is open in `I`. -/
private theorem isOpen_localConstSet (g : I → Y) : IsOpen (localConstSet g) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨V, hVo, htV, hVconst⟩
  refine ⟨V, fun s hsV ↦ ⟨V, hVo, hsV, fun r hrV ↦ (hVconst r hrV).trans (hVconst s hsV).symm⟩,
    hVo, htV⟩

/-- A continuous map `g : I → Y` into a `T₁` space is constant on every preconnected subset of
`localConstSet g`. -/
private theorem eq_of_subset_localConstSet [T1Space Y] {g : I → Y} (hg : Continuous g)
    {C : Set I} (hCU : C ⊆ localConstSet g) (hCc : IsPreconnected C) {a b : I}
    (ha : a ∈ C) (hb : b ∈ C) : g a = g b := by
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  have hlc : IsLocallyConstant (fun t : C ↦ g t.val) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t, htC⟩
    obtain ⟨V, hVo, htV, hVconst⟩ := hCU htC
    have hopen : IsOpen ((Subtype.val : C → I) ⁻¹' V) := hVo.preimage continuous_subtype_val
    exact Filter.mem_of_superset (hopen.mem_nhds htV) fun s hs ↦ hVconst s.val hs
  have hclopen : IsClopen ((fun t : C ↦ g t.val) ⁻¹' {g a}) :=
    ⟨isClosed_singleton.preimage (hg.comp continuous_subtype_val), hlc {g a}⟩
  have hfib : (fun t : C ↦ g t.val) ⁻¹' {g a} = univ := hclopen.eq_univ ⟨⟨a, ha⟩, rfl⟩
  have hb' : (⟨b, hb⟩ : C) ∈ (fun t : C ↦ g t.val) ⁻¹' {g a} := hfib ▸ mem_univ (⟨b, hb⟩ : C)
  exact hb'.symm

/-- For an open preconnected `J ⊆ I` meeting `(localConstSet g)ᶜ`, every value of `g` on `J` is
already attained on `J ∩ (localConstSet g)ᶜ`. -/
private theorem image_inter_compl_localConstSet [T1Space Y] {g : I → Y} (hg : Continuous g)
    {J : Set I} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hJK : (J ∩ (localConstSet g)ᶜ).Nonempty) :
    g '' (J ∩ (localConstSet g)ᶜ) = g '' J := by
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hUo : IsOpen (localConstSet g) := isOpen_localConstSet g
  refine subset_antisymm (image_mono inter_subset_left) ?_
  rintro _ ⟨s, hsJ, rfl⟩
  by_cases hsK : s ∈ (localConstSet g)ᶜ
  · exact ⟨s, ⟨hsJ, hsK⟩, rfl⟩
  · have hsU : s ∈ localConstSet g := not_not.mp hsK
    let C := connectedComponentIn (localConstSet g ∩ J) s
    have hsC : s ∈ C := mem_connectedComponentIn ⟨hsU, hsJ⟩
    have hC_sub : C ⊆ localConstSet g ∩ J := connectedComponentIn_subset _ _
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    have hC_open : IsOpen C := by
      rw [isOpen_iff_forall_mem_open]
      intro r hrC
      obtain ⟨N, hNUJ, hNo, hrN, hNc⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace I) r _ ((hUo.inter hJo).mem_nhds (hC_sub hrC))
      refine ⟨N, ?_, hNo, hrN⟩
      have hCN : IsPreconnected (C ∪ N) := hC_conn.union' ⟨r, hrC, hrN⟩ hNc.isPreconnected
      exact subset_union_right.trans
        (hCN.subset_connectedComponentIn (Or.inl hsC) (union_subset hC_sub hNUJ))
    have hex_bdry : ∃ r ∈ closure C ∩ J, r ∉ C := by
      by_contra hsub
      push Not at hsub
      obtain ⟨t, htJ, htK⟩ := hJK
      have htC : t ∉ C := fun h ↦ htK (hC_sub h).1
      have htcl : t ∉ closure C := fun h ↦ htC (hsub t ⟨h, htJ⟩)
      have hcov : J ⊆ C ∪ (closure C)ᶜ := fun r hrJ ↦ by
        by_cases hcl : r ∈ closure C
        · exact Or.inl (hsub r ⟨hcl, hrJ⟩)
        · exact Or.inr hcl
      obtain ⟨r, -, hrC, hrnotcl⟩ := hJc C (closure C)ᶜ hC_open isClosed_closure.isOpen_compl
        hcov ⟨s, hsJ, hsC⟩ ⟨t, htJ, htcl⟩
      exact hrnotcl (subset_closure hrC)
    obtain ⟨r, ⟨hrcl, hrJ⟩, hrnotC⟩ := hex_bdry
    have hrK : r ∈ (localConstSet g)ᶜ := by
      intro hrU
      obtain ⟨N, hNUJ, hNo, hrN, hNc⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
          (inferInstance : LocallyConnectedSpace I) r _ ((hUo.inter hJo).mem_nhds ⟨hrU, hrJ⟩)
      obtain ⟨w, hwN, hwC⟩ := mem_closure_iff.mp hrcl N hNo hrN
      have hCN : IsPreconnected (C ∪ N) := hC_conn.union' ⟨w, hwC, hwN⟩ hNc.isPreconnected
      exact hrnotC
        ((hCN.subset_connectedComponentIn (Or.inl hsC) (union_subset hC_sub hNUJ)) (Or.inr hrN))
    have hC_fib : C ⊆ g ⁻¹' {g s} := fun w hwC ↦
      eq_of_subset_localConstSet hg (hC_sub.trans inter_subset_left) hC_conn hwC hsC
    have hcl_fib : closure C ⊆ g ⁻¹' {g s} :=
      closure_minimal hC_fib (isClosed_singleton.preimage hg)
    exact ⟨r, ⟨hrJ, hrK⟩, hcl_fib hrcl⟩

omit [TopologicalSpace Y] in
/-- If an open set `J ⊆ I` meets `(localConstSet g)ᶜ`, then `g '' J` is not a subsingleton. -/
private theorem not_subsingleton_image_of_inter_compl {g : I → Y} {J : Set I}
    (hJo : IsOpen J) (hJK : (J ∩ (localConstSet g)ᶜ).Nonempty) : ¬(g '' J).Subsingleton := by
  intro hsub
  obtain ⟨t, htJ, htK⟩ := hJK
  exact htK ⟨J, hJo, htJ, fun s hsJ ↦ hsub ⟨s, hsJ, rfl⟩ ⟨t, htJ, rfl⟩⟩

/-- A `T₁` biconnected continuous image `Y` of `I` (with nonempty `(localConstSet g)ᶜ`) is
hyperconnected: any two nonempty open subsets intersect. -/
private theorem inter_nonempty_of_biconnected [T1Space Y] [BiconnectedSpace Y] {g : I → Y}
    (hg : Continuous g) (hgsurj : Function.Surjective g)
    (hKne : (localConstSet g)ᶜ.Nonempty) {G₁ G₂ : Set Y}
    (hG₁o : IsOpen G₁) (hG₂o : IsOpen G₂) (hG₁ne : G₁.Nonempty) (hG₂ne : G₂.Nonempty) :
    (G₁ ∩ G₂).Nonempty := by
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hgK_univ : g '' (localConstSet g)ᶜ = univ := by
    have h1 := image_inter_compl_localConstSet hg isOpen_univ isPreconnected_univ
      (by simpa using hKne)
    simpa [hgsurj.range_eq] using h1
  have hex_conn : ∀ {G : Set Y}, IsOpen G → G.Nonempty →
      ∃ C ⊆ G, IsPreconnected C ∧ ¬C.Subsingleton := by
    intro G hGo ⟨y, hyG⟩
    obtain ⟨t, htK, rfl⟩ : y ∈ g '' (localConstSet g)ᶜ := hgK_univ ▸ mem_univ y
    obtain ⟨J, hJG, hJo, htJ, hJc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace I) t _ ((hGo.preimage hg).mem_nhds hyG)
    refine ⟨g '' J, image_subset_iff.mpr hJG, hJc.isPreconnected.image g hg.continuousOn,
      not_subsingleton_image_of_inter_compl hJo ⟨t, htJ, htK⟩⟩
  obtain ⟨C₁, hC₁G, hC₁c, hC₁ns⟩ := hex_conn hG₁o hG₁ne
  obtain ⟨C₂, hC₂G, hC₂c, hC₂ns⟩ := hex_conn hG₂o hG₂ne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hCdisj : Disjoint C₁ C₂ :=
    (Set.disjoint_iff_inter_eq_empty.mpr hdisj).mono hC₁G hC₂G
  exact (BiconnectedSpace.subsingleton_or_subsingleton hC₁c hC₂c hCdisj).elim hC₁ns hC₂ns

/-- In a `T₁` biconnected continuous image `Y` of `I`, the image of any open preconnected `J ⊆ I`
meeting `(localConstSet g)ᶜ` contains a nonempty open subset of `Y`. -/
private theorem exists_open_subset_image [T1Space Y] [BiconnectedSpace Y] {g : I → Y}
    (hg : Continuous g) (hgsurj : Function.Surjective g) {J : Set I}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hJK : (J ∩ (localConstSet g)ᶜ).Nonempty) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ W ⊆ g '' J := by
  let A := g '' J
  have hAc : IsPreconnected A := hJc.image g hg.continuousOn
  have hAns : ¬A.Subsingleton := not_subsingleton_image_of_inter_compl hJo hJK
  by_cases hAcs : Aᶜ.Subsingleton
  · have hAc_cl : IsClosed Aᶜ := by
      rcases hAcs.eq_empty_or_singleton with h | ⟨a, h⟩
      · rw [h]; exact isClosed_empty
      · rw [h]; exact isClosed_singleton
    have hAne : A.Nonempty := by
      rcases A.eq_empty_or_nonempty with h | h
      · exact absurd (h ▸ subsingleton_empty) hAns
      · exact h
    exact ⟨A, isClosed_compl_iff.mp hAc_cl, hAne, Subset.rfl⟩
  · have hAc_not_conn : ¬IsPreconnected Aᶜ := fun hconn ↦
      (BiconnectedSpace.subsingleton_or_subsingleton hAc hconn disjoint_compl_right).elim
        hAns hAcs
    rw [IsPreconnected] at hAc_not_conn
    push Not at hAc_not_conn
    obtain ⟨U, V, hUo, hVo, -, hAUne, hAVne, hAUVe⟩ := hAc_not_conn
    have hKne : (localConstSet g)ᶜ.Nonempty := hJK.mono inter_subset_right
    refine ⟨U ∩ V, hUo.inter hVo,
      inter_nonempty_of_biconnected hg hgsurj hKne hUo hVo
        (hAUne.mono inter_subset_right) (hAVne.mono inter_subset_right), ?_⟩
    intro y hyUV
    by_contra hyA
    have hmem : y ∈ (∅ : Set Y) := hAUVe ▸ ⟨hyA, hyUV⟩
    exact hmem

/-- Every `T₁` biconnected space is totally path disconnected. -/
theorem totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace
    [T1Space X] [BiconnectedSpace X] : TotallyPathDisconnectedSpace X := by
  refine ⟨fun x y ⟨γ⟩ ↦ ?_⟩
  by_contra hxy
  let Y := Set.range γ
  have hY_conn : IsPreconnected Y := by
    simpa only [image_univ] using isPreconnected_univ.image γ γ.continuous.continuousOn
  have : BiconnectedSpace Y := biconnectedSpace_of_isPreconnected hY_conn
  let g : I → Y := fun t ↦ ⟨γ t, ⟨t, rfl⟩⟩
  have hg_cont : Continuous g := γ.continuous.subtype_mk _
  have hg_surj : Function.Surjective g := fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩
  have hg_ne : g 0 ≠ g 1 := fun h ↦
    hxy (γ.source.symm.trans ((congrArg Subtype.val h).trans γ.target))
  let : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let K : Set I := (localConstSet g)ᶜ
  have hK_closed : IsClosed K := (isOpen_localConstSet g).isClosed_compl
  have hK_nonempty : K.Nonempty := by
    by_contra hKe
    rw [Set.not_nonempty_iff_eq_empty] at hKe
    have hU_univ : localConstSet g = univ := compl_empty_iff.mp hKe
    exact hg_ne (eq_of_subset_localConstSet hg_cont hU_univ.symm.subset
      isPreconnected_univ (mem_univ 0) (mem_univ 1))
  have hgK_univ : g '' K = univ := by
    have h1 := image_inter_compl_localConstSet hg_cont isOpen_univ isPreconnected_univ
      (by simpa using hK_nonempty)
    simpa [hg_surj.range_eq] using h1
  have hdense_K : ∀ {W : Set Y}, IsOpen W → W.Nonempty →
      IsOpen {t : K | g t.val ∈ W} ∧ Dense {t : K | g t.val ∈ W} := by
    intro W hWo hWne
    refine ⟨hWo.preimage (hg_cont.comp continuous_subtype_val), ?_⟩
    rw [dense_iff_inter_open]
    intro V hVo ⟨⟨t, htK⟩, htV⟩
    rw [isOpen_induced_iff] at hVo
    obtain ⟨V', hV'o, rfl⟩ := hVo
    obtain ⟨J, hJV', hJo, htJ, hJc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        (inferInstance : LocallyConnectedSpace I) t _ (hV'o.mem_nhds htV)
    obtain ⟨W_J, hWJo, hWJne, hWJg⟩ :=
      exists_open_subset_image hg_cont hg_surj hJo hJc.isPreconnected ⟨t, htJ, htK⟩
    obtain ⟨y, hyW, hyWJ⟩ :=
      inter_nonempty_of_biconnected hg_cont hg_surj hK_nonempty hWo hWJo hWne hWJne
    have hyJK : y ∈ g '' (J ∩ K) := by
      rw [image_inter_compl_localConstSet hg_cont hJo hJc.isPreconnected ⟨t, htJ, htK⟩]
      exact hWJg hyWJ
    obtain ⟨s, ⟨hsJ, hsK⟩, rfl⟩ := hyJK
    exact ⟨⟨s, hsK⟩, hJV' hsJ, hyW⟩
  let Jrat : ℚ × ℚ → Set I := fun pq ↦ Subtype.val ⁻¹' Ioo (pq.1 : ℝ) (pq.2 : ℝ)
  have hJrat_open : ∀ pq, IsOpen (Jrat pq) := fun pq ↦ isOpen_Ioo.preimage continuous_subtype_val
  have hJrat_conn : ∀ pq, IsPreconnected (Jrat pq) := fun pq ↦
    (show (Jrat pq).OrdConnected from ⟨fun _ ha _ hb _ hc ↦
      ⟨lt_of_lt_of_le ha.1 hc.1, lt_of_le_of_lt hc.2 hb.2⟩⟩).isPreconnected_of_preconnectedSpace
  let ι := {pq : ℚ × ℚ // (Jrat pq ∩ K).Nonempty}
  choose W hWo hWne hWsub using fun i : ι ↦
    exists_open_subset_image hg_cont hg_surj (hJrat_open i.val) (hJrat_conn i.val) i.property
  let D : ι → Set K := fun i ↦ {t : K | g t.val ∈ W i}
  have : Nonempty K := hK_nonempty.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  have hInter_dense : Dense (⋂ i : ι, D i) :=
    dense_iInter_of_isOpen (fun i ↦ (hdense_K (hWo i) (hWne i)).1)
      (fun i ↦ (hdense_K (hWo i) (hWne i)).2)
  obtain ⟨t₀, ht₀⟩ := hInter_dense.nonempty
  let y₀ : Y := g t₀.val
  have hK_const : ∀ t ∈ K, g t = y₀ := by
    intro t htK
    have ht_cl : t ∈ closure (g ⁻¹' {y₀}) := by
      rw [mem_closure_iff]
      intro U hUo htU
      rw [isOpen_induced_iff] at hUo
      obtain ⟨U', hU'o, rfl⟩ := hUo
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU'o t.val htU
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_self t.val hε)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t.val hε)
      have hJU : Jrat (p, q) ⊆ Subtype.val ⁻¹' U' := fun s hs ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1, hp1], by linarith [hs.2, hq2]⟩
      let i : ι := ⟨(p, q), ⟨t, ⟨hp2, hq1⟩, htK⟩⟩
      obtain ⟨s, hsJ, hgs⟩ := hWsub i (mem_iInter.mp ht₀ i)
      exact ⟨s, hJU hsJ, hgs⟩
    rwa [(isClosed_singleton.preimage hg_cont).closure_eq] at ht_cl
  obtain ⟨t₁, ht₁K, ht₁⟩ : g 0 ∈ g '' K := hgK_univ ▸ mem_univ (g 0)
  obtain ⟨t₂, ht₂K, ht₂⟩ : g 1 ∈ g '' K := hgK_univ ▸ mem_univ (g 1)
  exact hg_ne ((ht₁.symm.trans (hK_const t₁ ht₁K)).trans (ht₂.symm.trans (hK_const t₂ ht₂K)).symm)

/-- Every `T₁`, path preconnected, biconnected space has at most one point. -/
theorem BiconnectedSpace.subsingleton_of_t1Space_of_pathPreconnectedSpace
    [T1Space X] [PathPreconnectedSpace X] [BiconnectedSpace X] : Subsingleton X :=
  have := totallyPathDisconnectedSpace_of_t1Space_of_biconnectedSpace (X := X)
  TotallyPathDisconnectedSpace.subsingleton

end TopologyByExample
