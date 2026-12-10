/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.Disconnectedness
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Strong connectedness of completely normal, connected, scattered spaces

This file proves in ZFC that every completely normal, connected, scattered topological space is
strongly connected.

The proof defines the open set `U` of points possessing an open neighbourhood on which every
continuous real-valued function is constant. By Urysohn's lemma and connectedness, `U` contains no
nonempty closed subset of `X` whenever `U ≠ univ`. If `U ≠ univ`, scatteredness supplies a point
`p ∈ Uᶜ` isolated in `Uᶜ`, and complete normality applied to the separated pair `{p}` and
`Oᶜ \ closure {p}` yields an open neighbourhood `W` of `p` with `closure W ⊆ U ∪ closure {p}`.
Any continuous `g : C(X, ℝ)` taking a value `g z ≠ g p` at some `z ∈ W` would produce the nonempty
closed subset `closure W ∩ g ⁻¹' {g z} ⊆ U`, a contradiction. Hence `p ∈ U`, forcing `U = univ`,
so every continuous real-valued function on `X` is locally constant and thus constant.

## Main statements

* `stronglyConnectedSpace_of_completelyNormalSpace_preconnectedSpace_scatteredSpace`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- In a completely normal space, every open neighbourhood `O` of a point `p` contains an open
neighbourhood `W` of `p` with `closure W ⊆ O ∪ closure {p}`. -/
private theorem exists_open_closure_subset_union_closure_singleton [CompletelyNormalSpace X]
    {p : X} {O : Set X} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧ closure W ⊆ O ∪ closure ({p} : Set X) := by
  let A : Set X := Oᶜ \ closure ({p} : Set X)
  have hdisjAp : Disjoint (closure A) ({p} : Set X) := by
    rw [Set.disjoint_singleton_right]
    intro hpcl
    obtain ⟨a, haO, haA⟩ := mem_closure_iff.mp hpcl O hO hpO
    exact haA.1 haO
  have hdisjpA : Disjoint A (closure ({p} : Set X)) := by
    rw [Set.disjoint_left]
    intro a haA
    exact haA.2
  obtain ⟨G, W₀, hG, hW₀, hAG, hpW₀, hGW₀⟩ :=
    separatedNhds_iff_disjoint.mpr (CompletelyNormalSpace.completely_normal hdisjAp hdisjpA)
  let W : Set X := W₀ ∩ O
  refine ⟨W, hW₀.inter hO, ⟨hpW₀ (mem_singleton p), hpO⟩, inter_subset_right, ?_⟩
  intro y hycl
  by_cases hyO : y ∈ O
  · exact Or.inl hyO
  · right
    by_contra hyncl
    have hyG : y ∈ G := hAG ⟨hyO, hyncl⟩
    obtain ⟨w, hwG, hwW⟩ := mem_closure_iff.mp hycl G hG hyG
    exact hGW₀.le_bot ⟨hwG, hwW.1⟩

/-- Every completely normal, connected, scattered space is strongly connected. -/
theorem stronglyConnectedSpace_of_completelyNormalSpace_preconnectedSpace_scatteredSpace
    [CompletelyNormalSpace X] [PreconnectedSpace X] [ScatteredSpace X] :
    StronglyConnectedSpace X := by
  let U : Set X :=
    {x : X | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ g : C(X, ℝ), ∀ y ∈ V, g y = g x}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨V, hV, hxV, hVc⟩
    refine ⟨V, fun y hyV ↦ ⟨V, hV, hyV, fun g z hzV ↦ (hVc g z hzV).trans (hVc g y hyV).symm⟩,
      hV, hxV⟩
  have hno_closed : ∀ K : Set X, IsClosed K → K.Nonempty → K ⊆ U → U = univ := by
    intro K hK hKne hKU
    by_contra hUne
    have hUc_ne : Uᶜ.Nonempty := nonempty_compl.mpr hUne
    have hdisj : Disjoint K Uᶜ := disjoint_compl_right.mono_left hKU
    obtain ⟨g, hg0, hg1, -⟩ :=
      exists_continuous_zero_one_of_isClosed hK hU_open.isClosed_compl hdisj
    let C : Set X := g ⁻¹' {0}
    have hC_closed : IsClosed C := isClosed_singleton.preimage g.continuous
    have hC_open : IsOpen C := by
      rw [isOpen_iff_forall_mem_open]
      intro y hyC
      have hyU : y ∈ U := by
        by_contra hyUc
        have h1 : g y = 1 := hg1 hyUc
        have h0 : g y = 0 := hyC
        norm_num [h0] at h1
      obtain ⟨V, hV, hyV, hVc⟩ := hyU
      refine ⟨V, fun z hzV ↦ ?_, hV, hyV⟩
      change g z = 0
      exact (hVc g z hzV).trans hyC
    rcases isClopen_iff.mp ⟨hC_closed, hC_open⟩ with hemp | huniv
    · obtain ⟨k, hkK⟩ := hKne
      have hkC : k ∈ C := hg0 hkK
      rw [hemp] at hkC
      exact hkC
    · obtain ⟨q, hqUc⟩ := hUc_ne
      have hqC : q ∈ C := huniv.symm ▸ mem_univ q
      have h1 : g q = 1 := hg1 hqUc
      have h0 : g q = 0 := hqC
      norm_num [h0] at h1
  have hU_univ : U = univ := by
    by_contra hUne
    obtain ⟨p, hpUc, V, hV, hVUc⟩ :=
      scatteredSpace_iff_exists_isolated.mp ‹_› Uᶜ (nonempty_compl.mpr hUne)
    obtain ⟨O, hOV, hOo, hpO⟩ := mem_nhds_iff.mp hV
    have hOsub : O ⊆ U ∪ {p} := by
      intro y hyO
      by_cases hyU : y ∈ U
      · exact Or.inl hyU
      · exact Or.inr (mem_singleton_iff.mp (hVUc ⟨hOV hyO, hyU⟩))
    obtain ⟨W, hWo, hpW, hWO, hWcl⟩ :=
      exists_open_closure_subset_union_closure_singleton hOo hpO
    have hWconst : ∀ g : C(X, ℝ), ∀ z ∈ W, g z = g p := by
      intro g z hzW
      by_contra hne
      let K : Set X := closure W ∩ g ⁻¹' {g z}
      have hK_closed : IsClosed K :=
        isClosed_closure.inter (isClosed_singleton.preimage g.continuous)
      have hK_ne : K.Nonempty := ⟨z, subset_closure hzW, rfl⟩
      have hK_sub : K ⊆ U := by
        intro y ⟨hycl, hyg⟩
        rcases hWcl hycl with hyO | hyclp
        · rcases hOsub hyO with hyU | rfl
          · exact hyU
          · exact (hne hyg.symm).elim
        · have hclp_sub : closure ({p} : Set X) ⊆ g ⁻¹' {g p} :=
            closure_minimal (singleton_subset_iff.mpr rfl)
              (isClosed_singleton.preimage g.continuous)
          have hgp : g y = g p := hclp_sub hyclp
          exact (hne (hyg.symm.trans hgp)).elim
      exact hUne (hno_closed K hK_closed hK_ne hK_sub)
    exact hpUc ⟨W, hWo, hpW, hWconst⟩
  refine ⟨fun g x y ↦ ?_⟩
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro a
    have haU : a ∈ U := hU_univ.symm ▸ mem_univ a
    obtain ⟨V, hV, haV, hVc⟩ := haU
    filter_upwards [hV.mem_nhds haV] with b hbV
    exact hVc g b hbV
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)

end TopologyByExample
