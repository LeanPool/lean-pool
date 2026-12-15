/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Finiteness and complete normality of T₀ non-T₁ dispersion-free biconnected spaces

This file proves that if a T₀, non-T₁, biconnected space without a dispersion point is either
locally connected or path connected, then it has at most three points and is therefore finite
and completely normal.

The core argument observes that a non-T₁ pair `a ≠ b` with `b ∈ closure {a}` makes `{a, b}` a
nondegenerate connected set, forcing `{a, b}ᶜ` to be totally disconnected. Either local
connectedness or path connectedness forces every point `x ∉ {a, b}` to be specialization-adjacent
to `a` or `b`. If there were two distinct points `c, d ∉ {a, b}`, biconnectedness would force
every `x ∉ {a, b}` to be adjacent only to one endpoint `p ∈ {a, b}`, making `Y = {p}ᶜ` connected
with at least three points while every `Y \ {y}` is totally disconnected — impossible by splitting
`Y \ {q}` into two separated sets and adjoining `q` to the side avoiding a third point.

## Main statements

* `TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_locallyConnected`
* `TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_locallyConnected`
* `TopologyByExample.finite_of_not_t1_biconnected_not_dispersion_pathConnected`
* `TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion_pathConnected`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace unitInterval

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Symmetric specialization adjacency: `x` and `y` are comparable in the specialization
preorder. -/
private def SpecAdj (x y : X) : Prop :=
  y ∈ closure ({x} : Set X) ∨ x ∈ closure ({y} : Set X)

omit [TopologicalSpace X] in
private theorem not_subsingleton_pair {u v : X} (h : u ≠ v) : ¬ ({u, v} : Set X).Subsingleton :=
  fun hs ↦ h (hs (mem_insert u {v}) (Or.inr (mem_singleton v)))

private theorem isPreconnected_pair_of_specAdj {x y : X} (h : SpecAdj x y) :
    IsPreconnected ({x, y} : Set X) := by
  rcases h with hxy | hyx
  · refine (isPreconnected_singleton (x := x)).subset_closure (by simp) ?_
    exact insert_subset (subset_closure (mem_singleton x)) (singleton_subset_iff.mpr hxy)
  · rw [pair_comm]
    refine (isPreconnected_singleton (x := y)).subset_closure (by simp) ?_
    exact insert_subset (subset_closure (mem_singleton y)) (singleton_subset_iff.mpr hyx)

/-- If `Y` is preconnected and `Y \ {q}` splits into two separated subsets `U` and `V` that are
relatively closed in `Y \ {q}`, then `insert q U` is preconnected. -/
private theorem isPreconnected_insert_of_separated_compl {Y U V : Set X} {q : X}
    (hY : IsPreconnected Y) (hq : q ∈ Y)
    (hUsub : U ⊆ Y \ {q}) (hVsub : V ⊆ Y \ {q})
    (hUcl : ∀ x ∈ Y \ {q}, x ∈ closure U → x ∈ U)
    (hVcl : ∀ x ∈ Y \ {q}, x ∈ closure V → x ∈ V)
    (hdis : Disjoint U V) (hcov : U ∪ V = Y \ {q}) :
    IsPreconnected (insert q U) := by
  intro A B hA hB hsub hA_ne hB_ne
  have hqAB : q ∈ A ∨ q ∈ B := hsub (mem_insert q U)
  have main : ∀ {A' B' : Set X}, IsOpen A' → IsOpen B' → insert q U ⊆ A' ∪ B' →
      q ∈ A' → ((insert q U) ∩ B').Nonempty → ((insert q U) ∩ (A' ∩ B')).Nonempty := by
    intro A' B' hA' hB' hsub' hqA' hB'_ne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hclF : closure (U ∩ B') ∩ Y ⊆ U ∩ B' := by
      intro x ⟨hxcl, hxY⟩
      have hx_notA' : x ∉ A' := by
        intro hxA'
        obtain ⟨z, hzA', hzU, hzB'⟩ := mem_closure_iff.mp hxcl A' hA' hxA'
        exact (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨Or.inr hzU, hzA', hzB'⟩
      have hxq : x ≠ q := fun h ↦ hx_notA' (h ▸ hqA')
      have hxU : x ∈ U := hUcl x ⟨hxY, hxq⟩ (closure_mono inter_subset_left hxcl)
      have hxB' : x ∈ B' := (hsub' (Or.inr hxU)).resolve_left hx_notA'
      exact ⟨hxU, hxB'⟩
    let W1 : Set X := B' ∩ (closure V)ᶜ
    let W2 : Set X := (closure (U ∩ B'))ᶜ
    have hW1 : IsOpen W1 := hB'.inter isClosed_closure.isOpen_compl
    have hW2 : IsOpen W2 := isClosed_closure.isOpen_compl
    have hYcov : Y ⊆ W1 ∪ W2 := by
      intro x hxY
      by_cases hx : x ∈ closure (U ∩ B')
      · left
        have ⟨hxU, hxB'⟩ := hclF ⟨hx, hxY⟩
        refine ⟨hxB', fun hxVcl ↦ ?_⟩
        have hxV : x ∈ V := hVcl x (hUsub hxU) hxVcl
        exact Set.disjoint_left.mp hdis hxU hxV
      · exact Or.inr hx
    have hYW1 : (Y ∩ W1).Nonempty := by
      obtain ⟨z, hzins, hzB'⟩ := hB'_ne
      have hzq : z ≠ q := fun h ↦
        (Set.eq_empty_iff_forall_notMem.mp hemp) z ⟨hzins, h ▸ hqA', hzB'⟩
      have hzU : z ∈ U := by
        rcases hzins with rfl | hzU
        · exact (hzq rfl).elim
        · exact hzU
      have hzVcl : z ∉ closure V := fun hzVcl ↦
        Set.disjoint_left.mp hdis hzU (hVcl z (hUsub hzU) hzVcl)
      exact ⟨z, (hUsub hzU).1, hzB', hzVcl⟩
    have hYW2 : (Y ∩ W2).Nonempty := by
      refine ⟨q, hq, fun hqcl ↦ ?_⟩
      have ⟨hqU, _⟩ := hclF ⟨hqcl, hq⟩
      exact (hUsub hqU).2 rfl
    obtain ⟨w, hwY, ⟨hwB', hwVcl⟩, hw_notcl⟩ := hY W1 W2 hW1 hW2 hYcov hYW1 hYW2
    have hw_notUB' : w ∉ U ∩ B' := fun h ↦ hw_notcl (subset_closure h)
    have hw_notU : w ∉ U := fun h ↦ hw_notUB' ⟨h, hwB'⟩
    have hwq : w ≠ q := fun h ↦
      (Set.eq_empty_iff_forall_notMem.mp hemp) w ⟨h ▸ mem_insert q U, h ▸ hqA', hwB'⟩
    have hwV : w ∈ V := by
      have : w ∈ U ∪ V := hcov.symm ▸ ⟨hwY, hwq⟩
      exact this.resolve_left hw_notU
    exact hwVcl (subset_closure hwV)
  rcases hqAB with hqA | hqB
  · exact main hA hB hsub hqA hB_ne
  · obtain ⟨w, hw, hwB, hwA⟩ := main hB hA (by simpa [union_comm] using hsub) hqB hA_ne
    exact ⟨w, hw, hwA, hwB⟩

/-- Core structural lemma: in a biconnected space without a dispersion point, if `a ≠ b` satisfy
`SpecAdj a b` and every `x ∉ {a, b}` satisfies `SpecAdj x a ∨ SpecAdj x b`, then `{a, b}ᶜ` has at
most one point (so `X` has at most three points). -/
private theorem compl_pair_subsingleton_of_forall_specAdj [BiconnectedSpace X]
    (hndisp : ¬ HasDispersionPoint X) {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b)
    (hall : ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b) :
    (({a, b} : Set X)ᶜ).Subsingleton := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    have hdis : Disjoint ({a, b} : Set X) s := disjoint_compl_right.mono_right hs_sub
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn hdis).resolve_left
      hab_notsub
  intro c hc d hd
  by_contra hcd
  have hno_cross : ∀ {u v : X}, u ∉ ({a, b} : Set X) → v ∉ ({a, b} : Set X) → u ≠ v →
      SpecAdj u a → SpecAdj v b → False := by
    intro u v hu hv huv hua hvb
    have hua_ne : u ≠ a := fun h ↦ hu (by simp [h])
    have hvb_ne : v ≠ b := fun h ↦ hv (by simp [h])
    have hdis : Disjoint ({u, a} : Set X) {v, b} := by
      rw [Set.disjoint_left]
      intro z hzu hzv
      rcases hzu with rfl | rfl <;> rcases hzv with heq | heq
      · exact huv heq
      · exact hu (by simp [heq])
      · exact hv (by simp [heq.symm])
      · exact hab heq
    exact (BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_pair_of_specAdj hua) (isPreconnected_pair_of_specAdj hvb) hdis).elim
      (not_subsingleton_pair hua_ne) (not_subsingleton_pair hvb_ne)
  have hstar : ∃ p q : X, ({p, q} : Set X) = {a, b} ∧ p ≠ q ∧
      ∀ x : X, x ∉ ({p, q} : Set X) → SpecAdj x p := by
    rcases hall c hc with hca_adj | hcb_adj
    · refine ⟨a, b, rfl, hab, fun x hx ↦ (hall x hx).resolve_right fun hxb_adj ↦ ?_⟩
      by_cases hxc : x = c
      · subst hxc
        rcases hall d hd with hda_adj | hdb_adj
        · exact hno_cross hd hc (Ne.symm hcd) hda_adj hxb_adj
        · exact hno_cross hc hd hcd hca_adj hdb_adj
      · exact hno_cross hc hx (Ne.symm hxc) hca_adj hxb_adj
    · refine ⟨b, a, pair_comm b a, hab.symm, fun x hx ↦ ?_⟩
      rw [pair_comm] at hx
      exact (hall x hx).resolve_left fun hxa_adj ↦ by
        by_cases hxc : x = c
        · subst hxc
          rcases hall d hd with hda_adj | hdb_adj
          · exact hno_cross hd hc (Ne.symm hcd) hda_adj hcb_adj
          · exact hno_cross hc hd hcd hxa_adj hdb_adj
        · exact hno_cross hx hc hxc hxa_adj hcb_adj
  obtain ⟨p, q, hpq_eq, hpq, hstar_p⟩ := hstar
  have htd_pq : IsTotallyDisconnected (({p, q} : Set X)ᶜ) := hpq_eq ▸ htd_ab
  have hcpq : c ∉ ({p, q} : Set X) := hpq_eq ▸ hc
  have hdpq : d ∉ ({p, q} : Set X) := hpq_eq ▸ hd
  have hcp : c ≠ p := fun h ↦ hcpq (by simp [h])
  have hcq : c ≠ q := fun h ↦ hcpq (by simp [h])
  have hdp : d ≠ p := fun h ↦ hdpq (by simp [h])
  have hdq : d ≠ q := fun h ↦ hdpq (by simp [h])
  have hnot_td_p : ¬ IsTotallyDisconnected ({p}ᶜ : Set X) := fun h ↦
    hndisp ⟨⟨p, h⟩⟩
  rw [IsTotallyDisconnected] at hnot_td_p
  push Not at hnot_td_p
  obtain ⟨C, hC_sub, hC_conn, hC_nontriv⟩ := hnot_td_p
  have hC_notsub : ¬ C.Subsingleton := hC_nontriv.not_subsingleton
  have hC_eq : C = {p}ᶜ := by
    apply Set.Subset.antisymm hC_sub
    intro x hx
    have hxp : x ≠ p := hx
    by_cases hxq : x = q
    · subst hxq
      by_contra hqC
      have hC_sub' : C ⊆ ({p, x} : Set X)ᶜ := by
        intro z hzC hzpq
        rcases hzpq with rfl | rfl
        · exact hC_sub hzC rfl
        · exact hqC hzC
      exact hC_notsub (htd_pq C hC_sub' hC_conn)
    · have hxpq : x ∉ ({p, q} : Set X) := by
        intro h
        rcases h with rfl | rfl
        · exact hxp rfl
        · exact hxq rfl
      by_contra hxC
      have hdis : Disjoint ({x, p} : Set X) C := by
        rw [Set.disjoint_left]
        intro z hzp hzC
        rcases hzp with rfl | rfl
        · exact hxC hzC
        · exact hC_sub hzC rfl
      exact (BiconnectedSpace.subsingleton_or_subsingleton
        (isPreconnected_pair_of_specAdj (hstar_p x hxpq)) hC_conn hdis).elim
        (not_subsingleton_pair hxp) hC_notsub
  have hY_conn : IsPreconnected ({p}ᶜ : Set X) := hC_eq ▸ hC_conn
  have htd_c : IsTotallyDisconnected (({p}ᶜ : Set X) \ {c}) := by
    intro s hs_sub hs_conn
    have hdis : Disjoint ({c, p} : Set X) s := by
      rw [Set.disjoint_left]
      intro z hzp hzs
      rcases hzp with rfl | rfl
      · exact (hs_sub hzs).2 rfl
      · exact (hs_sub hzs).1 rfl
    exact (BiconnectedSpace.subsingleton_or_subsingleton
      (isPreconnected_pair_of_specAdj (hstar_p c hcpq)) hs_conn hdis).resolve_left
      (not_subsingleton_pair hcp)
  have hYq_not_conn : ¬ IsPreconnected (({p}ᶜ : Set X) \ {q}) := by
    intro hconn
    have hsub : (({p}ᶜ : Set X) \ {q}) ⊆ ({p, q} : Set X)ᶜ := by
      intro z ⟨hzp, hzq⟩ hzpq
      rcases hzpq with rfl | rfl
      · exact hzp rfl
      · exact hzq rfl
    exact hcd (htd_pq _ hsub hconn ⟨hcp, hcq⟩ ⟨hdp, hdq⟩)
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hYq_not_conn
  push Not at hYq_not_conn
  obtain ⟨F₁, F₂, hF₁, hF₂, hcov, hFdis, hnotF₂, hnotF₁⟩ := hYq_not_conn
  let U : Set X := (({p}ᶜ : Set X) \ {q}) ∩ F₁
  let V : Set X := (({p}ᶜ : Set X) \ {q}) ∩ F₂
  have hUsub : U ⊆ ({p}ᶜ : Set X) \ {q} := inter_subset_left
  have hVsub : V ⊆ ({p}ᶜ : Set X) \ {q} := inter_subset_left
  have hUV_dis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z ⟨hz, hz₁⟩ ⟨_, hz₂⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hFdis) z ⟨hz, hz₁, hz₂⟩
  have hUV_cov : U ∪ V = ({p}ᶜ : Set X) \ {q} := by
    ext z
    simp only [U, V, mem_union, mem_inter_iff]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases hcov hz with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hUcl : ∀ x ∈ ({p}ᶜ : Set X) \ {q}, x ∈ closure U → x ∈ U := fun x hx hcl ↦
    ⟨hx, hF₁.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hVcl : ∀ x ∈ ({p}ᶜ : Set X) \ {q}, x ∈ closure V → x ∈ V := fun x hx hcl ↦
    ⟨hx, hF₂.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨z, hz, hz_not2⟩ := Set.not_subset.mp hnotF₁
    exact ⟨z, hz, (hcov hz).resolve_right hz_not2⟩
  have hV_ne : V.Nonempty := by
    obtain ⟨z, hz, hz_not1⟩ := Set.not_subset.mp hnotF₂
    exact ⟨z, hz, (hcov hz).resolve_left hz_not1⟩
  have hqY : q ∈ ({p}ᶜ : Set X) := hpq.symm
  have hcYq : c ∈ ({p}ᶜ : Set X) \ {q} := ⟨hcp, hcq⟩
  have hqU_conn : IsPreconnected (insert q U) :=
    isPreconnected_insert_of_separated_compl hY_conn hqY hUsub hVsub hUcl hVcl hUV_dis hUV_cov
  have hqV_conn : IsPreconnected (insert q V) :=
    isPreconnected_insert_of_separated_compl hY_conn hqY hVsub hUsub hVcl hUcl hUV_dis.symm
      ((union_comm V U).trans hUV_cov)
  have hcUV : c ∈ U ∨ c ∈ V := by
    rw [← mem_union, hUV_cov]
    exact hcYq
  rcases hcUV with hcU | hcV
  · obtain ⟨v, hvV⟩ := hV_ne
    have hsub_c : insert q V ⊆ ({p}ᶜ : Set X) \ {c} := by
      intro z hz
      rcases hz with rfl | hzV
      · exact ⟨hqY, hcq.symm⟩
      · exact ⟨(hVsub hzV).1, fun h ↦ Set.disjoint_left.mp hUV_dis hcU (h ▸ hzV)⟩
    have hvq : v = q := htd_c _ hsub_c hqV_conn (Or.inr hvV) (mem_insert q V)
    exact (hVsub hvV).2 hvq
  · obtain ⟨u, huU⟩ := hU_ne
    have hsub_c : insert q U ⊆ ({p}ᶜ : Set X) \ {c} := by
      intro z hz
      rcases hz with rfl | hzU
      · exact ⟨hqY, hcq.symm⟩
      · exact ⟨(hUsub hzU).1, fun h ↦ Set.disjoint_left.mp hUV_dis (h ▸ hzU) hcV⟩
    have huq : u = q := htd_c _ hsub_c hqU_conn (Or.inr huU) (mem_insert q U)
    exact (hUsub huU).2 huq

/-- A biconnected space with at most three points and no dispersion point is completely
normal (in fact every pair of points is specialization-comparable). -/
private theorem completelyNormalSpace_of_compl_pair_subsingleton
    [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) {a b : X}
    (hsub : (({a, b} : Set X)ᶜ).Subsingleton) : CompletelyNormalSpace X := by
  refine ⟨fun A B hAB hBA ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hxA⟩
  · exact separatedNhds_iff_disjoint.mp
      ⟨∅, univ, isOpen_empty, isOpen_univ, Subset.rfl, subset_univ _, empty_disjoint _⟩
  rcases B.eq_empty_or_nonempty with rfl | ⟨y, hyB⟩
  · exact separatedNhds_iff_disjoint.mp
      ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, Subset.rfl, disjoint_empty _⟩
  exfalso
  have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp hAB (h ▸ subset_closure hxA) hyB
  have hnot_yx : y ∉ closure ({x} : Set X) := fun h ↦
    Set.disjoint_left.mp hAB (closure_mono (singleton_subset_iff.mpr hxA) h) hyB
  have hnot_xy : x ∉ closure ({y} : Set X) := fun h ↦
    Set.disjoint_left.mp hBA hxA (closure_mono (singleton_subset_iff.mpr hyB) h)
  have htd_xy : IsTotallyDisconnected ({x, y} : Set X) := by
    intro s hs_sub hs_conn u hu v hv
    by_contra huv
    have hs_eq : s = {x, y} := by
      apply Set.Subset.antisymm hs_sub
      rcases hs_sub hu with hux | huy <;> rcases hs_sub hv with hvx | hvy
      · exact (huv (hux.trans hvx.symm)).elim
      · rw [← hux, ← hvy]
        exact insert_subset hu (singleton_subset_iff.mpr hv)
      · rw [← huy, ← hvx, pair_comm]
        exact insert_subset hu (singleton_subset_iff.mpr hv)
      · exact (huv (huy.trans hvy.symm)).elim
    rw [hs_eq] at hs_conn
    have hdis := hs_conn (closure ({y} : Set X))ᶜ (closure ({x} : Set X))ᶜ
      isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
      (by
        intro z hz
        rcases hz with rfl | rfl
        · exact Or.inl hnot_xy
        · exact Or.inr hnot_yx)
      ⟨x, by simp, hnot_xy⟩ ⟨y, by simp, hnot_yx⟩
    obtain ⟨z, hz, hz1, hz2⟩ := hdis
    rcases hz with rfl | rfl
    · exact hz2 (subset_closure (mem_singleton z))
    · exact hz1 (subset_closure (mem_singleton z))
  have hcompl_sub : (({x, y} : Set X)ᶜ).Subsingleton := by
    have hfin_three : ∃ c : X, (univ : Set X) ⊆ {a, b, c} := by
      by_cases hne : (({a, b} : Set X)ᶜ).Nonempty
      · obtain ⟨c, hc⟩ := hne
        refine ⟨c, fun z _ ↦ ?_⟩
        by_cases hzab : z ∈ ({a, b} : Set X)
        · rcases hzab with rfl | rfl <;> simp
        · exact Or.inr (Or.inr (hsub hzab hc))
      · refine ⟨a, fun z _ ↦ ?_⟩
        by_contra hz
        exact hne ⟨z, fun h ↦ by rcases h with rfl | rfl <;> exact hz (by simp)⟩
    obtain ⟨c, hc_cov⟩ := hfin_three
    intro u hu v hv
    have hu3 : u = a ∨ u = b ∨ u = c := hc_cov (mem_univ u)
    have hv3 : v = a ∨ v = b ∨ v = c := hc_cov (mem_univ v)
    have hx3 : x = a ∨ x = b ∨ x = c := hc_cov (mem_univ x)
    have hy3 : y = a ∨ y = b ∨ y = c := hc_cov (mem_univ y)
    have hux : u ≠ x := fun h ↦ hu (by simp [h])
    have huy : u ≠ y := fun h ↦ hu (by simp [h])
    have hvx : v ≠ x := fun h ↦ hv (by simp [h])
    have hvy : v ≠ y := fun h ↦ hv (by simp [h])
    grind
  by_cases hne : (({x, y} : Set X)ᶜ).Nonempty
  · obtain ⟨z, hz⟩ := hne
    have hEq : ({z}ᶜ : Set X) = {x, y} := by
      ext w
      simp only [mem_compl_iff, mem_singleton_iff, mem_insert_iff]
      constructor
      · intro hwz
        by_contra hwxy
        exact hwz (hcompl_sub hwxy hz)
      · rintro (rfl | rfl) h
        · exact hz (by simp [h])
        · exact hz (by simp [h])
    exact hndisp ⟨⟨z, hEq ▸ htd_xy⟩⟩
  · have hEq : ({x}ᶜ : Set X) = {y} := by
      ext w
      simp only [mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hwx
        by_contra hwy
        exact hne ⟨w, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
      · rintro rfl
        exact hxy.symm
    exact hndisp ⟨⟨x, hEq ▸ isTotallyDisconnected_singleton⟩⟩

omit [TopologicalSpace X] in
private theorem finite_of_compl_pair_subsingleton {a b : X}
    (hsub : (({a, b} : Set X)ᶜ).Subsingleton) : Finite X := by
  have huniv : (univ : Set X).Finite := by
    have hEq : (univ : Set X) = {a, b} ∪ ({a, b} : Set X)ᶜ := (union_compl_self _).symm
    rw [hEq]
    exact ((finite_singleton b).insert a).union hsub.finite
  exact Set.finite_univ_iff.mp huniv

private theorem exists_non_t1_pair (hnt1 : ¬ T1Space X) :
    ∃ a b : X, a ≠ b ∧ b ∈ closure ({a} : Set X) := by
  by_contra h
  push Not at h
  apply hnt1
  refine ⟨fun a ↦ ?_⟩
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm _ subset_closure
  intro b hb
  by_contra hba
  exact h a b (Ne.symm hba) hb

private theorem forall_specAdj_of_locallyConnected [BiconnectedSpace X]
    [LocallyConnectedSpace X] {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b) :
    ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn
      (disjoint_compl_right.mono_right hs_sub)).resolve_left hab_notsub
  intro x hx
  by_cases hxa : x ∈ closure ({a} : Set X)
  · exact Or.inl (Or.inr hxa)
  by_cases hxb : x ∈ closure ({b} : Set X)
  · exact Or.inr (Or.inr hxb)
  let V : Set X := (closure ({a} : Set X) ∪ closure ({b} : Set X))ᶜ
  have hV_open : IsOpen V := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hxV : x ∈ V := fun h ↦ h.elim hxa hxb
  have hV_sub : V ⊆ ({a, b} : Set X)ᶜ := by
    intro z hz hzab
    rcases hzab with rfl | rfl
    · exact hz (Or.inl (subset_closure (mem_singleton z)))
    · exact hz (Or.inr (subset_closure (mem_singleton z)))
  have hcomp_eq : connectedComponentIn V x = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact htd_ab _ ((connectedComponentIn_subset V x).trans hV_sub)
        isPreconnected_connectedComponentIn hy (mem_connectedComponentIn hxV)
    · exact singleton_subset_iff.mpr (mem_connectedComponentIn hxV)
  have hx_open : IsOpen ({x} : Set X) := hcomp_eq ▸ hV_open.connectedComponentIn
  have hx_not_closed : ¬ IsClosed ({x} : Set X) := by
    intro hx_closed
    have huniv : ({x} : Set X) = univ :=
      IsClopen.eq_univ ⟨hx_closed, hx_open⟩ (singleton_nonempty x)
    have ha_mem : a ∈ ({x} : Set X) := huniv.symm ▸ mem_univ a
    exact hx (by simp [mem_singleton_iff.mp ha_mem])
  have hnot_sub : ¬ closure ({x} : Set X) ⊆ {x} := fun h ↦
    hx_not_closed (closure_eq_iff_isClosed.mp (Set.Subset.antisymm h subset_closure))
  obtain ⟨y, hy_cl, hyx⟩ := Set.not_subset.mp hnot_sub
  have hy_ab : y ∈ ({a, b} : Set X) := by
    by_contra hy_not
    have hpair_sub : ({x, y} : Set X) ⊆ ({a, b} : Set X)ᶜ := by
      intro z hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy_not
    have hpair_conn : IsPreconnected ({x, y} : Set X) :=
      isPreconnected_pair_of_specAdj (Or.inl hy_cl)
    exact hyx (htd_ab _ hpair_sub hpair_conn (by simp) (by simp))
  rcases hy_ab with rfl | rfl
  · exact Or.inl (Or.inl hy_cl)
  · exact Or.inr (Or.inl hy_cl)

private theorem forall_specAdj_of_pathPreconnected [BiconnectedSpace X]
    [PathPreconnectedSpace X] {a b : X} (hab : a ≠ b) (hadj : SpecAdj a b) :
    ∀ x : X, x ∉ ({a, b} : Set X) → SpecAdj x a ∨ SpecAdj x b := by
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have hab_notsub : ¬ ({a, b} : Set X).Subsingleton := not_subsingleton_pair hab
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) := by
    intro s hs_sub hs_conn
    exact (BiconnectedSpace.subsingleton_or_subsingleton hab_conn hs_conn
      (disjoint_compl_right.mono_right hs_sub)).resolve_left hab_notsub
  intro x hx
  obtain ⟨γ⟩ := PathPreconnectedSpace.joined x a
  let S : Set ℝ := Subtype.val '' {t : I | γ t ∈ ({a, b} : Set X)}
  have hS_ne : S.Nonempty := ⟨(1 : I).val, ⟨1, by simp [γ.target], rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact t.property.1⟩
  let t₀r : ℝ := sInf S
  have ht₀_mem : t₀r ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact le_csInf hS_ne (by rintro _ ⟨t, -, rfl⟩; exact t.property.1)
    · exact csInf_le hS_bdd ⟨1, by simp [γ.target], rfl⟩
  let t₀ : I := ⟨t₀r, ht₀_mem⟩
  have hconst_lt : ∀ t : I, t.val < t₀r → γ t = x := by
    intro t ht
    have hpre : IsPreconnected (γ '' Iio t₀) :=
      isPreconnected_Iio.image γ γ.continuous.continuousOn
    have hsub : γ '' Iio t₀ ⊆ ({a, b} : Set X)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩ hu_ab
      have hu' : u.val < t₀r := hu
      have hle : t₀r ≤ u.val := csInf_le hS_bdd ⟨u, hu_ab, rfl⟩
      linarith
    have h0_lt : (0 : I) < t₀ := lt_of_le_of_lt t.property.1 ht
    exact htd_ab _ hsub hpre ⟨t, ht, rfl⟩ ⟨0, h0_lt, γ.source⟩
  by_cases ht₀_ab : γ t₀ ∈ ({a, b} : Set X)
  · have ht₀_pos : 0 < t₀r := by
      by_contra hle
      have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) t₀.property.1)
      have : x ∈ ({a, b} : Set X) := by
        simpa [h0, γ.source] using ht₀_ab
      exact hx this
    have hcl : γ t₀ ∈ closure ({x} : Set X) := by
      rw [mem_closure_iff]
      intro U hU hγU
      have hopen : IsOpen (γ ⁻¹' U) := hU.preimage γ.continuous
      rw [Metric.isOpen_iff] at hopen
      obtain ⟨ε, hε, hball⟩ := hopen t₀ hγU
      let s_val : ℝ := max 0 (t₀r - ε / 2)
      have hs_mem : s_val ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (by linarith [t₀.property.2])
      let s : I := ⟨s_val, hs_mem⟩
      have hs_lt : s.val < t₀r := max_lt ht₀_pos (by linarith)
      have hs_dist : dist s t₀ < ε := by
        change |s_val - t₀r| < ε
        rw [abs_of_neg (by linarith)]
        have : t₀r - ε / 2 ≤ s_val := le_max_right _ _
        linarith
      exact ⟨γ s, hball hs_dist, hconst_lt s hs_lt⟩
    rcases ht₀_ab with ha | hb
    · exact Or.inl (Or.inl (ha ▸ hcl))
    · exact Or.inr (Or.inl (hb ▸ hcl))
  · have hγt₀_eq : γ t₀ = x := by
      by_cases ht₀_pos : 0 < t₀r
      · have hpre : IsPreconnected (γ '' Iic t₀) :=
          isPreconnected_Iic.image γ γ.continuous.continuousOn
        have hsub : γ '' Iic t₀ ⊆ ({a, b} : Set X)ᶜ := by
          rintro _ ⟨u, hu, rfl⟩ hu_ab
          have hu' : u.val ≤ t₀r := hu
          rcases lt_or_eq_of_le hu' with hlt | heq
          · exact hx (hconst_lt u hlt ▸ hu_ab)
          · have : u = t₀ := Subtype.ext heq
            exact ht₀_ab (this ▸ hu_ab)
        exact htd_ab _ hsub hpre ⟨t₀, le_rfl, rfl⟩ ⟨0, t₀.property.1, γ.source⟩
      · have h0 : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp ht₀_pos) t₀.property.1)
        simp [h0]
    have hcl : x ∈ closure ({a, b} : Set X) := by
      rw [mem_closure_iff]
      intro U hU hxU
      have hopen : IsOpen (γ ⁻¹' U) := hU.preimage γ.continuous
      rw [Metric.isOpen_iff] at hopen
      have ht₀U : t₀ ∈ γ ⁻¹' U := by
        change γ t₀ ∈ U
        rwa [hγt₀_eq]
      obtain ⟨ε, hε, hball⟩ := hopen t₀ ht₀U
      obtain ⟨r, ⟨t, ht_ab, rfl⟩, hrt⟩ := Real.lt_sInf_add_pos hS_ne hε
      have hle : t₀r ≤ t.val := csInf_le hS_bdd ⟨t, ht_ab, rfl⟩
      have hdist : dist t t₀ < ε := by
        change |t.val - t₀r| < ε
        rw [abs_of_nonneg (by linarith)]
        linarith
      exact ⟨γ t, hball hdist, ht_ab⟩
    have hcl' : x ∈ closure ({a} : Set X) ∪ closure ({b} : Set X) := by
      rw [← closure_union, singleton_union]
      exact hcl
    rcases hcl' with hxa | hxb
    · exact Or.inl (Or.inr hxa)
    · exact Or.inr (Or.inr hxb)

/-! ### Main theorems -/

/-- Every non-T₁, biconnected, locally connected space without a dispersion point is finite. -/
theorem finite_of_not_t1_biconnected_not_dispersion_locallyConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [LocallyConnectedSpace X] : Finite X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact finite_of_compl_pair_subsingleton
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_locallyConnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, locally connected space without a dispersion point is
completely normal. -/
theorem completelyNormalSpace_of_not_t1_biconnected_not_dispersion_locallyConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [LocallyConnectedSpace X] : CompletelyNormalSpace X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact completelyNormalSpace_of_compl_pair_subsingleton hndisp
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_locallyConnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, path-connected space without a dispersion point is finite. -/
theorem finite_of_not_t1_biconnected_not_dispersion_pathConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [PathPreconnectedSpace X] : Finite X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact finite_of_compl_pair_subsingleton
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_pathPreconnected hab (Or.inl hcl)))

/-- Every non-T₁, biconnected, path-connected space without a dispersion point is
completely normal. -/
theorem completelyNormalSpace_of_not_t1_biconnected_not_dispersion_pathConnected
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X)
    [PathPreconnectedSpace X] : CompletelyNormalSpace X := by
  obtain ⟨a, b, hab, hcl⟩ := exists_non_t1_pair hnt1
  exact completelyNormalSpace_of_compl_pair_subsingleton hndisp
    (compl_pair_subsingleton_of_forall_specAdj hndisp hab (Or.inl hcl)
      (forall_specAdj_of_pathPreconnected hab (Or.inl hcl)))

end TopologyByExample
