/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedObstructions
public import LeanPool.TopologyByExample.Theorems.BiconnectedT0
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Non-T₁ biconnected spaces without a dispersion point have exactly three points

This file proves without any auxiliary connectedness or separation hypotheses that every non-T₁,
biconnected space without a dispersion point has exactly three points, and is therefore finite and
completely normal.

## Proof overview

Because `X` is not T₁, there exist distinct points `a ≠ b` with `b ∈ closure {a}`. Then `{a, b}`
is a nondegenerate connected subset, so biconnectedness forces `{a, b}ᶜ` to be totally disconnected.
Suppose for contradiction that `{a, b}ᶜ` has at least two distinct points.

1. **Two dispersion points lemma.** Any preconnected set `Y` admitting two distinct points `p ≠ q`
   such that both `Y \ {p}` and `Y \ {q}` are totally disconnected must satisfy `Y ⊆ {p, q}`:
   otherwise `Y \ {p}` splits into two nonempty separated subsets `U, V`, both `insert p U` and
   `insert p V` are preconnected, and the side missing `q` contradicts total disconnectedness of
   `Y \ {q}`.
2. **No third specialization-adjacent point.** No `x ∉ {a, b}` can satisfy `x ∈ closure {a}`,
   `a ∈ closure {x}`, `x ∈ closure {b}`, or `b ∈ closure {x}`. Indeed, if `SpecAdj x a`, then any
   nondegenerate preconnected `C ⊆ {a}ᶜ` has both `b` and `x` as dispersion points, forcing
   `C = {b, x}` to be connected; meanwhile `{x}ᶜ` is preconnected (as the complement of a component
   of `{a, b}ᶜ`) and has both `a` and `b` as dispersion points, forcing `{x}ᶜ ⊆ {a, b}` and hence
   `({a, b}ᶜ).Subsingleton`, contradiction. Consequently `{a, b}` is closed in `X`.
3. **Splitting and transporting.** Since `b` is not a dispersion point, `{b}ᶜ` contains a
   nondegenerate preconnected set `C`, which must contain `a` and at least two points of `{a, b}ᶜ`
   (as a two-point connected set `{a, z}` would violate step 2). Splitting the totally disconnected
   set `C \ {a}` into nonempty separated sets `U, V` yields nondegenerate preconnected sets
   `insert a U` and `insert a V`. Because `b ∈ closure {a}` and `{a, b}` is closed, the map
   `ψ : ({b}ᶜ : Set X) → X` sending `a ↦ b` and fixing `{a, b}ᶜ` is continuous, transporting
   `insert a V` to the nondegenerate preconnected set `insert b V` disjoint from `insert a U` —
   contradicting biconnectedness.

Thus `({a, b}ᶜ).Subsingleton`, giving `Nat.card X = 3`, `Finite X`, and `CompletelyNormalSpace X`.

## Main statements

* `TopologyByExample.finite_of_not_t1_biconnected_not_dispersion`
* `TopologyByExample.completelyNormalSpace_of_not_t1_biconnected_not_dispersion`
* `TopologyByExample.card_le_three_of_not_t1_biconnected_not_dispersion`
* `TopologyByExample.card_eq_three_of_not_t1_biconnected_not_dispersion`

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Symmetric specialization adjacency: `x` and `y` are comparable in the specialization
preorder. -/
private def SpecAdj (x y : X) : Prop :=
  y ∈ closure ({x} : Set X) ∨ x ∈ closure ({y} : Set X)

private theorem SpecAdj.symm {x y : X} (h : SpecAdj x y) : SpecAdj y x :=
  Or.symm h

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

private theorem specAdj_of_isPreconnected_pair {x y : X}
    (h : IsPreconnected ({x, y} : Set X)) : SpecAdj x y := by
  by_contra hnot
  have hnot_yx : y ∉ closure ({x} : Set X) := fun hy ↦ hnot (Or.inl hy)
  have hnot_xy : x ∉ closure ({y} : Set X) := fun hx ↦ hnot (Or.inr hx)
  obtain ⟨z, hz, hz1, hz2⟩ := h (closure ({y} : Set X))ᶜ (closure ({x} : Set X))ᶜ
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
    (by
      intro z hz
      rcases hz with rfl | rfl
      · exact Or.inl hnot_xy
      · exact Or.inr hnot_yx)
    ⟨x, by simp, hnot_xy⟩ ⟨y, by simp, hnot_yx⟩
  rcases hz with rfl | rfl
  · exact hz2 (subset_closure (mem_singleton z))
  · exact hz1 (subset_closure (mem_singleton z))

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

/-- If `Y` is preconnected and `Y \ {p}` is not preconnected, then `Y \ {p}` partitions into two
nonempty disjoint subsets `U` and `V` such that both `insert p U` and `insert p V` are
preconnected. -/
private theorem exists_preconnected_split_of_not_isPreconnected_diff {Y : Set X} {p : X}
    (hY : IsPreconnected Y) (hp : p ∈ Y) (hnc : ¬ IsPreconnected (Y \ {p})) :
    ∃ U V : Set X, U.Nonempty ∧ V.Nonempty ∧ Disjoint U V ∧ U ∪ V = Y \ {p} ∧
      IsPreconnected (insert p U) ∧ IsPreconnected (insert p V) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hnc
  push Not at hnc
  obtain ⟨F₁, F₂, hF₁, hF₂, hcov, hFdis, hnotF₂, hnotF₁⟩ := hnc
  let U : Set X := (Y \ {p}) ∩ F₁
  let V : Set X := (Y \ {p}) ∩ F₂
  have hUsub : U ⊆ Y \ {p} := inter_subset_left
  have hVsub : V ⊆ Y \ {p} := inter_subset_left
  have hUV_dis : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z ⟨hz, hz₁⟩ ⟨_, hz₂⟩
    exact (Set.eq_empty_iff_forall_notMem.mp hFdis) z ⟨hz, hz₁, hz₂⟩
  have hUV_cov : U ∪ V = Y \ {p} := by
    ext z
    simp only [U, V, mem_union, mem_inter_iff]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      rcases hcov hz with h1 | h2
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hUcl : ∀ x ∈ Y \ {p}, x ∈ closure U → x ∈ U := fun x hx hcl ↦
    ⟨hx, hF₁.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hVcl : ∀ x ∈ Y \ {p}, x ∈ closure V → x ∈ V := fun x hx hcl ↦
    ⟨hx, hF₂.closure_subset_iff.mpr inter_subset_right hcl⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨z, hz, hz_not2⟩ := Set.not_subset.mp hnotF₁
    exact ⟨z, hz, (hcov hz).resolve_right hz_not2⟩
  have hV_ne : V.Nonempty := by
    obtain ⟨z, hz, hz_not1⟩ := Set.not_subset.mp hnotF₂
    exact ⟨z, hz, (hcov hz).resolve_left hz_not1⟩
  refine ⟨U, V, hU_ne, hV_ne, hUV_dis, hUV_cov, ?_, ?_⟩
  · exact isPreconnected_insert_of_separated_compl hY hp hUsub hVsub hUcl hVcl hUV_dis hUV_cov
  · exact isPreconnected_insert_of_separated_compl hY hp hVsub hUsub hVcl hUcl hUV_dis.symm
      ((union_comm V U).trans hUV_cov)

/-- A preconnected subset with two distinct dispersion points has at most those two points. -/
private theorem subset_pair_of_two_dispersion_points {Y : Set X} {p q : X}
    (hY : IsPreconnected Y) (hp : p ∈ Y) (hq : q ∈ Y) (hpq : p ≠ q)
    (htp : IsTotallyDisconnected (Y \ {p})) (htq : IsTotallyDisconnected (Y \ {q})) :
    Y ⊆ {p, q} := by
  intro r hr
  by_contra hrpq
  have hrp : r ≠ p := fun h ↦ hrpq (by simp [h])
  have hrq : r ≠ q := fun h ↦ hrpq (by simp [h])
  have hnc : ¬ IsPreconnected (Y \ {p}) := fun hc ↦
    hrq (htp _ Subset.rfl hc ⟨hr, hrp⟩ ⟨hq, hpq.symm⟩)
  obtain ⟨U, V, hU_ne, hV_ne, hdis, hcov, hpU, hpV⟩ :=
    exists_preconnected_split_of_not_isPreconnected_diff hY hp hnc
  have hqUV : q ∈ U ∪ V := hcov.symm ▸ ⟨hq, hpq.symm⟩
  rcases hqUV with hqU | hqV
  · obtain ⟨v, hvV⟩ := hV_ne
    have hv_mem : v ∈ Y \ {p} := hcov ▸ Or.inr hvV
    have hsub : insert p V ⊆ Y \ {q} := by
      intro z hz
      rcases hz with rfl | hzV
      · exact ⟨hp, hpq⟩
      · exact ⟨(hcov ▸ Or.inr hzV : z ∈ Y \ {p}).1, fun h ↦
          Set.disjoint_left.mp hdis hqU (h ▸ hzV)⟩
    exact hv_mem.2 (htq _ hsub hpV (Or.inr hvV) (mem_insert p V))
  · obtain ⟨u, huU⟩ := hU_ne
    have hu_mem : u ∈ Y \ {p} := hcov ▸ Or.inl huU
    have hsub : insert p U ⊆ Y \ {q} := by
      intro z hz
      rcases hz with rfl | hzU
      · exact ⟨hp, hpq⟩
      · exact ⟨(hcov ▸ Or.inl hzU : z ∈ Y \ {p}).1, fun h ↦
          Set.disjoint_left.mp hdis (h ▸ hzU) hqV⟩
    exact hu_mem.2 (htq _ hsub hpU (Or.inr huU) (mem_insert p U))

/-- In a biconnected space without a dispersion point, if `a ≠ b` satisfy `SpecAdj a b` and
`{a, b}ᶜ` has at least two points, then no `x ∉ {a, b}` satisfies `SpecAdj x a`. -/
private theorem not_specAdj_of_compl_pair_not_subsingleton [BiconnectedSpace X]
    (hndisp : ¬ HasDispersionPoint X) {a b x : X} (hab : a ≠ b) (hadj : SpecAdj a b)
    (hnot_sub : ¬ (({a, b} : Set X)ᶜ).Subsingleton) (hx : x ∉ ({a, b} : Set X)) :
    ¬ SpecAdj x a := by
  intro hxa
  have hxa_ne : x ≠ a := fun h ↦ hx (by simp [h])
  have hxb_ne : x ≠ b := fun h ↦ hx (by simp [h])
  have hab_conn : IsPreconnected ({a, b} : Set X) := isPreconnected_pair_of_specAdj hadj
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) :=
    BiconnectedSpace.isTotallyDisconnected_compl hab_conn (not_subsingleton_pair hab)
  have htd_xa : IsTotallyDisconnected (({x, a} : Set X)ᶜ) :=
    BiconnectedSpace.isTotallyDisconnected_compl
      (isPreconnected_pair_of_specAdj hxa) (not_subsingleton_pair hxa_ne)
  have hnot_td_a : ¬ IsTotallyDisconnected ({a}ᶜ : Set X) := fun h ↦ hndisp ⟨⟨a, h⟩⟩
  rw [IsTotallyDisconnected] at hnot_td_a
  push Not at hnot_td_a
  obtain ⟨C, hC_sub, hC_conn, hC_nontriv⟩ := hnot_td_a
  have hC_notsub : ¬ C.Subsingleton := hC_nontriv.not_subsingleton
  have hbC : b ∈ C := by
    by_contra hb
    refine hC_notsub (htd_ab C (fun z hz hzab ↦ ?_) hC_conn)
    rcases hzab with rfl | rfl
    · exact hC_sub hz rfl
    · exact hb hz
  have hxC : x ∈ C := by
    by_contra hx'
    refine hC_notsub (htd_xa C (fun z hz hzxa ↦ ?_) hC_conn)
    rcases hzxa with rfl | rfl
    · exact hx' hz
    · exact hC_sub hz rfl
  have hCb_td : IsTotallyDisconnected (C \ {b}) := by
    intro s hs_sub hs_conn
    refine htd_ab s (fun z hz hzab ↦ ?_) hs_conn
    rcases hzab with rfl | rfl
    · exact hC_sub (hs_sub hz).1 rfl
    · exact (hs_sub hz).2 rfl
  have hCx_td : IsTotallyDisconnected (C \ {x}) := by
    intro s hs_sub hs_conn
    refine htd_xa s (fun z hz hzxa ↦ ?_) hs_conn
    rcases hzxa with rfl | rfl
    · exact (hs_sub hz).2 rfl
    · exact hC_sub (hs_sub hz).1 rfl
  have hC_sub_bx : C ⊆ {b, x} :=
    subset_pair_of_two_dispersion_points hC_conn hbC hxC hxb_ne.symm hCb_td hCx_td
  have hC_eq_bx : C = {b, x} :=
    Set.Subset.antisymm hC_sub_bx (insert_subset hbC (singleton_subset_iff.mpr hxC))
  have hbx_conn : IsPreconnected ({b, x} : Set X) := hC_eq_bx ▸ hC_conn
  have htd_bx : IsTotallyDisconnected (({b, x} : Set X)ᶜ) :=
    BiconnectedSpace.isTotallyDisconnected_compl hbx_conn (not_subsingleton_pair hxb_ne.symm)
  have hcomp_x : connectedComponentIn (({a, b} : Set X)ᶜ) x = {x} := by
    apply Set.Subset.antisymm
    · intro y hy
      exact htd_ab _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
        hy (mem_connectedComponentIn hx)
    · exact singleton_subset_iff.mpr (mem_connectedComponentIn hx)
  have hx_compl_conn : IsPreconnected ({x}ᶜ : Set X) := by
    rw [← hcomp_x]
    exact isPreconnected_compl_connectedComponentIn_compl hab_conn hx
  have hxa_td : IsTotallyDisconnected (({x}ᶜ : Set X) \ {a}) := by
    intro s hs_sub hs_conn
    refine htd_xa s (fun z hz hzxa ↦ ?_) hs_conn
    rcases hzxa with rfl | rfl
    · exact (hs_sub hz).1 rfl
    · exact (hs_sub hz).2 rfl
  have hxb_td : IsTotallyDisconnected (({x}ᶜ : Set X) \ {b}) := by
    intro s hs_sub hs_conn
    refine htd_bx s (fun z hz hzbx ↦ ?_) hs_conn
    rcases hzbx with rfl | rfl
    · exact (hs_sub hz).2 rfl
    · exact (hs_sub hz).1 rfl
  have hx_compl_sub : ({x}ᶜ : Set X) ⊆ {a, b} :=
    subset_pair_of_two_dispersion_points hx_compl_conn hxa_ne.symm hxb_ne.symm hab hxa_td hxb_td
  apply hnot_sub
  intro u hu v hv
  have hux : u = x := by
    by_contra h
    exact hu (hx_compl_sub h)
  have hvx : v = x := by
    by_contra h
    exact hv (hx_compl_sub h)
  exact hux.trans hvx.symm

/-- Core theorem: in a biconnected space without a dispersion point, any strict specialization pair
`a ≠ b` with `b ∈ closure {a}` has subsingleton complement `{a, b}ᶜ`. -/
private theorem compl_pair_subsingleton_of_not_t1_pair [BiconnectedSpace X]
    (hndisp : ¬ HasDispersionPoint X) {a b : X} (hab : a ≠ b) (hbcl : b ∈ closure ({a} : Set X)) :
    (({a, b} : Set X)ᶜ).Subsingleton := by
  classical
  by_contra hnot_sub
  have hadj : SpecAdj a b := Or.inl hbcl
  have htd_ab : IsTotallyDisconnected (({a, b} : Set X)ᶜ) :=
    BiconnectedSpace.isTotallyDisconnected_compl
      (isPreconnected_pair_of_specAdj hadj) (not_subsingleton_pair hab)
  have hno_a : ∀ z : X, z ∉ ({a, b} : Set X) → ¬ SpecAdj z a := fun z hz ↦
    not_specAdj_of_compl_pair_not_subsingleton hndisp hab hadj hnot_sub hz
  have hno_b : ∀ z : X, z ∉ ({a, b} : Set X) → ¬ SpecAdj z b := fun z hz ↦
    not_specAdj_of_compl_pair_not_subsingleton hndisp hab.symm hadj.symm
      (by simpa [pair_comm] using hnot_sub) (by simpa [pair_comm] using hz)
  have hab_closed : IsClosed ({a, b} : Set X) := by
    apply isClosed_of_closure_subset
    intro z hz
    by_contra hzab
    have hz' : z ∈ closure ({a} : Set X) ∪ closure ({b} : Set X) := by
      rw [← closure_union, singleton_union]
      exact hz
    rcases hz' with hza | hzb
    · exact hno_a z hzab (Or.inr hza)
    · exact hno_b z hzab (Or.inr hzb)
  have hnot_td_b : ¬ IsTotallyDisconnected ({b}ᶜ : Set X) := fun h ↦ hndisp ⟨⟨b, h⟩⟩
  rw [IsTotallyDisconnected] at hnot_td_b
  push Not at hnot_td_b
  obtain ⟨C, hC_sub, hC_conn, hC_nontriv⟩ := hnot_td_b
  have hC_notsub : ¬ C.Subsingleton := hC_nontriv.not_subsingleton
  have haC : a ∈ C := by
    by_contra ha
    refine hC_notsub (htd_ab C (fun z hz hzab ↦ ?_) hC_conn)
    rcases hzab with rfl | rfl
    · exact ha hz
    · exact hC_sub hz rfl
  have hCa_notsub : ¬ (C \ {a}).Subsingleton := by
    intro hsub
    obtain ⟨z₁, hz₁C, hz₁a⟩ : ∃ z₁ ∈ C, z₁ ≠ a := by
      by_contra h
      push Not at h
      exact hC_notsub (fun u hu v hv ↦ (h u hu).trans (h v hv).symm)
    have hC_eq : C = {a, z₁} := by
      apply Set.Subset.antisymm
      · intro w hwC
        by_cases hwa : w = a
        · exact Or.inl hwa
        · exact Or.inr (hsub ⟨hwC, hwa⟩ ⟨hz₁C, hz₁a⟩)
      · exact insert_subset haC (singleton_subset_iff.mpr hz₁C)
    have hz₁_not_ab : z₁ ∉ ({a, b} : Set X) := by
      intro h
      rcases h with rfl | rfl
      · exact hz₁a rfl
      · exact hC_sub hz₁C rfl
    have hspec : SpecAdj a z₁ := specAdj_of_isPreconnected_pair (hC_eq ▸ hC_conn)
    exact hno_a z₁ hz₁_not_ab hspec.symm
  have hCa_nc : ¬ IsPreconnected (C \ {a}) := by
    intro hc
    refine hCa_notsub (htd_ab (C \ {a}) (fun z ⟨hzC, hza⟩ hzab ↦ ?_) hc)
    rcases hzab with rfl | rfl
    · exact hza rfl
    · exact hC_sub hzC rfl
  obtain ⟨U, V, hU_ne, hV_ne, hUV_dis, hUV_cov, haU_conn, haV_conn⟩ :=
    exists_preconnected_split_of_not_isPreconnected_diff hC_conn haC hCa_nc
  have hU_sub : U ⊆ ({a, b} : Set X)ᶜ := fun z hz hzab ↦ by
    have hzCa : z ∈ C \ {a} := hUV_cov ▸ Or.inl hz
    rcases hzab with rfl | rfl
    · exact hzCa.2 rfl
    · exact hC_sub hzCa.1 rfl
  have hV_sub : V ⊆ ({a, b} : Set X)ᶜ := fun z hz hzab ↦ by
    have hzCa : z ∈ C \ {a} := hUV_cov ▸ Or.inr hz
    rcases hzab with rfl | rfl
    · exact hzCa.2 rfl
    · exact hC_sub hzCa.1 rfl
  let ψ : ({b}ᶜ : Set X) → X := fun x ↦ if x.val = a then b else x.val
  have hψ_cont : Continuous ψ := by
    rw [continuous_def]
    intro O hO
    by_cases hbO : b ∈ O
    · have haO : a ∈ O := by
        obtain ⟨w, hwO, hwa⟩ := mem_closure_iff.mp hbcl O hO hbO
        exact (mem_singleton_iff.mp hwa) ▸ hwO
      have hpre : ψ ⁻¹' O = Subtype.val ⁻¹' O := by
        ext ⟨x, hxb⟩
        simp only [mem_preimage, ψ]
        split_ifs with hxa
        · subst hxa
          exact iff_of_true hbO haO
        · rfl
      rw [hpre]
      exact hO.preimage continuous_subtype_val
    · have hpre : ψ ⁻¹' O = Subtype.val ⁻¹' (O ∩ ({a, b} : Set X)ᶜ) := by
        ext ⟨x, hxb⟩
        simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_insert_iff,
          mem_singleton_iff, not_or, ψ]
        have hxb' : x ≠ b := hxb
        split_ifs with hxa
        · exact iff_of_false hbO (fun h ↦ h.2.1 hxa)
        · exact ⟨fun hxO ↦ ⟨hxO, hxa, hxb'⟩, fun h ↦ h.1⟩
      rw [hpre]
      exact (hO.inter hab_closed.isOpen_compl).preimage continuous_subtype_val
  have haV_sub_bc : insert a V ⊆ ({b}ᶜ : Set X) := by
    intro z hz
    rcases hz with rfl | hzV
    · exact hab
    · exact fun h ↦ hV_sub hzV (Or.inr h)
  have hpre_conn : IsPreconnected ((Subtype.val : ({b}ᶜ : Set X) → X) ⁻¹' insert a V) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    have himg :
        (Subtype.val : ({b}ᶜ : Set X) → X) '' (Subtype.val ⁻¹' insert a V) = insert a V := by
      rw [image_preimage_eq_inter_range, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
        inter_eq_left.mpr haV_sub_bc]
    rwa [himg]
  have hbV_eq : ψ '' ((Subtype.val : ({b}ᶜ : Set X) → X) ⁻¹' insert a V) = insert b V := by
    ext y
    simp only [mem_image, mem_preimage, mem_insert_iff, ψ]
    constructor
    · rintro ⟨⟨x, hxb⟩, hxa | hxV, rfl⟩
      · change x = a at hxa
        simp [hxa]
      · have hxa' : x ≠ a := fun h ↦ hV_sub hxV (Or.inl h)
        simp [hxa', hxV]
    · rintro (rfl | hyV)
      · exact ⟨⟨a, hab⟩, Or.inl rfl, by simp⟩
      · have hya : y ≠ a := fun h ↦ hV_sub hyV (Or.inl h)
        have hyb : y ≠ b := fun h ↦ hV_sub hyV (Or.inr h)
        exact ⟨⟨y, hyb⟩, Or.inr hyV, by simp [hya]⟩
  have hbV_conn : IsPreconnected (insert b V) := hbV_eq ▸ hpre_conn.image ψ hψ_cont.continuousOn
  have haU_notsub : ¬ (insert a U).Subsingleton := by
    intro hs
    obtain ⟨u, huU⟩ := hU_ne
    exact hU_sub huU (Or.inl (hs (Or.inr huU) (Or.inl rfl)))
  have hbV_notsub : ¬ (insert b V).Subsingleton := by
    intro hs
    obtain ⟨v, hvV⟩ := hV_ne
    exact hV_sub hvV (Or.inr (hs (Or.inr hvV) (Or.inl rfl)))
  have hdis_ins : Disjoint (insert a U) (insert b V) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    rcases hz1 with rfl | hzU <;> rcases hz2 with heq | hzV
    · exact hab heq
    · exact hV_sub hzV (Or.inl rfl)
    · exact hU_sub hzU (Or.inr heq)
    · exact Set.disjoint_left.mp hUV_dis hzU hzV
  exact (BiconnectedSpace.subsingleton_or_subsingleton haU_conn hbV_conn hdis_ins).elim
    haU_notsub hbV_notsub

/-- A biconnected space with at most three points and no dispersion point is completely normal. -/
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
    exact (specAdj_of_isPreconnected_pair (hs_eq ▸ hs_conn)).elim hnot_yx hnot_xy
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

omit [TopologicalSpace X] in
private theorem finite_of_compl_pair_subsingleton {a b : X}
    (hsub : (({a, b} : Set X)ᶜ).Subsingleton) : Finite X := by
  have huniv : (univ : Set X).Finite := by
    have hEq : (univ : Set X) = {a, b} ∪ ({a, b} : Set X)ᶜ := (union_compl_self _).symm
    rw [hEq]
    exact ((finite_singleton b).insert a).union hsub.finite
  exact Set.finite_univ_iff.mp huniv

/-! ### Main theorems -/

/-- Every non-T₁, biconnected space without a dispersion point is finite. -/
theorem finite_of_not_t1_biconnected_not_dispersion
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) : Finite X := by
  obtain ⟨a, b, hab, hbcl⟩ := exists_non_t1_pair hnt1
  exact finite_of_compl_pair_subsingleton
    (compl_pair_subsingleton_of_not_t1_pair hndisp hab hbcl)

/-- Every non-T₁, biconnected space without a dispersion point is completely normal. -/
theorem completelyNormalSpace_of_not_t1_biconnected_not_dispersion
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) :
    CompletelyNormalSpace X := by
  obtain ⟨a, b, hab, hbcl⟩ := exists_non_t1_pair hnt1
  exact completelyNormalSpace_of_compl_pair_subsingleton hndisp
    (compl_pair_subsingleton_of_not_t1_pair hndisp hab hbcl)

/-- Every non-T₁, biconnected space without a dispersion point has at most three points. -/
theorem card_le_three_of_not_t1_biconnected_not_dispersion
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) :
    Nat.card X ≤ 3 := by
  classical
  obtain ⟨a, b, hab, hbcl⟩ := exists_non_t1_pair hnt1
  have hsub := compl_pair_subsingleton_of_not_t1_pair hndisp hab hbcl
  have hfin : Finite X := finite_of_compl_pair_subsingleton hsub
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card]
  by_cases hne : (({a, b} : Set X)ᶜ).Nonempty
  · obtain ⟨c, hc⟩ := hne
    have hcov : (Finset.univ : Finset X) ⊆ {a, b, c} := by
      intro x _
      by_cases hx : x ∈ ({a, b} : Set X)
      · rcases hx with rfl | rfl <;> simp
      · have hxc : x = c := hsub hx hc
        simp [hxc]
    calc
      Fintype.card X = (Finset.univ : Finset X).card := rfl
      _ ≤ ({a, b, c} : Finset X).card := Finset.card_le_card hcov
      _ ≤ 3 := by
        calc
          ({a, b, c} : Finset X).card ≤ ({b, c} : Finset X).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({c} : Finset X).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
  · have hcov : (Finset.univ : Finset X) ⊆ {a, b} := by
      intro x _
      by_contra hx
      exact hne ⟨x, fun h ↦ by rcases h with rfl | rfl <;> exact hx (by simp)⟩
    calc
      Fintype.card X = (Finset.univ : Finset X).card := rfl
      _ ≤ ({a, b} : Finset X).card := Finset.card_le_card hcov
      _ ≤ 2 := by
        calc
          ({a, b} : Finset X).card ≤ ({b} : Finset X).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      _ ≤ 3 := by omega

/-- Every non-T₁, biconnected space without a dispersion point has exactly three points. -/
theorem card_eq_three_of_not_t1_biconnected_not_dispersion
    (hnt1 : ¬ T1Space X) [BiconnectedSpace X] (hndisp : ¬ HasDispersionPoint X) :
    Nat.card X = 3 := by
  classical
  obtain ⟨a, b, hab, hbcl⟩ := exists_non_t1_pair hnt1
  have hsub := compl_pair_subsingleton_of_not_t1_pair hndisp hab hbcl
  have hle : Nat.card X ≤ 3 :=
    card_le_three_of_not_t1_biconnected_not_dispersion hnt1 hndisp
  have hfin : Finite X := finite_of_compl_pair_subsingleton hsub
  let := Fintype.ofFinite X
  have hne : (({a, b} : Set X)ᶜ).Nonempty := by
    by_contra hemp
    have hEq : ({a}ᶜ : Set X) = {b} := by
      ext x
      simp only [mem_compl_iff, mem_singleton_iff]
      constructor
      · intro hxa
        by_contra hxb
        exact hemp ⟨x, fun h ↦ by rcases h with rfl | rfl <;> contradiction⟩
      · rintro rfl
        exact hab.symm
    exact hndisp ⟨⟨a, hEq ▸ isTotallyDisconnected_singleton⟩⟩
  obtain ⟨c, hc⟩ := hne
  have hca : c ≠ a := fun h ↦ hc (by simp [h])
  have hcb : c ≠ b := fun h ↦ hc (by simp [h])
  have hge : 3 ≤ Nat.card X := by
    rw [Nat.card_eq_fintype_card]
    have hcard : ({a, b, c} : Finset X).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcb.symm]
      · simp [hab, hca.symm]
    rw [← hcard]
    exact Finset.card_le_univ _
  omega

end TopologyByExample
