/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1Facts

/-!
# Chiba–Przymusiński–Rudin, Proposition 1: Fact (4)

We continue the proof of Proposition 1 of K. Chiba, T. C. Przymusiński and M. E. Rudin,
*Normality of product spaces and Morita's conjectures*, Topology Appl. 22 (1986), 19–32, in the
setting of `TopologyByExample.OpenProblems.Solutions.Morita.ChibaPrzymusinskiRudin.Prop1Facts`.

**Fact (4).** Let `n` be a natural number, `y ∈ Y`, and `Q` a set of pairs `(x, U)` with `U` open,
`x ∈ U`, `y ∉ U` and the domain of `σ_(x,U)` of size at most `n`. Then `y` is not in the closure
of the union of the sets `V_σ_(x,U)` over `Q`.

The paper only refers to its earlier proofs (of Lemma 1 and Theorem 3) for Fact (4). The proof
here is ours: assuming `y` is in the closure, choose a finite set `L` of coordinates of maximal
size such that `y` is still in the closure of the union over the pairs whose `σ` is defined on
`L`; pick a class of these pairs on which the values on `L` agree; separate `(y, f_q₀)` from the
closure of `V` by `W × B_γ`; and find a pair `q` in the class whose `σ_q` is compatible with
`γ`, a contradiction. Nothing here is claimed to be new.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample.Morita.Prop1Facts

open BingCPR

variable {Y : Type} [TopologicalSpace Y] {V : Set (Y × BingCPR (Pair Y))}

/-- **Fact (4)** of CPR Proposition 1. -/
theorem fact4 (hV : IsOpen V) (hK0 : K0 Y ⊆ V) (hK1 : Disjoint (closure V) (K1 Y)) (n : ℕ)
    (y : Y) (Q : Set (Y × Set Y))
    (hQ : ∀ q ∈ Q, q.1 ∈ q.2 ∧ IsOpen q.2 ∧ (sig V q.1 q.2).domFinset.card ≤ n ∧ y ∉ q.2) :
    y ∉ closure (⋃ q ∈ Q, intV V (sig V q.1 q.2)) := by
  classical
  intro hy
  set s : Y × Set Y → Sig (Pair Y) := fun q ↦ sig V q.1 q.2 with hs
  let QL (L : Finset (Set (Pair Y))) : Set (Y × Set Y) := {q ∈ Q | L ⊆ (s q).domFinset}
  let Good (L : Finset (Set (Pair Y))) : Prop := y ∈ closure (⋃ q ∈ QL L, intV V (s q))
  have hgood0 : Good ∅ := by
    have hQL : QL ∅ = Q := by ext q; simp [QL]
    simpa only [Good, hQL] using hy
  have hcard : ∀ L, Good L → L.card ≤ n := by
    intro L hL
    obtain ⟨q, hq⟩ : (QL L).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [Good, h] at hL
    exact (Finset.card_le_card hq.2).trans (hQ q hq.1).2.2.1
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest (fun k ↦ ∃ L, Good L ∧ L.card = k) n := ⟨_, rfl⟩
  obtain ⟨L, hL, hLm⟩ : ∃ L, Good L ∧ L.card = m :=
    hm ▸ Nat.findGreatest_spec (P := fun k ↦ ∃ L, Good L ∧ L.card = k) (Nat.zero_le n)
      ⟨∅, hgood0, rfl⟩
  have hmax : ∀ a ∉ L, ¬ Good (insert a L) := by
    intro a ha hg
    have h1 := Nat.le_findGreatest (P := fun k ↦ ∃ L, Good L ∧ L.card = k) (hcard _ hg)
      ⟨_, hg, rfl⟩
    rw [Finset.card_insert_of_notMem ha, ← hm] at h1
    omega
  -- Step 2: a class of pairs with the same values on `L`.
  let cls (q : Y × Set Y) : L → Option Bool := fun A ↦ (s q).toFun A
  have hsplit : (⋃ q ∈ QL L, intV V (s q)) =
      ⋃ g : L → Option Bool, ⋃ q ∈ {q ∈ QL L | cls q = g}, intV V (s q) := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨q, hq, hz⟩
      exact ⟨cls q, q, ⟨hq, rfl⟩, hz⟩
    · rintro ⟨g, q, ⟨hq, -⟩, hz⟩
      exact ⟨q, hq, hz⟩
  have hL' : y ∈ closure (⋃ q ∈ QL L, intV V (s q)) := hL
  rw [hsplit, closure_iUnion_of_finite] at hL'
  obtain ⟨g, hg⟩ := mem_iUnion.1 hL'
  set Qs := {q ∈ QL L | cls q = g} with hQs
  obtain ⟨q₀, hq₀⟩ : Qs.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hg
  obtain ⟨hx₀, hU₀, -, hy₀⟩ := hQ q₀ hq₀.1.1
  set p₀ := pair hx₀ hU₀
  have hp₀ : point p₀ ∈ basic (s q₀) := point_mem_basic_sig hV hK0 hK1 hx₀ hU₀
  have hagree : ∀ q ∈ Qs, ∀ A ∈ L, (s q).toFun A = some (ind p₀ A) := by
    intro q hq A hA
    have he : (s q).toFun A = (s q₀).toFun A :=
      (congrFun hq.2 ⟨A, hA⟩).trans (congrFun hq₀.2 ⟨A, hA⟩).symm
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (Sig.mem_domFinset.1 (hq₀.1.2 hA))
    rw [he, hb, point_mem_basic.1 hp₀ A b hb]
  -- Step 3: separate `(y, f_q₀)` from the closure of `V`.
  have hnot : (y, point p₀) ∉ closure V := fun h ↦ disjoint_left.1 hK1 h ⟨p₀, rfl, hy₀⟩
  obtain ⟨W, hW, hyW, γ, hp₀γ, hsub⟩ :=
    exists_prod_subset (isClosed_closure.isOpen_compl.mem_nhds hnot)
  have hΓ : ∀ z ∈ W, γ ∈ gammaSet V z := fun z hz h hh ↦ hsub ⟨hz, hh⟩
  -- Step 4: discard the pairs whose domain meets `dom γ` outside `L`.
  let K := γ.domFinset
  let Q' := {q ∈ Qs | ∀ a ∈ K, a ∈ (s q).domFinset → a ∈ L}
  have hcover : (⋃ q ∈ Qs, intV V (s q)) ⊆
      (⋃ q ∈ Q', intV V (s q)) ∪ ⋃ a ∈ K \ L, ⋃ q ∈ QL (insert a L), intV V (s q) := by
    intro z hz
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
    by_cases h : ∀ a ∈ K, a ∈ (s q).domFinset → a ∈ L
    · exact Or.inl (mem_iUnion₂.2 ⟨q, ⟨hq, h⟩, hzq⟩)
    · push Not at h
      obtain ⟨a, haK, hadom, haL⟩ := h
      refine Or.inr (mem_iUnion₂.2 ⟨a, Finset.mem_sdiff.2 ⟨haK, haL⟩, mem_iUnion₂.2 ⟨q, ?_, hzq⟩⟩)
      exact ⟨hq.1.1, Finset.insert_subset_iff.2 ⟨hadom, hq.1.2⟩⟩
  have hy' : y ∈ closure (⋃ q ∈ Q', intV V (s q)) := by
    have := closure_mono hcover hg
    rw [closure_union, Finset.closure_biUnion] at this
    rcases this with h | h
    · exact h
    · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
      exact absurd h (hmax a (Finset.mem_sdiff.1 ha).2)
  obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 hy' W hW hyW
  obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz
  -- Step 5: `σ_q` is compatible with `γ`, a contradiction.
  refine intV_subset_preV V _ hzq γ (hΓ z hzW) fun A b c hb hc ↦ ?_
  have hAL : A ∈ L := hq.2 A (Sig.mem_domFinset_of_eq_some hc) (Sig.mem_domFinset_of_eq_some hb)
  rw [hagree q hq.1 A hAL] at hb
  rw [← Option.some_injective _ hb]
  exact point_mem_basic.1 hp₀γ A c hc

end TopologyByExample.Morita.Prop1Facts
