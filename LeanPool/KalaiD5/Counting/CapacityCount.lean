/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Push

/-!
# The capacity count on a graph

`KalaiD5.ncard_add_five_le_of_supportBound`: let `G` be a simple graph on a finite type `V` with
`t = |V| ≤ 10` and `S ⊆ V` nonempty such that
* (i) every member of `S` has at least four neighbours;
* (ii) adjacent members of `S` have no common neighbour;
* (iii) a connected `K ⊆ S` with `3 ≤ |K|` satisfies `|K| + 5 ≤ t`, and `|K| + 6 ≤ t` if some
  `b ∈ S \ K` is adjacent to no member of `K`;
* (iv) every `s ∈ S` has a tetrahedral neighbour `τ`: `τ ≠ s`, `τ` is not adjacent to `s`, and
  `s`, `τ` have no common neighbour if `τ ∈ S`.

Then `|S| + 5 ≤ t`. The statement is a generic finite lemma with no geometric content; the
hypotheses are discharged at the actual prism graph in the proof of the source-capacity bound. All
counts are in `ℕ` and no subtraction occurs in the statement.
-/

@[expose] public section

open SimpleGraph Set

namespace KalaiD5

variable {V : Type*}

namespace CapacityCount

/-- In a connected induced graph, a member has a neighbour among the members if there is another. -/
private theorem exists_adj_of_connected {G : SimpleGraph V} {K : Set V} (hK : (G.induce
    K).Connected)
    {u v : V} (hu : u ∈ K) (hv : v ∈ K) (huv : u ≠ v) : ∃ x ∈ K, G.Adj u x := by
  obtain ⟨p⟩ := hK.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  have hp : ¬ p.Nil := Walk.not_nil_of_ne (fun h ↦ huv (congrArg Subtype.val h))
  exact ⟨p.snd.val, p.snd.property, Walk.adj_snd hp⟩

/-- A maximal connected subset `K` of `S'` through `v` absorbs every connected subset of `S'` that
it meets. -/
private theorem exists_absorbing [Finite V] (G : SimpleGraph V) {S' : Set V} {v : V} (hv : v ∈ S') :
    ∃ K ⊆ S', v ∈ K ∧ (G.induce K).Connected ∧
      ∀ L ⊆ S', (G.induce L).Connected → (K ∩ L).Nonempty → L ⊆ K := by
  have hfin : {K : Set V | K ⊆ S' ∧ v ∈ K ∧ (G.induce K).Connected}.Finite := Set.toFinite _
  have h1 : (G.induce ({v} : Set V)).Connected := by
    have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
    exact Connected.of_subsingleton
  obtain ⟨K, hK⟩ := hfin.exists_maximal ⟨{v}, by simpa using hv, rfl, h1⟩
  refine ⟨K, hK.prop.1, hK.prop.2.1, hK.prop.2.2, fun L hLS hL hKL ↦ ?_⟩
  have hc : (G.induce (K ∪ L)).Connected :=
    induce_union_connected hK.prop.2.2.preconnected hL.preconnected hKL
  have := hK.le_of_ge ⟨union_subset hK.prop.1 hLS, Or.inl hK.prop.2.1, hc⟩ subset_union_left
  exact subset_union_right.trans this

/-- A member of `S'` adjacent to a member of an absorbing set `K ⊆ S'` lies in `K`. -/
private theorem mem_of_absorbing {G : SimpleGraph V} {S' K : Set V}
    (habs : ∀ L ⊆ S', (G.induce L).Connected → (K ∩ L).Nonempty → L ⊆ K) {k x : V}
    (hk : k ∈ K) (hKS : K ⊆ S') (hx : x ∈ S') (hkx : G.Adj k x) : x ∈ K :=
  habs {k, x} (insert_subset (hKS hk) (singleton_subset_iff.2 hx))
    (induce_pair_connected_of_adj hkx) ⟨k, hk, mem_insert _ _⟩ (mem_insert_of_mem _ rfl)

/-- Across an edge `uv` with disjoint neighbourhoods, at least four neighbours lie in `S'`, when
`S'` has exactly four outside nodes. -/
private theorem four_le_ncard_inter [Finite V] {G : SimpleGraph V} {S' : Set V}
    (hO : (S'ᶜ).ncard = 4) {u v : V} (hu : 4 ≤ (G.neighborSet u).ncard)
    (hv : 4 ≤ (G.neighborSet v).ncard) (hdisj : Disjoint (G.neighborSet u) (G.neighborSet v)) :
    4 ≤ ((G.neighborSet u ∪ G.neighborSet v) ∩ S').ncard := by
  have h1 := ncard_union_eq hdisj (toFinite _) (toFinite _)
  have h2 := ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet u ∪ G.neighborSet v) S'
    (toFinite _)
  have h3 : ((G.neighborSet u ∪ G.neighborSet v) \ S').ncard ≤ 4 :=
    hO ▸ ncard_le_ncard (fun x hx ↦ hx.2) (toFinite _)
  omega

end CapacityCount

open CapacityCount in
/-- **The capacity count**. Let `G` be a simple graph on a finite type `V`
with at most ten vertices and `S` a nonempty set of vertices such that (`hdeg`) each member of `S`
has at least four neighbours, (`htri`) adjacent members of `S` have no common neighbour, (`hsupp`)
every connected `K ⊆ S` with `3 ≤ |K|` satisfies `|K| + 5 ≤ |V|`, and `|K| + 6 ≤ |V|` if some
`b ∈ S \ K` is adjacent to no member of `K`, and (`htet`) every `s ∈ S` has a tetrahedral neighbour
`τ`. Then `|S| + 5 ≤ |V|`. -/
theorem ncard_add_five_le_of_supportBound [Finite V] (G : SimpleGraph V) (S : Set V)
    (hdeg : ∀ s ∈ S, 4 ≤ (G.neighborSet s).ncard)
    (htri : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ x, G.Adj u x → ¬ G.Adj v x)
    (hsupp : ∀ K ⊆ S, 3 ≤ K.ncard → (G.induce K).Connected →
      K.ncard + 5 ≤ Nat.card V ∧
        ∀ b ∈ S, b ∉ K → (∀ k ∈ K, ¬ G.Adj b k) → K.ncard + 6 ≤ Nat.card V)
    (htet : ∀ s ∈ S, ∃ τ, τ ≠ s ∧ ¬ G.Adj s τ ∧ (τ ∈ S → ∀ x, G.Adj s x → ¬ G.Adj τ x))
    (ht : Nat.card V ≤ 10) (hS : S.Nonempty) :
    S.ncard + 5 ≤ Nat.card V := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨τ₀, hτ₀, hτ₀', -⟩ := htet s₀ hs₀
  -- t ≥ 6: s₀, its four neighbours and τ₀
  have h6 : 6 ≤ Nat.card V := by
    have h := ncard_le_ncard (subset_univ (insert s₀ (insert τ₀ (G.neighborSet s₀)))) (toFinite _)
    rw [ncard_univ, ncard_insert_of_notMem,
      ncard_insert_of_notMem (show τ₀ ∉ G.neighborSet s₀ from hτ₀')] at h
    · have := hdeg s₀ hs₀; omega
    · rintro (h | h)
      · exact hτ₀ h.symm
      · exact G.irrefl h
  by_contra hlt
  rw [not_le] at hlt
  -- retain t - 4 members of S; four outside nodes remain
  obtain ⟨S', hS'S, hS'⟩ := exists_subset_card_eq (s := S) (n := Nat.card V - 4) (by omega)
  have hO : (S'ᶜ).ncard = 4 := by
    have := ncard_add_ncard_compl S'
    omega
  have hdisj : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → Disjoint (G.neighborSet u) (G.neighborSet v) :=
    fun u hu v hv huv ↦ Set.disjoint_left.2 fun x hxu hxv ↦ htri u hu v hv huv x hxu hxv
  -- a nontrivial component has at least four members
  have hbig : ∀ K ⊆ S', (∀ L ⊆ S', (G.induce L).Connected → (K ∩ L).Nonempty → L ⊆ K) →
      ∀ u ∈ K, ∀ u' ∈ S', G.Adj u u' → 4 ≤ K.ncard := by
    intro K hKS habs u hu u' hu' huu'
    have hu'K : u' ∈ K := mem_of_absorbing habs hu hKS hu' huu'
    have h4 := four_le_ncard_inter hO (hdeg u (hS'S (hKS hu))) (hdeg u' (hS'S hu'))
      (hdisj u (hS'S (hKS hu)) u' (hS'S hu') huu')
    refine h4.trans (ncard_le_ncard ?_ (toFinite _))
    rintro x ⟨hx | hx, hxS⟩
    · exact mem_of_absorbing habs hu hKS hxS hx
    · exact mem_of_absorbing habs hu'K hKS hxS hx
  by_cases hiso : ∃ B ∈ S', ∀ x ∈ S', ¬ G.Adj B x
  · -- an isolated retained B: its neighbours are the four outside nodes
    obtain ⟨B, hB, hBiso⟩ := hiso
    have hNB : G.neighborSet B = S'ᶜ := by
      refine eq_of_subset_of_ncard_le (fun x hx hxS ↦ hBiso x hxS hx) ?_ (toFinite _)
      rw [hO]; exact hdeg B (hS'S hB)
    obtain ⟨τ, hτB, hBτ, hτN⟩ := htet B (hS'S hB)
    have hτ : τ ∈ S' := by
      by_contra h
      exact hBτ (by rw [← mem_neighborSet, hNB]; exact h)
    have hτN' := hτN (hS'S hτ)
    have hNτ : G.neighborSet τ ⊆ S' := fun x hx ↦ by
      by_contra hxS
      have : G.Adj B x := by rw [← mem_neighborSet, hNB]; exact hxS
      exact hτN' x this hx
    obtain ⟨K, hKS, hτK, hK, habs⟩ := exists_absorbing G hτ
    have hNK : insert τ (G.neighborSet τ) ⊆ K := insert_subset hτK fun x hx ↦
      mem_of_absorbing habs hτK hKS (hNτ hx) hx
    have h5 : 5 ≤ K.ncard := by
      have := ncard_le_ncard hNK (toFinite _)
      rw [ncard_insert_of_notMem (show τ ∉ G.neighborSet τ from G.irrefl)] at this
      have := hdeg τ (hS'S hτ); omega
    have hBK : B ∉ K := fun hBK ↦ by
      obtain ⟨x, hx, hBx⟩ := exists_adj_of_connected hK hBK hτK hτB.symm
      exact hBiso x (hKS hx) hBx
    have := (hsupp K (hKS.trans hS'S) (by omega) hK).2 B (hS'S hB) hBK
      fun k hk ↦ hBiso k (hKS hk)
    omega
  · -- no isolated retained node: S' is connected, against the support bound
    push Not at hiso
    have hne : S'.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨u, hu⟩ := hne
    obtain ⟨K, hKS, huK, hK, habs⟩ := exists_absorbing G hu
    have hall : S' ⊆ K := by
      intro v hv
      by_contra hvK
      obtain ⟨K', hK'S, hvK', hK', habs'⟩ := exists_absorbing G hv
      have hdis : Disjoint K K' := Set.disjoint_left.2 fun y hyK hyK' ↦
        hvK (habs K' hK'S hK' ⟨y, hyK, hyK'⟩ hvK')
      obtain ⟨u', hu', huu'⟩ := hiso u hu
      obtain ⟨v', hv', hvv'⟩ := hiso v hv
      have h1 := hbig K hKS habs u huK u' hu' huu'
      have h2 := hbig K' hK'S habs' v hvK' v' hv' hvv'
      have h3 := ncard_union_eq hdis (toFinite _) (toFinite _)
      have h4 := ncard_le_ncard (union_subset hKS hK'S) (toFinite _)
      omega
    have hKeq : K = S' := Subset.antisymm hKS hall
    obtain ⟨u', hu', huu'⟩ := hiso u hu
    have h4 := hbig K hKS habs u huK u' hu' huu'
    have := (hsupp S' hS'S (by rw [← hKeq]; omega) (hKeq ▸ hK)).1
    omega

end KalaiD5
