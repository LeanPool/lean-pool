/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Adapted from PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
at a83cc06f548cf3e81555fba2de928e8d66fbe8e5 (Apache-2.0).
Imports and scope adjusted for the crossing bounds.
See the source and attribution links in the project entry.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Minor models and their composition

## References

* Sariel Har-Peled, Kent Quanrud, *Notes on Approximation Algorithms for Polynomial-Expansion
  and Low-Density Graphs*, arXiv:1603.03098 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section MinorModel

variable {U W V : Type*}

/-- Let $H$ be a simple graph on $W$ and $G$ a simple graph on $V$. A family of vertex subsets
$B \colon W \to \mathcal{P}(V)$ is a *minor model* of $H$ in $G$ if every branch set $B(u)$ is
nonempty and induces a connected subgraph of $G$, the branch sets are pairwise disjoint, and every
edge $u \sim_H v$ is witnessed by at least one edge of $G$ between $B(u)$ and $B(v)$. -/
def IsMinorModel (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) : Prop :=
  (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
    Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
    ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y

@[grind =]
lemma isMinorModel_iff (H : SimpleGraph W) (G : SimpleGraph V) (B : W → Set V) :
    IsMinorModel H G B ↔
      (∀ u, (B u).Nonempty) ∧ (∀ u, (G.induce (B u)).Connected) ∧
        Pairwise (fun u v ↦ Disjoint (B u) (B v)) ∧
        ∀ ⦃u v : W⦄, H.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y := Iff.rfl

/-- Every branch set in a minor model is nonempty. -/
theorem IsMinorModel.nonempty {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (B u).Nonempty :=
  h.1 u

/-- Every branch set in a minor model induces a connected subgraph of the host graph. -/
theorem IsMinorModel.connected {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) (u : W) : (G.induce (B u)).Connected :=
  h.2.1 u

/-- Distinct vertices have disjoint branch sets in any minor model. -/
theorem IsMinorModel.disjoint {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hne : u ≠ v) : Disjoint (B u) (B v) :=
  h.2.2.1 hne

/-- Every edge of the pattern graph is witnessed by an edge between the corresponding branch sets
in the host graph. -/
theorem IsMinorModel.exists_adj {H : SimpleGraph W} {G : SimpleGraph V} {B : W → Set V}
    (h : IsMinorModel H G B) {u v : W} (hadj : H.Adj u v) :
    ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y :=
  h.2.2.2 hadj

/-- A simple graph $H$ on $W$ is a *minor* of a simple graph $G$ on $V$ if there exists a connected
branch-set minor model $B \colon W \to \mathcal{P}(V)$ of $H$ in $G$. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, IsMinorModel H G B

/-- Unfolding characterization of `SimpleGraph.IsMinor`. -/
@[simp, grind =]
lemma isMinor_iff (H : SimpleGraph W) (G : SimpleGraph V) :
    IsMinor H G ↔ ∃ B : W → Set V, IsMinorModel H G B := Iff.rfl

/-- An injective map preserving adjacency exhibits the domain graph as a minor of the codomain
graph via singleton branch sets. -/
theorem IsMinor.of_injective_of_adj {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (hf : Function.Injective f) (hadj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v)) :
    IsMinor H G := by
  refine ⟨fun u ↦ {f u}, fun u ↦ Set.singleton_nonempty (f u), fun u ↦ ?_, ?_, ?_⟩
  · rw [connected_iff]
    exact ⟨Preconnected.of_subsingleton, ⟨⟨f u, Set.mem_singleton (f u)⟩⟩⟩
  · intro u v hne
    exact Set.disjoint_singleton.mpr (hf.ne hne)
  · intro u v huv
    exact ⟨f u, Set.mem_singleton (f u), f v, Set.mem_singleton (f v), hadj huv⟩

/-- Reflexivity of the graph minor relation: every simple graph is a minor of itself. -/
@[refl]
theorem IsMinor.refl (G : SimpleGraph V) : IsMinor G G :=
  IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ h

private lemma reachable_biUnion_of_walk {H : SimpleGraph W} {G : SimpleGraph V}
    {A : Set W} {B : W → Set V} (hB : IsMinorModel H G B)
    {a₁ a₂ : A} (p : (H.induce A).Walk a₁ a₂)
    {x y : V} (hx : x ∈ B a₁.val) (hy : y ∈ B a₂.val) :
    (G.induce (⋃ w ∈ A, B w)).Reachable
      ⟨x, Set.mem_biUnion a₁.property hx⟩ ⟨y, Set.mem_biUnion a₂.property hy⟩ := by
  induction p generalizing x with
  | @nil u =>
    exact ((hB.connected u.val).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map
      (G.induceHomOfLE (Set.subset_biUnion_of_mem u.property)).toHom
  | @cons u v z hadj q ih =>
    obtain ⟨x', hx', y', hy', hadjG⟩ := hB.exists_adj hadj
    have h₁ : (G.induce (⋃ w ∈ A, B w)).Reachable
        ⟨x, Set.mem_biUnion u.property hx⟩ ⟨x', Set.mem_biUnion u.property hx'⟩ :=
      ((hB.connected u.val).preconnected ⟨x, hx⟩ ⟨x', hx'⟩).map
        (G.induceHomOfLE (Set.subset_biUnion_of_mem u.property)).toHom
    have h₂ : (G.induce (⋃ w ∈ A, B w)).Adj
        ⟨x', Set.mem_biUnion u.property hx'⟩ ⟨y', Set.mem_biUnion v.property hy'⟩ := hadjG
    exact (h₁.trans h₂.reachable).trans (ih hy' hy)

/-- The union of branch sets `⋃ w ∈ A, B w` over any connected induced subgraph `H[A]` induces a
connected subgraph of `G`. -/
theorem IsMinorModel.connected_biUnion {H : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set V} (hB : IsMinorModel H G B) {A : Set W} (hA : (H.induce A).Connected) :
    (G.induce (⋃ w ∈ A, B w)).Connected := by
  rw [connected_iff]
  obtain ⟨⟨w₀, hw₀⟩⟩ := hA.nonempty
  obtain ⟨x₀, hx₀⟩ := hB.nonempty w₀
  refine ⟨fun ⟨x, hxC⟩ ⟨y, hyC⟩ ↦ ?_, ⟨⟨x₀, Set.mem_biUnion hw₀ hx₀⟩⟩⟩
  rcases Set.mem_iUnion₂.mp hxC with ⟨w₁, hw₁, hx⟩
  rcases Set.mem_iUnion₂.mp hyC with ⟨w₂, hw₂, hy⟩
  obtain ⟨p⟩ := hA.preconnected ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
  exact reachable_biUnion_of_walk hB p hx hy

/-- Composition of minor models: if `A` models `F` in `H` and `B` models `H` in `G`, then
`u ↦ ⋃ w ∈ A u, B w` models `F` in `G`. -/
theorem IsMinorModel.comp {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    {A : U → Set W} {B : W → Set V} (hA : IsMinorModel F H A) (hB : IsMinorModel H G B) :
    IsMinorModel F G (fun u ↦ ⋃ w ∈ A u, B w) := by
  refine ⟨fun u ↦ ?_, fun u ↦ hB.connected_biUnion (hA.connected u), fun u₁ u₂ hne ↦ ?_,
    fun {_ _} hadjF ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hA.nonempty u
    obtain ⟨x, hx⟩ := hB.nonempty w
    exact ⟨x, Set.mem_biUnion hw hx⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Set.mem_iUnion₂.mp hx₁ with ⟨w₁, hw₁, hxw₁⟩
    rcases Set.mem_iUnion₂.mp hx₂ with ⟨w₂, hw₂, hxw₂⟩
    by_cases hw : w₁ = w₂
    · subst hw
      exact Set.disjoint_left.mp (hA.disjoint hne) hw₁ hw₂
    · exact Set.disjoint_left.mp (hB.disjoint hw) hxw₁ hxw₂
  · obtain ⟨w₁, hw₁, w₂, hw₂, hadjH⟩ := hA.exists_adj hadjF
    obtain ⟨x, hx, y, hy, hadjG⟩ := hB.exists_adj hadjH
    exact ⟨x, Set.mem_biUnion hw₁ hx, y, Set.mem_biUnion hw₂ hy, hadjG⟩

/-- Transitivity of the graph minor relation: if $F$ is a minor of $H$ and $H$ is a minor of $G$,
then $F$ is a minor of $G$, witnessed by taking connected unions of branch sets. -/
@[trans]
theorem IsMinor.trans {F : SimpleGraph U} {H : SimpleGraph W} {G : SimpleGraph V}
    (hFH : IsMinor F H) (hHG : IsMinor H G) : IsMinor F G :=
  let ⟨_, hA⟩ := hFH; let ⟨_, hB⟩ := hHG; ⟨_, hA.comp hB⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the left argument. -/
private lemma Iso.isMinor {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) : IsMinor H G :=
  IsMinor.of_injective_of_adj e.injective fun _ _ hadj ↦ e.map_rel_iff.mpr hadj

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the left argument. -/
theorem Iso.isMinor_congr_left {H₁ : SimpleGraph U} {H₂ : SimpleGraph W} {G : SimpleGraph V}
    (e : H₁ ≃g H₂) : IsMinor H₁ G ↔ IsMinor H₂ G :=
  ⟨e.symm.isMinor.trans, e.isMinor.trans⟩

/-- Graph isomorphism invariance of `SimpleGraph.IsMinor` in the right argument. -/
theorem Iso.isMinor_congr_right {H : SimpleGraph U} {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) : IsMinor H G₁ ↔ IsMinor H G₂ :=
  ⟨fun h ↦ h.trans e.isMinor, fun h ↦ h.trans e.symm.isMinor⟩

end MinorModel

end SimpleGraph
