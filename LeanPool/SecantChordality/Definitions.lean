/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-! # Obstructions to higher secant chordality

Lean Pool adapted Le's `Defs.lean` by correcting the clique-cover and obstruction references,
using Mathlib's clique and cycle predicates, and sharing the complement-coloring lemmas here.
-/

@[expose] public section

namespace ChoeJung2502

/-- Subset `C` of vertices forming a clique in `G` (`arXiv:2502.20987v2`, Section 1, p. 1 &
Section 2.3, p. 9): every pair of distinct vertices in `C` is adjacent in `G`. -/
abbrev IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  G.IsClique (C : Set (Fin n))

/-- Independent (edgeless) vertex subset `I` in `G` (`arXiv:2502.20987v2`, Section 1, p. 2,
corresponding to an induced copy of `\overline{K_{|I|}}`). -/
abbrev IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  G.IsIndepSet (I : Set (Fin n))

/-- No two vertices in an independent set are adjacent, including a vertex paired with itself. -/
theorem IsIndepSet.not_adj {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)}
    (h : IsIndepSet G I) {u v : Fin n} (hu : u ∈ I) (hv : v ∈ I) : ¬ G.Adj u v :=
  fun hadj ↦ h hu hv hadj.ne hadj

/-- Independence can be expressed without a distinctness premise because the graph is loopless. -/
theorem isIndepSet_iff {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} :
    IsIndepSet G I ↔ ∀ ⦃u v : Fin n⦄, u ∈ I → v ∈ I → ¬ G.Adj u v :=
  ⟨fun h _ _ ↦ h.not_adj, fun h _ hu _ hv _ ↦ h hu hv⟩

/-- Vertex subset `W` is a union of `q` cliques in `G` (`arXiv:2502.20987v2`, Definition 1.1 &
Definition 4.6(1), pp. 2, 15; equivalent to proper `q`-colorability of the complement of `G[W]`,
proved for positive `q` by `cliqueCoverable_iff_isProperOn`). -/
def IsCliqueCoverable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (W : Finset (Fin n)) : Prop :=
  ∃ f : Fin q → Finset (Fin n),
    (∀ i : Fin q, IsClique G (f i)) ∧ W = Finset.biUnion Finset.univ f

/-- A total map `c : Fin n → Fin k` properly colors the complement of `G` on `S`. -/
def IsProperOn {n k : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (c : Fin n → Fin k) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ S → v ∈ S → u ≠ v → ¬ G.Adj u v → c u ≠ c v

theorem IsProperOn.mono {n k : ℕ} {G : SimpleGraph (Fin n)}
    {S S' : Finset (Fin n)} {c : Fin n → Fin k} (hsub : S' ⊆ S)
    (hc : IsProperOn G S c) : IsProperOn G S' c :=
  fun _ _ hu hv ↦ hc (hsub hu) (hsub hv)

theorem mem_biUnion_univ {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → Finset β} {x : β} (h : x ∈ Finset.biUnion Finset.univ f) :
    ∃ i : α, x ∈ f i := by
  rcases Finset.mem_biUnion.mp h with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- The vertices of `S` assigned to color `i` by `c`. -/
def colorClasses {n k : ℕ} (S : Finset (Fin n)) (c : Fin n → Fin k) (i : Fin k) :
    Finset (Fin n) :=
  S.filter (fun x ↦ c x = i)

theorem IsProperOn.clique_colorClasses {n k : ℕ} {G : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {c : Fin n → Fin k} (hc : IsProperOn G S c) (i : Fin k) :
    IsClique G (colorClasses S c i) := by
  intro u hu v hv huv
  obtain ⟨huS, hcu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvS, hcv⟩ := Finset.mem_filter.mp hv
  by_contra hna
  exact hc huS hvS huv hna (hcu.trans hcv.symm)

theorem biUnion_colorClasses {n k : ℕ} (S : Finset (Fin n)) (c : Fin n → Fin k) :
    Finset.biUnion Finset.univ (colorClasses S c) = S := by
  ext x
  simp only [colorClasses, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨c x, hx, rfl⟩⟩

/-- A positive-size clique cover exists exactly when the complement can be properly colored. -/
theorem cliqueCoverable_iff_isProperOn {n k : ℕ} (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    IsCliqueCoverable G k S ↔ ∃ c : Fin n → Fin k, IsProperOn G S c := by
  constructor
  · rintro ⟨f, hf, hS⟩
    have hex : ∀ x : Fin n, x ∈ S → ∃ i : Fin k, x ∈ f i := fun x hx ↦
      mem_biUnion_univ (hS ▸ hx)
    let c : Fin n → Fin k := fun x ↦
      if hx : x ∈ S then Classical.choose (hex x hx) else ⟨0, hk⟩
    refine ⟨c, ?_⟩
    intro u v hu hv huv hna heq
    have hcu : c u = Classical.choose (hex u hu) := by simp only [c, hu, ↓reduceDIte]
    have hcv : c v = Classical.choose (hex v hv) := by simp only [c, hv, ↓reduceDIte]
    rw [hcu, hcv] at heq
    have hfu : u ∈ f (Classical.choose (hex u hu)) := Classical.choose_spec (hex u hu)
    have hfv : v ∈ f (Classical.choose (hex u hu)) := by
      rw [heq]
      exact Classical.choose_spec (hex v hv)
    exact hna (hf _ hfu hfv huv)
  · rintro ⟨c, hc⟩
    exact ⟨colorClasses S c, hc.clique_colorClasses, (biUnion_colorClasses S c).symm⟩

/-- Induced subgraph `G[W]` belongs to `\mathcal F_{q,1}` (`arXiv:2502.20987v2`, Definition 4.6(1),
p. 15): `G[W] ≠ \overline{K_{q+1}}`, `W` is not a union of `q` cliques in
`G[W]`, and every proper subset `W' ⊂ W` is a union of `q` cliques in `G[W]`. -/
def InducesFq1 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (W : Finset (Fin n)) : Prop :=
  ¬ (W.card = q + 1 ∧ IsIndepSet G W) ∧
    ¬ IsCliqueCoverable G q W ∧
    ∀ ⦃W' : Finset (Fin n)⦄, W' ⊂ W → IsCliqueCoverable G q W'

/-- Graph `G` is `\mathcal F_{q,1}`-free (`arXiv:2502.20987v2`, Section 2.3, p. 9 & Definition 4.6,
p. 15): no induced subgraph of `G` belongs to `\mathcal F_{q,1}`. -/
def IsFq1Free {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ W : Finset (Fin n), ¬ InducesFq1 G q W

/-- Induced subgraph on `U ∪ W` is elementary bipartite with balanced bipartition `U ⊔ W` of size
`(j + 1) + (j + 1) = 2j + 2` (`arXiv:2502.20987v2`, Definition 4.1(1), p. 14): `U` and `W` are
disjoint independent sets of size `j + 1`, and every proper nonempty subset `U' ⊂ U` has strictly
more than `|U'|` neighbors in `W`. -/
def IsElemBipartiteWith {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ)
    (U W : Finset (Fin n)) : Prop :=
  Disjoint U W ∧
    U.card = j + 1 ∧
    W.card = j + 1 ∧
    IsIndepSet G U ∧
    IsIndepSet G W ∧
    ∀ ⦃U' : Finset (Fin n)⦄, U'.Nonempty → U' ⊂ U →
      ∃ N : Finset (Fin n), N ⊆ W ∧ (∀ w ∈ N, ∃ u ∈ U', G.Adj u w) ∧ U'.card < N.card

/-- Induced subgraph `G[S]` is an elementary bipartite graph on `2j + 2` vertices
(`arXiv:2502.20987v2`, Definition 4.1, p. 14). -/
def IsElemBipartite {n : ℕ} (G : SimpleGraph (Fin n)) (j : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ U W : Finset (Fin n), U ∪ W = S ∧ IsElemBipartiteWith G j U W

/-- Induced subgraph `G[T]` belongs to `\mathcal F_{q,2}` (`arXiv:2502.20987v2`, Definition 4.6(2),
p. 15): `G[T] ≅ H ⊔ \overline{K_{q-j}}` for some `1 ≤ j ≤ q`, where `G[S]` is
elementary bipartite on `2j + 2` vertices, `G[I] ≅ \overline{K_{q-j}}`, and there are no edges
between `S` and `I`. -/
def InducesFq2 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (T : Finset (Fin n)) : Prop :=
  ∃ (j : ℕ) (S I : Finset (Fin n)),
    1 ≤ j ∧ j ≤ q ∧
      Disjoint S I ∧
      S ∪ I = T ∧
      IsElemBipartite G j S ∧
      I.card = q - j ∧
      IsIndepSet G I ∧
      ∀ ⦃s x : Fin n⦄, s ∈ S → x ∈ I → ¬ G.Adj s x

/-- Graph `G` is `\mathcal F_{q,2}`-free (`arXiv:2502.20987v2`, Section 2.3, p. 9 & Definition 4.6,
p. 15): no induced subgraph of `G` belongs to `\mathcal F_{q,2}`. -/
def IsFq2Free {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∀ T : Finset (Fin n), ¬ InducesFq2 G q T

/-- Graph `G` contains an induced cycle `C_m` of length `m ≥ 3` (`arXiv:2502.20987v2`, Notation 2.1
& Section 2.3, pp. 7, 9). -/
def HasInducedCycle {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : Prop :=
  3 ≤ m ∧ Nonempty (SimpleGraph.cycleGraph m ↪g G)

/-- Question 7.1 of Choe and Jung (`arXiv:2502.20987v2`, Section 7, PDF p. 26): for every finite
simple graph `G` and every integer `q ≥ 3`, if `G` is `\mathcal F_{q,1}`-, `\mathcal F_{q,2}`-, and
`C_{2q+3}`-free, is `G` necessarily `\mathcal F_{q+1,1}`-free? -/
def SecantChordalStepQuestion : Prop :=
  ∀ (n q : ℕ) (G : SimpleGraph (Fin n)),
    3 ≤ q →
    IsFq1Free G q →
    IsFq2Free G q →
    ¬ HasInducedCycle G (2 * q + 3) →
    IsFq1Free G (q + 1)

end ChoeJung2502

end
