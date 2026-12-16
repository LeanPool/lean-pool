/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

/-! # Obstructions to higher secant chordality -/

@[expose] public section

namespace ChoeJung2502

/-- Subset `C` of vertices forming a clique in `G` (`arXiv:2502.20987v2`, Section 1, p. 1 &
Section 2.3, p. 9): every pair of distinct vertices in `C` is adjacent in `G`. -/
def IsClique {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ C → v ∈ C → u ≠ v → G.Adj u v

/-- Independent (edgeless) vertex subset `I` in `G` (`arXiv:2502.20987v2`, Section 1, p. 2,
corresponding to an induced copy of `\overline{K_{|I|}}`). -/
def IsIndepSet {n : ℕ} (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  ∀ ⦃u v : Fin n⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- Vertex subset `W` is a union of `q` cliques in `G` (`arXiv:2502.20987v2`, Definition 1.1 &
Definition 4.6(1), pp. 2, 15; equivalent to proper `q`-colorability of the complement of `G[W]`,
verified in `sanity_cliqueCoverable_iff_complColorable`). -/
def IsCliqueCoverable {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (W : Finset (Fin n)) : Prop :=
  ∃ f : Fin q → Finset (Fin n),
    (∀ i : Fin q, IsClique G (f i)) ∧ W = Finset.biUnion Finset.univ f

/-- Induced subgraph `G[W]` belongs to `\mathcal F_{q,1}` (`arXiv:2502.20987v2`, Definition 1.1(1)
& Definition 4.6(1), pp. 2, 15): `G[W] ≠ \overline{K_{q+1}}`, `W` is not a union of `q` cliques in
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

/-- Induced subgraph `G[T]` belongs to `\mathcal F_{q,2}` (`arXiv:2502.20987v2`, Definition 1.1(2)
& Definition 4.6(2), pp. 2, 15): `G[T] ≅ H ⊔ \overline{K_{q-j}}` for some `1 ≤ j ≤ q`, where `G[S]`
is elementary bipartite on `2j + 2` vertices, `G[I] ≅ \overline{K_{q-j}}`, and there are no edges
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
  3 ≤ m ∧ ∃ v : Fin m → Fin n, Function.Injective v ∧
    ∀ i j : Fin m, G.Adj (v i) (v j) ↔
      (j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m)

/-- Standard cycle graph `C_m` on `Fin m` (`arXiv:2502.20987v2`, Notation 2.1(5), p. 7). -/
def cycleGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ (j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m)
  symm := ⟨fun _ _ h ↦ ⟨Ne.symm h.1, Or.symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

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
