/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted Defs.lean to the pinned Mathlib imports.
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.TypeStar

/-! # Hypercube graphs, average degree, and subdivision containment -/

@[expose] public section

namespace KimLiu2401

/-- The `d`-dimensional hypercube `Q_d` on vertex set `{0, 1}^d` (`Fin d → Bool`), where two
vertices are adjacent iff they differ in exactly one coordinate
(`arXiv:2401.15403`, Section 1.3). -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i).card = 1
  symm := ⟨fun _ _ h ↦
    (congrArg Finset.card (Finset.filter_congr fun _ _ ↦ ne_comm)).trans h⟩
  loopless := ⟨fun _ h ↦
    let ⟨_, hi⟩ := Finset.card_pos.mp (h.symm ▸ Nat.zero_lt_one)
    (Finset.mem_filter.mp hi).2 rfl⟩

/-- The average degree `d(G) = 2|E(G)| / |V(G)|` of a finite graph `G` on `Fin n`
(`arXiv:2401.15403`, Section 2.1). -/
noncomputable def avgDegree {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Classical.decRel G.Adj
  (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ)

/-- A graph `G` contains a subdivision of `H` (denoted `TH ⊆ G` in `arXiv:2401.15403`,
Section 1, p. 1) if there is an injective map `f : W → V` of branch vertices and, for each
edge `{u, v}` of `H`, a simple path `P u v` in `G` between `f u` and `f v` (with
`P v u = (P u v).reverse`) whose internal vertices are disjoint from all branch vertices
and from the internal vertices of every path assigned to any other edge of `H`. -/
def ContainsSubdivision {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ (f : W → V) (P : ∀ u v : W, H.Adj u v → G.Walk (f u) (f v)),
    Function.Injective f ∧
    (∀ u v (h : H.Adj u v), (P u v h).IsPath) ∧
    (∀ u v (h : H.Adj u v), P v u h.symm = (P u v h).reverse) ∧
    (∀ u v (h : H.Adj u v) (w : W), f w ∈ (P u v h).support → w = u ∨ w = v) ∧
    (∀ u₁ v₁ (h₁ : H.Adj u₁ v₁) u₂ v₂ (h₂ : H.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ x ∈ (P u₁ v₁ h₁).support, x ∈ (P u₂ v₂ h₂).support →
        (x = f u₁ ∨ x = f v₁) ∧ (x = f u₂ ∨ x = f v₂))

/-- The open problem in Section 1.3 (Related work) of Kim, Liu, Tang, Wang, Yang, and Yang
(`arXiv:2401.15403`): does there exist `q(d) = o(d 2^d)` such that for every `d ∈ ℕ`, every
finite nonempty simple graph `G` with average degree at least `q(d)` contains a subdivision
of the `d`-dimensional hypercube `Q_d`? -/
def HypercubeSubdivisionProblem : Prop :=
  ∃ q : ℕ → ℝ,
    Asymptotics.IsLittleO Filter.atTop q (fun d : ℕ ↦ (d : ℝ) * (2 : ℝ) ^ d) ∧
    ∀ d : ℕ, ∀ (n : ℕ), 0 < n → ∀ G : SimpleGraph (Fin n),
      q d ≤ avgDegree G →
      ContainsSubdivision G (hypercube d)

end KimLiu2401
