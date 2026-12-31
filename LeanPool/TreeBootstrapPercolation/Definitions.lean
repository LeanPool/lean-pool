/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Modified for Lean Pool's toolchain and module layout.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat

/-! # Graph bootstrap percolation and its running time -/

@[expose] public section

namespace FMS2311C83

universe u v

/-- Single round of the `H`-bootstrap percolation process on a finite simple graph `G`
(`arXiv:2311.18786v2`, Section 1, PDF p. 1): keeps all edges of `G` and adds every missing edge
`{u, v}` whose addition strictly increases `n_H` (`SimpleGraph.copyCount`, the number of unlabelled
subgraphs isomorphic to `H`). -/
noncomputable def bootstrapStep {W : Type u} {V : Type v} [inst : Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel
    (fun u v => G.copyCount H < (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).copyCount H)

/-- Graph `G_i` at round `i` of the `H`-bootstrap percolation process starting from `G_0 = G`
(`arXiv:2311.18786v2`, Section 1, PDF p. 1). -/
noncomputable def bootstrapIter {W : Type u} {V : Type v} [inst : Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  Nat.rec G (fun _ graph => bootstrapStep H graph) i

/-- Running time `τ_H(G) := min {i ∈ ℕ : G_i = G_{i+1}}` of the `H`-bootstrap percolation process
on `G` (`arXiv:2311.18786v2`, Section 1, PDF p. 1). -/
noncomputable def runningTime {W : Type u} {V : Type v} [inst : Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : ℕ :=
  sInf {i | bootstrapIter H G i = bootstrapIter H G (i + 1)}

/-- Maximum running time `M_H(n) := max_{|V(G)| = n} τ_H(G)` over all `n`-vertex simple graphs
(`arXiv:2311.18786v2`, Definition 1.1, PDF p. 2). -/
noncomputable def maxRuntime {W : Type u} (H : SimpleGraph W) (n : ℕ) : ℕ :=
  sSup (Set.range (fun G : SimpleGraph (Fin n) => runningTime H G))

/-- Conjecture 8.3 (`arXiv:2311.18786v2`, Section 8.1, PDF p. 24; *J. Combin. Theory Ser. B* 172,
2025, pp. 44–79) of David Fabian, Patrick Morris, and Tibor Szabó: for all `t ∈ ℕ` and all
sufficiently large `n ∈ ℕ`, `M_T(n) ≤ t - 1` for every `t`-vertex tree `T`. -/
def TreeBootstrapConjecture : Prop :=
  ∀ t : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∀ T : SimpleGraph (Fin t), T.IsTree → maxRuntime T n ≤ t - 1

end FMS2311C83
