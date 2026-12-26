/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Lattice.Nat

/-! # Ordered copies and Ramsey numbers for path powers -/

@[expose] public section

namespace GJJ2401

/-- The `t`-th power `P_n^t` of a monotonically ordered path on `n` vertices (`arXiv:2401.02360v2`,
Section 1, PDF p. 2): on `Fin n` with the standard linear order, `i` and `j` are adjacent iff
`0 < |i - j| ≤ t`, equivalently `i ≠ j ∧ i.val ≤ j.val + t ∧ j.val ≤ i.val + t`. -/
def pathPower (n t : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + t ∧ j.val ≤ i.val + t
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Given vertex-ordered simple graphs `H` on `Fin m` and `G` on `Fin N`, `G` contains an ordered
copy of `H` (`arXiv:2401.02360v2`, Section 1, PDF p. 1) if there exists a strictly order-preserving
map `f : Fin m → Fin N` (`u < v → f u < f v`) carrying edges of `H` to edges of `G`. -/
def ContainsOrderedCopy {m N : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin m → Fin N, StrictMono f ∧ ∀ ⦃u v : Fin m⦄, H.Adj u v → G.Adj (f u) (f v)

/-- `OrderedRamseyProp G H N` holds (`arXiv:2401.02360v2`, Section 1, PDF p. 1) when `N` is a
positive integer (`1 ≤ N`) such that every red/blue edge-colouring of the ordered complete graph on
`Fin N` (represented by its red graph `R : SimpleGraph (Fin N)` and complementary blue graph `Rᶜ`)
contains a red ordered copy of `G` or a blue ordered copy of `H`. -/
def OrderedRamseyProp {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ R : SimpleGraph (Fin N), ContainsOrderedCopy G R ∨ ContainsOrderedCopy H Rᶜ

/-- The ordered Ramsey number `R_<(G, H)` (`arXiv:2401.02360v2`, Section 1, PDF p. 1): the smallest
positive integer `N` satisfying `OrderedRamseyProp G H N`. Since `{N | OrderedRamseyProp G H N}`
always contains `(m + n).choose m ≥ 1`, `sInf` is taken over a nonempty set for all `G` and `H`. -/
noncomputable def orderedRamseyNumber {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) : ℕ :=
  sInf {N : ℕ | OrderedRamseyProp G H N}

/-- Problem 4.1 of Girão, Janzer, and Janzer (*Combinatorica* 46(4):27, 2026; `arXiv:2401.02360v2`,
Section 4, PDF p. 11; restated as Problem 5 in M. Balko, *A Survey on Ordered Ramsey Numbers*,
2026, Section 2.2): is `R_<(P_n^t, P_n^t) = n^{2+o(1)}` as `n → ∞` for every fixed `t ≥ 1`?
Stated in exact correspondence with Theorem 1.1 (`R_<(P_n^t, P_n^t) ≤ C n^{4+ε}`): for every
positive integer `t ≥ 1` and real `ε > 0`, there exists `C > 0` such that for all positive integers
`n ≥ 1`, `R_<(P_n^t, P_n^t) ≤ C * n ^ (2 + ε)`. -/
def PathPowerQuadraticProblem : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (orderedRamseyNumber (pathPower n t) (pathPower n t) : ℝ) ≤ C * (n : ℝ) ^ (2 + ε)

end GJJ2401
