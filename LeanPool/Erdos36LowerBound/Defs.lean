/-
Copyright (c) 2026 The Erdos36LowerBound Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat

/-!
# Core Definitions for Erdős Problem #36 (Minimum Overlap Problem)

`Overlap`, `MaxOverlap`, `M`, and `MinOverlapQuotient` are adapted from
`FormalConjectures/ErdosProblems/36.lean` (copyright 2025 The Formal Conjectures Authors,
Apache 2.0).
-/

@[expose] public section

namespace Erdos36

/--
The number of solutions to the equation $a - b = k$, for $a \in A$ and $b \in B$.
This represents the "overlap" between sets $A$ and $B$ for a given difference $k$.
-/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ := ((A.product B).filter <| fun (a, b) => a - b = k).card

/--
The maximum overlap for a given pair of sets $A$ and $B$,
taken over all possible integer differences $k$.
-/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

/--
Let $A$ and $B$ be two complementary subsets, a splitting of the numbers $\{1, 2, \dots, 2n\}$,
such that both have the same cardinality $n$.
Define $M(n)$ to be the minimum `MaxOverlap` that can be achieved,
ranging over all such partitions $(A, B)$.
-/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/--
The quotient of the minimum maximum overlap $M(N)$ by $N$. The central question of the
minimum overlap problem is to determine the asymptotic behavior of this quotient as $N \to \infty$.
-/
noncomputable def MinOverlapQuotient (N : ℕ) := (M N : ℝ) / N

/-- The certified lower bound constant $38058 / 100000 = 0.380580$. -/
noncomputable def certifiedLowerBound : ℝ := 38058 / 100000

end Erdos36
