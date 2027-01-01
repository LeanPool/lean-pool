/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

import LeanPool.ErdosNesetril.Certificate.ReplayResidualRows.Residual
public import LeanPool.ErdosNesetril.Paper.Fractional
public import LeanPool.ErdosNesetril.Main

/-!
# The Erdős–Nešetřil conjecture for large maximum degree

Source: url:https://github.com/methuku-git-hub/erdos-nesetril-lean/tree/2928ef5789f42bd9859f6dc562f6d54288f79431
Authors: Abhishek Methuku
Status: verified
Main declarations: `EN.erdosNesetrilLarge`, `EN.fractionalStrongColouring`, `EN.strongCliqueBound`,
  `EN.mainInequality`
Tags: graph theory, edge colouring, extremal combinatorics, flag algebras
MSC: 05C15, 05C35
-/

@[expose] public section
namespace EN

universe u

/-- Proposition 3.6. The exact weighted loss inequality with slack. -/
theorem mainInequality : MainInequality.{u} :=
  Certificate.ReplayResidualRows.Residual.mainInequality

/-- Theorem 1.2. The sharp strong edge-colouring bound for large maximum degree. -/
theorem erdosNesetrilLarge : ErdosNesetrilLarge.{u} := main mainInequality

variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Theorem 1.3. A fractional strong edge-colouring of the asserted total weight. -/
theorem fractionalStrongColouring (h : 1 ≤ G.maxDegree) :
    Paper.HasFractionalStrongColouring G ((5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2) :=
  Paper.fractional G G.maxDegree h le_rfl mainInequality

omit [DecidableEq V] in
/-- Theorem 1.3, the bound on pairwise conflicting edges. -/
theorem strongCliqueBound (h : 1 ≤ G.maxDegree) (C : Finset (Edge G))
    (hC : ∀ e ∈ C, ∀ f ∈ C, e ≠ f → Conflict G e f) :
    (C.card : ℝ) ≤ (5 / 4 : ℝ) * (G.maxDegree : ℝ) ^ 2 :=
  Paper.strong_clique G G.maxDegree h le_rfl mainInequality C hC

end EN
