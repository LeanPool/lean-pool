/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Mellin.Archimedean
public import LeanPool.OrdinaryChowla.Archimedean.Transfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exclusion of a common Archimedean frequency -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {a b B C : ℝ} {j : ℕ}

theorem archimedean (hGRH : GRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 100 ≤ b) (k : ℕ) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k :=
  archimedean_of_target ha hb (Mellin.eventually_target hGRH ℕ k (Nat.cast_nonneg _))

end Chowla.Terminal
