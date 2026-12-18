/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Auxiliary
public import LeanPool.OrdinaryChowla.Waves.Detection
public import LeanPool.OrdinaryChowla.Prefix.Ordinary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary Chowla from the nilsequence estimates -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Sieve Ladder

/-- A single class is used for the inverse theorem, the change of length
and both parts of the unweighted argument. Its parameters can depend on
the order and correlation threshold, independently of the word length. -/
structure Controls (A : Source) : Prop where
  net : Gram.PolyNet A.system
  auxiliary : SmallApprox A.system
  ladder : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ c < 1 ∧
    Early A.system c N ∧ TerminalSupply A.system c

theorem Controls.decay {A : Source} (ha : Controls A) (hθ : Theta) :
    MarkedDecay A := by
  obtain ⟨c, N, hc, hc', he, ht⟩ := ha.ladder
  exact marked_of_plain (plain_of_local (local_of_ladder hc hc' he ht))
    (change hθ ha.net ha.auxiliary)

/-- For every order and threshold a single source gives inverse estimates and the required
control. -/
def Estimates : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ H : ℕ in atTop, InverseOn j H δ κ (fun U => U ∈ A.tests)) ∧ Controls A

theorem of_estimates (hθ : Theta) (he : Estimates) : ShiftChowla := by
  refine shifted Prefix.ordinary_recovery ?_
  intro j hj δ hδ
  obtain ⟨κ, A, hκ, hi, ha⟩ := he j hj δ hδ
  exact ⟨κ, A, hκ, hi, ha.decay hθ⟩

end Chowla.Wave
