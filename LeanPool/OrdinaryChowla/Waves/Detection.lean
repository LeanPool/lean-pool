/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Prefix
public import LeanPool.OrdinaryChowla.Sieve.Endpoint
public import LeanPool.OrdinaryChowla.Sieve.Selection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two independent inputs to ordinary Chowla -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Law Sieve

theorem MarkedDecay.tests {A : Source} (h : MarkedDecay A) (u : Cut) :
    Sieve.MarkedTests u (fun U => U ∈ A.tests) := h.maximal u

/-- The interval inverse theorem with the harmonic estimate for each fixed witness class. -/
def Detectors : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ δ : ℝ, 0 < δ →
    ∃ (κ : ℝ) (A : Source), 0 < κ ∧
      (∀ᶠ P : ℕ in atTop, InverseOn j P δ κ (fun U => U ∈ A.tests)) ∧ MarkedDecay A

theorem Detectors.waveDetection (hd : Detectors) (u : Cut) (j : ℕ) (hj : 2 ≤ j) :
    Sieve.WaveDetection u j := by
  refine Sieve.waveDetection_of_inverse fun δ hδ => ?_
  obtain ⟨κ, A, hκ, hinv, hm⟩ := hd j hj δ hδ
  exact ⟨κ, (fun U => U ∈ A.tests), hκ, ⟨_, A.zero⟩, fun _ h => A.bound h, hinv, hm.tests u⟩

theorem shifted (hr : ∀ u : Cut, Recovery u) (hd : Detectors) : ShiftChowla :=
  shifted_of_recovery_waves hr hd.waveDetection

end Chowla.Wave
