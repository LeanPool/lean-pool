/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Waves.Conclusion
public import LeanPool.OrdinaryChowla.Ladder.Terminal
public import LeanPool.OrdinaryChowla.Raising.Source
public import LeanPool.OrdinaryChowla.Minimax.Main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Two quantitative estimates for a fixed class of polynomial orbits -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Wave
open Levels Levels.Harmonic Raise

open Ladder Sieve

/-- A single exponent works throughout the change-of-length argument. -/
theorem controls {s : ℕ} {A : Source} (hθ : Theta) (hn : Direct.SourceBounds s A)
    (ha : SmallApprox A.system)
    (hl : ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c)
    (hm : Marked A.system) : Controls A := by
  obtain ⟨t, ht, h⟩ := hl
  let c := min t (1 / 2)
  have hc : 0 < c := lt_min ht (by norm_num)
  have hc' : c < 1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
  have hv : Raise.LargeApprox A.system c := h c hc (min_le_left ..)
  obtain ⟨m, he⟩ := early hθ hn.waveNets hv hc hc'
  exact ⟨hn.gram, ha, c, m, hc, hc', he, terminal_supply hθ hn.waveNets hv hm hc hc'⟩

/-- Concrete bounds needed from one roster, with the inverse family G
also allowed to range over the higher orders of the witnesses. -/
structure Ready (s : ℕ) (A : Source) (G : Minimax.TestFamily) : Prop where
  source : Direct.SourceBounds s A
  small : Minimax.SmallLift A.system G
  large : Minimax.LargeLift A.system G
  terminal : Ladder.Marked A.system

theorem Ready.controls {s : ℕ} {A : Source} {G : Minimax.TestFamily}
    (h : Ready s A G) (hs : 1 ≤ s) (hθ : Theta) (hi : Minimax.InverseFamily G)
    (hm : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    Controls A := by
  obtain ⟨h₁, h₂⟩ := Minimax.approximations hs h.source hi hm h.small h.large
  exact Wave.controls hθ h.source h₁ h₂ h.terminal

theorem ordinary {G : Minimax.TestFamily} (hθ : Theta) (hi : Minimax.InverseFamily G)
    (hm : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f)
    (hs : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s + 1) M δ κ (fun u => u ∈ A.tests)) ∧
      Ready s A G) : ShiftChowla := by
  classical
  refine of_estimates hθ ?_
  intro j hj δ hδ
  obtain _|s := j
  · omega
  have hpos : 1 ≤ s := by omega
  obtain ⟨A, κ, hκ, hInv, hb⟩ := hs s hpos δ hδ
  exact ⟨κ, A, hκ, (eventually_gt_atTop 0).mono hInv, hb.controls hpos hθ hi hm⟩

end Chowla.Wave
