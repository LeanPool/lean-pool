/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Witness
public import LeanPool.OrdinaryChowla.Extract.Finite

/-! # Quantitative input from the high-order extraction -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract

/-- An arbitrary cost-one pairing of squared signal η²/4 forces Gowers uniformity
norm at least ρ on its first input. -/
def High (W : IntegerWaves) (P : Finset ℕ) (N : ℕ) (w : P → ℝ)
    (k : ℕ) (η ρ : ℝ) : Prop :=
  ∀ v : ∀ _ : P, Block N, LocalRows W.toWaves P N 1 v →
    ∀ B : Block N, (∀ i, ‖B i‖ ≤ 1) →
      η ^ 2 / 4 ≤ ‖pair B (mixture w v)‖ →
        ρ ≤ finiteSupportGowersNorm k (window N) (padWord B)

variable {N k : ℕ} {W : IntegerWaves} {P : Finset ℕ} {w : P → ℝ} {η ρ τ : ℝ}

/-- Restrict the global tests to the finite block under consideration. -/
def tests (N : ℕ) (Good : (ℤ → ℂ) → Prop) : Set (Block N) :=
  {g | ∃ U, Good U ∧ g = fun i : Fin N => U i.val}

theorem tests_bound {Good : (ℤ → ℂ) → Prop}
    (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1) :
    ∀ x ∈ tests N Good, ∀ i, ‖x i‖ ≤ 1 := by
  rintro x ⟨U, hU, rfl⟩ i
  exact hG _ hU _

theorem High.witness {Good : (ℤ → ℂ) → Prop} (h : High W P N w k η ρ)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window N, ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window N) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window N) f U‖) :
    Witness W.toWaves P N w (tests N Good) η τ := by
  intro v hv B hB hcorr
  obtain ⟨U, hU, hu⟩ := hinv _ (fun x _ => padWord_bound hB x) (h _ hv B hB hcorr)
  exact ⟨_, ⟨U, hU, rfl⟩, by rwa [padWord_pair] at hu⟩

end Chowla.Minimax
