/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Seed
public import LeanPool.OrdinaryChowla.Divisors.Families

/-! # Initial dictionary and seed for paired prime iteration

These conclusions combine the arithmetic construction of the divisor
families with the sparse sampling and the ordinary cutoff comparisons.
-/

@[expose] public section
open Filter Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

theorem supply : Supply := Chowla.Divisors.families

/-- Initial dictionary with fixed tolerances. -/
theorem initial (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q :=
  initial_of_supply supply u b hε

/-- The initial dictionary estimate on ordinary prefixes. Only the tolerance
for the high fit is charged in addition to ε. -/
theorem initial_vanishing (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q :=
  vanishing_of_supply supply u b hε

/-- The initial dictionary with the two bounds used for iteration. -/
theorem seed (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, Seed u b ε Q := seed_of_supply supply u b hε

/-- One error sequence, vanishing over all sufficiently large integer scales,
controls both the square error and the mass lost by truncation. -/
theorem seeds (u : Cut) (b : ℕ) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Seed u b (ε Q) Q :=
  seeds_of_supply supply u b

end Chowla.Sample
