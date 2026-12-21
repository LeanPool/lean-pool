/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Final

/-! # Analytic interfaces for one change of length

The first estimate below is exactly the single-step form of §A.5.
The two-band comparison uses Harmonic.Removes from the other side.
-/

@[expose] public section
noncomputable section

namespace Chowla.Ladder

open Levels Levels.Harmonic Levels.Band

/-- Single-step raising, including its three errors. -/
def Raised (W : Waves) (P : Finset ℕ) (X Y : ℝ) (h N : ℕ) (ξ z : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow X r a → W.Aligned h k a →
    ∃ c : Word, InWindow Y (r + 2 * ξ) c ∧ W.Aligned N (2 * k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- Uniform harmonic norm bound on sets of multiplicative diameter 256. -/
def NormBound (f : Word) : Prop :=
  ∀ S : Finset ℕ, Window S 256 → ∑ n ∈ S, ‖f n‖ ^ 2 / (n : ℝ) ≤ 100

/-- Reusing the single-step statement at the fixed final levels. -/
theorem raising_of_raised {W : Waves} {P : Finset ℕ} {J H B : ℕ} {Z δ z : ℝ}
    (h : ∀ j : ℕ, j + 1 < J →
      Raised W P (Z * (B : ℝ) ^ j) (Z * (B : ℝ) ^ (j + 1)) (H * B ^ j) (H * B ^ (j + 1))
        (δ ^ 10) z) :
    Raising W P J H B Z δ z := by
  intro j hj
  exact h j hj

end Chowla.Ladder
