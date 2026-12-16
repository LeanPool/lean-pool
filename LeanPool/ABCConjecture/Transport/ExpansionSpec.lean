/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Transport.BoxSpec
public import LeanPool.ABCConjecture.Transport.Defs
public import LeanPool.ABCConjecture.Decoder.PacketStrong

/-! # Expansion Spec -/

@[expose] public section

namespace OAI.NumberTheory.ABC.Transport.Expansion

open Decoder Filter

/-- We can transport between boxes at log scales `L`, `L'` any number
`j` of steps apart on our grid. At fixed settings through `L'` there is
an exponent `e` giving polynomial size control in `q`. -/
def Spec : Prop :=
  ∀ {s : ℕ} {a R L : ℝ}, 10^6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D

end OAI.NumberTheory.ABC.Transport.Expansion
