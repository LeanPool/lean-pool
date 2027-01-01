/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic

/-! # Spaced and separated point sets -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

variable {ι : Type*}

/-- Distinct points of `s` lie more than `100` apart under `x`. -/
def Spaced (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

/-- A spaced set in which small integer combinations of two distinct points stay away from multiples
of a third. -/
structure Separated (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a:ℝ)+b) * x k|

lemma Spaced.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Spaced s x) (ht : t ⊆ s) : Spaced t x :=
  fun i hi j hj => hs i (ht hi) j (ht hj)

lemma Separated.subset {s t : Finset ι} {x : ι → ℝ}
    (hs : Separated s x) (ht : t ⊆ s) : Separated t x :=
  ⟨hs.spaced.subset ht, fun i hi j hj k hk => hs.avoid i (ht hi) j (ht hj) k (ht hk)⟩

end OAI.NumberTheory.RankCircuits.Window
