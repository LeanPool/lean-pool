/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Tape.Raw
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Productive

/-! # The festival theorem statement -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open OAI.NumberTheory.HeckeWeil AR G

open OAI.NumberTheory.RankCircuits Tape

/-- The norm of `x` in the embedding attached to the local place `v`. -/
abbrev localNorm (K : NF) (A : Finset Nat.Primes) (v : Local K A) (x : K) : ℝ :=
  ‖v.val.2 x‖

/-- The metric stage target. -/
def Festival (C : ℝ) (D₀ : ℕ → ℕ) (K : NF) (M : WeightPlan)
    (A : Finset Nat.Primes) : Prop :=
  ∃ T : Stage (localWeight K A),
    Productive K (localNorm K A) (fun _ => True) D₀ T ∧
    ∃ a : Anchored M.scale T, Raw K M C A id a

/-- Interface asserting uniform constants such that a `Festival` exists over every suitable number
field and nonempty set of primes. -/
class FestivalTheorem : Prop where
  exists_festival :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ K : NF, FieldOK K → ∀ M : WeightPlan, ∀ A : Finset Nat.Primes,
      A.Nonempty → Festival C D₀ K M A

end OAI.NumberTheory.BSD.RADCOM.C02
