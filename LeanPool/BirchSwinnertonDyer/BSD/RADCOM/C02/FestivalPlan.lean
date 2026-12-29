/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Overture

public section

namespace OAI.NumberTheory.BSD.RADCOM.C02

open Tape

class Opening : Prop where
  start :
    ∃ C : ℝ, 0 < C ∧
    ∃ D₀ : ℕ → ℕ,
    ∀ K : NF, FieldOK K → ∀ (M : WeightPlan) (A : Finset Nat.Primes)
      [Fintype (Local K A)], A.Nonempty → Overture C D₀ K M A

class Synchronization : Prop where
  finish {C : ℝ} {D₀ : ℕ → ℕ} {K : NF} {M : WeightPlan} {A : Finset Nat.Primes}
    [Fintype (Local K A)] :
    A.Nonempty → Overture C D₀ K M A → Festival C D₀ K M A

end OAI.NumberTheory.BSD.RADCOM.C02
