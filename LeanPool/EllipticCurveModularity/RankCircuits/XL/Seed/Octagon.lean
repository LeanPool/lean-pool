/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Bud
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep

/-! # Lifting mod-3 representations to characteristic zero -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal North

/-- Approximate modularity of twisted octahedral lifts from adequate
mod 3 representations. Interface for XL seed. Proof obligation. -/
class Octagon : Prop where
  bloom (p : Nat.Primes) (hp : p.val = 3) (r : GRes p) (adequate : r.Adequate) :
    ∃ (V : GRep p) (N : ℕ),
      V.bar = r ∧
      0 < N ∧ ¬ p.val ∣ N ∧
      Classic.Bud p N V.trFr ∧
      ∀ q ≠ p,
        V.FiniteAt q ∧
        (∀ g ∈ inertia q, V.rho (loc q g) = 1 ↔ r.rho (loc q g) = 1) ∧
        (r.Ur q → ¬ q.val ∣ N) ∧
        (r.Tame q → N.factorization q.val ≤ 2)

end OAI.NumberTheory.RankCircuits.XL.Seed
