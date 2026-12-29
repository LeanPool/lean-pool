/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Signal
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Stages

/-! Signal to weak modularity signature. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

/-- The assumption that a `Signal` whose eigenvalues match the traces of `A` almost everywhere
implies `A.WeakMod`. -/
class Reverie : Prop where
  weak {A : Atlas} {p : Primes} {t : Primes → ℤ_[p]} :
    2 < p.val → Signal p t → (∀ᶠ q in cofinite, t q = A.trace q) → A.WeakMod

end OAI.NumberTheory.RankCircuits.XL.Classic
