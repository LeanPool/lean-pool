/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Trace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.Full

/-! # Statement of the shape theorem -/

@[expose] public noncomputable section

open Filter Set Topology MeasureTheory
open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM

/-- No eventual lower bound >1 for the weighted squared trace sum
in open unit log windows. Formulated with finite subsums. -/
def RankinBound (a : Nat.Primes → ℤ) : Prop :=
  ∀ c : ℝ, 1 < c → ¬ ∀ᶠ n : ℕ in atTop, ∃ s : Finset Nat.Primes,
    (∀ p ∈ s, logPrime p ∈ Ioo (n : ℝ) (n + 1)) ∧
    c ≤ ∑ p ∈ s, logPrime p * ((a p : ℝ) / p.val) ^ 2

namespace ST

/-- Preliminary joint-density lemma. -/
def Density : Prop :=
  ∀ {G : QGroup} {H : Subgroup (Z G)}, IsClosed (H : Set (Z G)) →
    (∀ t, ∃ z ∈ H, Z.t z = t) →
    (∀ F : QGroup, (∀ z ∈ H, (Z.g z : ℍ) ∈ F) → G ≤ F) →
    (∀ᶠ p : Nat.Primes in cofinite, ∃ z ∈ H, Z.t z = logPrime p ∧
      ∃ a : ℤ, 2 * Real.sqrt p.val * (z.g : ℍ).re = a) →
    H = ⊤

/-- Shape conclusion after Haar law. -/
def Shape.{u} : Prop :=
  ∀ {B : EvalBase.{u}} {G : QGroup} (R : Rotation B G) (a : Nat.Primes → ℤ),
    R.Haar → R.Trace a → RankinBound a → G.Full

end ST

end OAI.NumberTheory.BSD.RADCOM
