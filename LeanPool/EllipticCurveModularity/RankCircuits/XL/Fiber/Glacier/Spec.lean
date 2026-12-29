/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Fiber.Glacier.Case
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Actions

/-! # Specification of the local cases -/
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-- Local geometry test goals, on adelic Kummer classes. -/
class Spec : Prop where
  holds : ∀ (p q : Primes), p ≠ q → ∃ b, Case q (Sect (Analytic.V p)) b

end OAI.NumberTheory.RankCircuits.XL.Fiber
