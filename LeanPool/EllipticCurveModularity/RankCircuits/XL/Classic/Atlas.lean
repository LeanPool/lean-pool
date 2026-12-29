/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Large

/-! # Atlas of Euler data and its coefficients -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Filter

/-- The expected Euler data, defined abstractly. -/
structure Atlas where
  /-- The predicate marking the good primes. -/
  good : Nat.Primes → Prop
  /-- The integer trace attached to each prime. -/
  trace : Nat.Primes → ℤ
  often : ∀ᶠ q in cofinite, good q
  hasse (q) : trace q ^ 2 ≤ 4 * (q : ℤ)
  bad (q) : ¬good q → |trace q| ≤ 1

/-- No small prime divisor. -/
def Rough (B n : ℕ) : Prop := ∀ q : Nat.Primes, q.val ∣ n → B < q.val

open Classical in
noncomputable instance (B n) : Decidable (Rough B n) := propDecidable _

namespace Atlas
variable (A : Atlas)

open Classical in
/-- The determinant term at `q`: equal to `q` at good primes and zero at bad primes. -/
def det (q : Nat.Primes) : ℤ := if A.good q then q else 0

open Polynomial in
/-- The Euler polynomial `1 - trace q * X + det q * X^2` at `q`. -/
def poly (q : Nat.Primes) : ℤ[X] := 1 - C (A.trace q) * X + C (A.det q) * X ^ 2

/-- The prime-power coefficients defined by the recurrence with `trace q` and `det q`. -/
def pp (q : Nat.Primes) : ℕ → ℤ
  | 0 => 1
  | 1 => A.trace q
  | k+2 => A.trace q * pp q (k+1) - A.det q * pp q k

/-- The `n`-th coefficient, the product of prime-power coefficients over the factorization of `n`,
and zero at `n = 0`. -/
def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ᶠ q : Nat.Primes, A.pp q (n.factorization q)

/-- The coefficient `coeff n` if `Rough B n` holds, and zero otherwise. -/
def cut (B n : ℕ) : ℤ := if Rough B n then A.coeff n else 0

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
