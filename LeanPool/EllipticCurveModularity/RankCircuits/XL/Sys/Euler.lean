/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Bell
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SymH

/-! # Local conditions on eigensystems at primes away from p -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

/-- A tail eigensystem with Galois trace. -/
structure Plays (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) : Prop where
  odd : 2 < p.val
  irred : V.Irred
  centered (b) : Centered (x b)
  level : ∃ L : Level, L.Good ∧ ∀ b, Fixed L (x b)
  nonzero : x ≠ 0
  hecke : ∀ᶠ q in cofinite, ∀ b, Hec q (x b) = V.trFr q • x b

/-- Constraints at a prime and its powers. The sign `s` at exponent 1
is **minus** the Atkin-Lehner sign. -/
structure Clause (V : GRep p) (x : QL p →ₗ[ℤ_[p]] Symb (Divs p)) (q : Primes) : Prop where
  good : (∀ b, Sph q (x b)) →
    V.Ur q ∧ ∀ b, Hec q (x b) = V.trFr q • x b
  one : (∀ b, New q 1 (x b)) →
    ∀ s : ℤˣ, (∀ b, Wq q 1 • x b = -(s : ℤ) • x b) →
      V.HasInv q ∧ V.trFr q = ((s : ℤ) : ℤ_[p]) * ((q : ℕ) + 1)
  higher (n : ℕ) : 2 ≤ n → (∀ b, New q n (x b)) → ¬ V.HasInv q

/-- The hypothesis class asserting `Clause V x q` at every prime `q ≠ p` for every `Plays` system.
-/
class Euler : Prop where
  clause {p : Primes} {V : GRep p} {x} (h : Plays V x)
    (q : Primes) (hq : q ≠ p) : Clause V x q

end OAI.NumberTheory.RankCircuits.XL.Sys
