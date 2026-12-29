/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Stock
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Packet

/-! # Typhoon congruence data between packets at p = 3 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes} {a : Anchor p}

/-- The value of the packet trace at the local element `tau q`. -/
abbrev inertiaTone (V : Packet a) (q : Primes) : QL p :=
  V.tr (loc q (tau q))

/-- Data for a congruence at `p = 3`: a level `L`, a set of primes `T`, target values `f` and an
element `k` with `V.tr k = 0`. -/
structure Typhoon (T : Finset Primes) (L : Level) (f : Primes → QL p)
    (k : GQ) (V : Packet a) : Prop where
  three : p.val = 3
  away (q) : q ∈ T → q ≠ p
  calm : Calm p L
  pool (q) : q ∈ T → L q = Sys.pool q 1
  nonscalar (q) : q ∈ T → ¬ a.bar.ScalarI q
  ink (q) : q ∈ T → IsInk (inertiaTone V q)
  change (q) : q ∈ T →
    inertiaTone V q = f q ∨ (inertiaTone V q = -1 ∧ f q = 2)
  test (W : Packet a) : W.tr k = 0 ∨ W.tr k ^ 2 = 3
  zero : V.tr k = 0

/-- Target conclusion for an occurring `W`. -/
def After (T : Finset Primes) (f : Primes → QL p) (k : GQ) (W : Packet a) : Prop :=
  (∀ q ∈ T, inertiaTone W q = f q) ∧ W.tr k = 0

end OAI.NumberTheory.RankCircuits.XL.Sys
