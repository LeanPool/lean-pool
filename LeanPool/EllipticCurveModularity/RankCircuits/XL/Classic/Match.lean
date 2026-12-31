/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Atlas
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep

/-! Local match of an atlas with a Galois representation (coarse divided into good, multiplicative,
other cases). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Gal Filter

namespace Atlas
variable (A : Atlas) {p : Nat.Primes}

/-- Local compatibility at `q` between the Euler data `A` and the Galois representation `V`. -/
structure Here (q : Nat.Primes) (V : GRep p) : Prop where
  ur : A.good q ↔ V.Ur q
  good : A.good q → V.trFr q = A.trace q
  inv : V.HasInv q ↔ A.good q ∨ A.trace q ≠ 0
  mult : ¬A.good q → A.trace q ≠ 0 → V.trFr q = (q.val + 1 : ℤ_[p]) * A.trace q

/-- The representation `V` is locally compatible with `A` at every prime other than `p`. -/
def Everywhere (V : GRep p) : Prop := ∀ q, q ≠ p → A.Here q V

/-- For every prime `q` there is an irreducible representation at an odd prime `p ≠ q` compatible
with `A` everywhere. -/
def Pervasive : Prop :=
  ∀ q : Nat.Primes, ∃ p : Nat.Primes, p ≠ q ∧ 2 < p.val ∧
    ∃ V : GRep p, V.Irred ∧ A.Everywhere V

theorem Everywhere.traces {A : Atlas} {V : GRep p} (h : A.Everywhere V) :
    ∀ᶠ q in cofinite, V.trFr q = A.trace q := by
  filter_upwards [A.often, eventually_cofinite_ne p] with q hg hq
  exact (h q hq).good hg

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
