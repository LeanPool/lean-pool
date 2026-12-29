/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.SymH

/-!
# Targets: finiteness and Ihara

Records goals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

/-- Finite width at fixed level and denominator, and torsion property. -/
class Width : Prop where
  torsion_symbol (p : Primes) (s : Symb (Divs p)) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • s = 0
  finite_symbol (p : Primes) {L : Level} (h : L.Good) (n : ℕ) :
    {s : Symb (Divs p) | Fixed L s ∧ (p.val ^ n : ℕ) • s = 0}.Finite

/-- No localized vectors invariant under the determinant-one group at a place. -/
class Ihara : Prop where
  vanish {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      (s : Symb (Divs p)) (l : Localized p t s)
      (h : ∀ g : Gq q, g.det = 1 → hereG q g • s = s) : s = 0
  inject {p : Primes} {t} (d : Diagnostic p t) (q : Primes)
      {s u : Symb (Divs p)} (l : Localized p t s)
      (hs : Sph q s) (hu : Sph q u) (e : s + Wq q 1 • u = 0) : s = 0 ∧ u = 0

end OAI.NumberTheory.RankCircuits.XL.Auto
