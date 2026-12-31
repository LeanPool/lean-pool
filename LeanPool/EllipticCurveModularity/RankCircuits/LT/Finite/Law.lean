/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Finite.Within
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.Matches

/-! # Interface for matching at finite nonsplit places -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- The condition `p^n * ‖x.2‖ ≤ ‖x.1‖^2` on the components of a pair of adeles at the place `w`. -/
def Spot.Far {p : Nat.Primes} (w : Spot E (some p)) (n : ℕ) (x : Ade E × Ade E) : Prop :=
  (p.val : ℝ)^n * ‖w.place.read x.2‖ ≤ ‖w.place.read x.1‖^2

/-- The matching and escape statements relating the Hecke elements at a place `v` of `F` and a place
`w` of `E`. -/
structure Flight.FinitePair (t : Flight F E) {p : Nat.Primes}
    (v : Spot F (some p)) (w : Spot E (some p)) : Prop where
  eK : t.Matches w.eK v.eK
  CI (n : ℕ) (hn : 0 < n) : t.Matches (w.CI 1 n) (v.CI t.d n)
  CS (n : ℕ) (hn : 0 < n) : t.Matches (w.CS 1 n) (v.CS t.d n)
  escapeUp (n : ℕ) (hn : 0 < n) :
    (w.CI 1 n).Within {g | Rooted {w.place} g ∧ w.Far n (t.castUp g)}
  escapeDown (n : ℕ) (hn : 0 < n) :
    (v.CI t.d n).Within {g | Rooted {v.place} g ∧ w.Far n (t.castDown g)}

/-- The law that every good nonsplit pair of places `w` above `v` satisfies `FinitePair`. -/
class FiniteLaw : Prop where
  pair {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes}
    (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v) :
    t.FinitePair v w

end OAI.NumberTheory.RankCircuits.LT
