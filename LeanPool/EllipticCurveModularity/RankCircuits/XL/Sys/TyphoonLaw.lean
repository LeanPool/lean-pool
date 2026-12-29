/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Current
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Typhoon
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Diamond
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Current.Consequences

/-! # Local properties of eigenvectors and the typhoon law -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

/-- Consequences of the presence of certain local vectors
in a characteristic-zero packet. -/
structure Crosswind (b : Bay p) (q : Primes) (V : b.packets) (y : b.sea) : Prop where
  ur : Sph q y → V.Ur q
  st : New q 1 y → V.St q
  jewel_add : Stable q (ball q 1) y → hereK q (GL2.upper 1) • y = y →
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y

/-- The hypothesis class providing `Crosswind` for eigenvectors and the `Typhoon` congruence between
packets. -/
class TyphoonLaw : Prop where
  crosswind {p : Primes} {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}
    (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y) :
    Crosswind b q V y
  typhoon {p : Primes} {b : Bay p} {T : Finset Primes} {L : Level}
    {f : Primes → QL p} {k : GQ} {V : b.packets}
    (t : Typhoon T L f k V) (h : b.Hears L V) :
    ∃ W : b.packets, b.Hears L W ∧ After T f k W

end OAI.NumberTheory.RankCircuits.XL.Sys
