/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Buoy
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Euler
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Frames
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Stock
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Sys.Rain

/-! # Flow properties and realization of systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

/-- The properties of the `p`-adic module `b.H` of a bay: diagnostic, torsion, level, Hecke and
spectral conditions. -/
structure Flow (b : Bay p) : Prop where
  diagnostic : Diagnostic p b.seed.trFr
  floats (x : b.H) : Floats p x
  spills {L : Level} (h : Calm p L) : Spills (b.pier L)
  es {q : Primes} (h : q ≠ p) {x : b.H} (hx : Sph q x) :
    b.tr (loc q (frob q)) x = Hec q x
  ringing : Ringing b.current (chi p)
  alt {q : Primes} {x : b.H} : Fiber.Inert q x → x ∈ Fiber.Alt q b.H
  spectral {S : Submodule ℤ_[p] b.H} (h : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ V, ∀ x ∈ Wave.over (QL p) S, x ≠ 0 → b.Eigen V x → x ∈ B) :
    Wave.over (QL p) S ≤ B

/-- The hypothesis class supplying `Flow` for every bay and realizing each `Plays` system as an
eigenvector of some bay. -/
class Current : Prop where
  flow {p : Primes} (b : Bay p) : Flow b
  plays {p : Primes} {V : GRep p} {x} (h : Plays V x) :
    ∃ (b : Bay p) (W : b.packets) (y : b.sea),
      W.Fits V ∧ y ≠ 0 ∧ b.Eigen W y ∧ ∀ z, (y z).val = x z

namespace Bay

variable (b : Bay p)

lemma ice {q : Primes} (h : q ≠ p) : ∃ n, Fiber.Case q b.H n :=
  (Sea.buoyant b).ice q h

variable {b} {V : b.packets} {x : b.sea}

variable {S : Submodule ℤ_[p] b.H}

end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
