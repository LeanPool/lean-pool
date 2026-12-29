/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.Packet

/-! # Bays: anchor and seed representations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

/-- An anchored localization.

The field `seed` is used for trace labels, not as a matrix-normalized lift.
In particular `seed.bar` needn't literally be `anchor.bar`. -/
structure Bay (p : Primes) where
  /-- The anchor representation data of the bay. -/
  anchor : Anchor p
  /-- The seed Galois representation. -/
  seed : GRep p
  trace (g : GQ) : seed.bar.tr g = anchor.bar.tr g

namespace Bay
variable {p : Primes} (b : Bay p)

/-- The type of packets attached to the anchor of `b`. -/
abbrev packets := Packet b.anchor

lemma bar_trace (g : GQ) :
    PadicInt.toZMod (b.seed.tr g) = b.anchor.bar.tr g :=
  (b.seed.bar_tr g).symm.trans (b.trace g)

lemma bar_traceFr (q : Primes) :
    PadicInt.toZMod (b.seed.trFr q) = b.anchor.bar.trFr q := b.bar_trace _

lemma reduces_trace (g : GQ) :
    Reduces (ink p (b.seed.tr g)) (b.anchor.bar.tr g) :=
  ink_reduces_iff.mpr (b.bar_trace _)

end Bay
end OAI.NumberTheory.RankCircuits.XL.Sys
