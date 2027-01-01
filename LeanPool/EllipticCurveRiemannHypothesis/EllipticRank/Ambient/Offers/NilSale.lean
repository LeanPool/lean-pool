/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Supply.Supply
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Ambient.Offers.OffBook
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.MaskPage

/-! # Coupons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance

namespace Playhouse
variable (z : Playhouse)

/-- The predicate that some `m ≤ z.high.booking` with `m * p.log ≤ z.n * z.high.floorWide` satisfies
`P.sale s p m r`. -/
@[internal] def coupon (s : Slot) (p : HPrime) (r : ℝˢ) : Prop :=
  ∃ m : ℕˢ, ℙᵖ(P.sale s p m r) ∧
    m ≤ z.high.booking ∧
    m * p.log ≤ z.n * z.high.floorWide

/-- Nil-column rebates, before the rectangular sale wrappers.
Per slot, one internal table of savings; summed accuracy through Ceiling.
Proved in Payback. -/
def NilSale :=
  ∀ s, z.high.Live s → z.high.Dyad s →
    ∃ save : hPrimes ⟶ᵢ ★(ℝ),
      (∀ p, z.high.Has p → z.coupon s p (save p)) ∧
        s.t*s.nu*(z.k.rd/2) ≤ₐ[Ceiling.v] hsumOn z.primes (fun p => save p)

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
