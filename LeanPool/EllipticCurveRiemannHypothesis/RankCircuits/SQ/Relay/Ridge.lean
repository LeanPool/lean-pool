/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Relay.Gain
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # High and low indices of a ridge -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}

open scoped Classical in
/-- Partition into high and low cards; high-low links; lows share a group. -/
structure Ridge (q : Sweep k I) (H L : Type) where
  /-- The bijection splitting the indices `I` into high cards `H` and low cards `L`. -/
  cover : (H ⊕ L) ≃ I
  link (a b) : q.Link (cover (.inl a)) (cover (.inr b))
  co (b c) : q.group (cover (.inr b)) = q.group (cover (.inr c))

namespace Ridge

variable {H L : Type} (r : q.Ridge H L)

open scoped Classical in
/-- The index of `I` corresponding to `a` in the left summand of the cover. -/
def hi (a) := r.cover (.inl a)
open scoped Classical in
/-- The index of `I` corresponding to `b` in the right summand of the cover. -/
def lo (b) := r.cover (.inr b)

open scoped Classical in
theorem hi_inj : Function.Injective r.hi := fun _ _ e => Sum.inl.inj (r.cover.injective e)
open scoped Classical in
theorem lo_inj : Function.Injective r.lo := fun _ _ e => Sum.inr.inj (r.cover.injective e)

variable [Fintype H] [Fintype L]

open scoped Classical in
theorem split {M : Type*} [AddCommMonoid M] (f : I → M) :
    ∑ i, f i = (∑ a, f (r.hi a)) + ∑ b, f (r.lo b) := by
  rw [← Equiv.sum_comp r.cover f,Fintype.sum_sum_type]
  rfl

variable (u : q.Run) (d : I → q.game.D) (P : H → L → z.G.R)

open scoped Classical in
/-- trace to pay HH. -/
def north :=
  ∑ a, ∑ c, q.joint (r.hi a) (r.hi c) * u.pair d (r.hi a) (r.hi c)

open scoped Classical in
/-- trace to pay from lows. -/
def south :=
  ∑ b, ∑ i, q.joint (r.lo b) i * u.pair d (r.lo b) i

open scoped Classical in
/-- Weighted prize. -/
def win := ∑ a, ∑ b, q.joint (r.hi a) (r.lo b) * P a b

open scoped Classical in
/-- Total shortage. -/
def loss := ∑ a, ∑ b, u.shortage d (r.hi a) (r.lo b) (P a b)

open scoped Classical in
private def bridge :=
  ∑ a, ∑ b, q.joint (r.hi a) (r.lo b) * u.pair d (r.hi a) (r.lo b)

open scoped Classical in
private theorem trace :
    u.trace d = r.north u d + r.bridge u d + r.south u d := by
  rw [Run.trace,r.split,north,bridge,← Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => r.split _)

variable (stop : Finset HPrime)
  (good : ∀ p ∈ stop, p ∈ k.roof.pays ∧ p.num ≼ 1)

open scoped Classical in
/-- Further reserve from highs. -/
def stash :=
  ∑ a, q.α (r.hi a) * ∑ p ∈ stop, u.fund (r.hi a) p

include good

open scoped Classical in
private theorem cover_bridge :
    r.bridge u d + r.win P + r.stash u stop ≤
      (∑ i, q.α i * u.credit i) + r.loss u d P := by
  have pay : r.bridge u d + r.win P ≤
       (∑ a, q.α (r.hi a) * ∑ b, u.down (r.hi a) (r.lo b)) +
       (∑ a, ∑ b, q.α (r.lo b) * u.up (r.hi a) (r.lo b)) +
       r.loss u d P := by
    unfold bridge win loss
    focus_sum; intro a
    focus_sum; intro b
    unfold Run.shortage
    cash only
  rw [r.split]
  refine le_trans (add_le_add pay le_rfl) ?_
  rw [add_right_comm _ (r.loss ..),add_right_comm _ _ (r.stash ..)]
  refine add_le_add (add_le_add ?_ ?_) le_rfl
  · unfold stash
    focus_sum
    intro a
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (u.down_sum_plus _ r.lo r.lo_inj r.co (r.link a) stop good)
      (by xrtrop only [q.α_ok (r.hi a)])
  · rw [Finset.sum_comm]
    focus_sum
    intro b
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (u.up_sum _ r.hi r.hi_inj) (by xrtrop only [q.α_ok (r.lo b)])

open scoped Classical in
/-- Relay-adjusted Euler inequality.
Use high or low prize and bound losses by high or low gain. -/
theorem euler (pd : u.Paid) (sel : u.Select d) :
    (q.κ * k.deficit u.Z + (∑ i, q.α i * u.expense i (d i)) +
      r.win P + r.stash u stop).val ≤ₐ[k.g.v]
    (q.slack + r.north u d + r.south u d + r.loss u d P).val := by
  have e := u.euler d pd sel
  simp only [mul_add,Finset.sum_add_distrib,r.trace u d] at e
  xrtrop +cash only [e, r.cover_bridge u d P stop good]
end Ridge

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
