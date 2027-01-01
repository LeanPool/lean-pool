/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sweep.Euler
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Route.Socket
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Carriers, reserves and funds of a route -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable (u : q.Run)

open scoped Classical in
/-- The run of the bank on the game's showing at `i` and `e`, taken with the cut of `u.Z` at `t`. -/
def carrier (i t e) :=
  q.bank.run (q.game.showAt (u.old t) (u.new t) i e (u.high t i)) (u.Z.cut t)

open scoped Classical in
/-- Card's layer refund at prime p. -/
def coin (i t e p) :=
  (z.sec k.W.v).refund (k.skin (q.s i)) (k.enter (q.s i)) (u.carrier i t e)
    ((u.floor i).cut t) p

open scoped Classical in
/-- The area, over `t`, of the coin of `i` at `t`, `e` and `p`. -/
def reserve (i p e) := q.field.area fun t => u.coin i t e p
open scoped Classical in
/-- The average over the game of the reserve at the prime `p`. -/
def fund (i p) := q.game.avg (u.reserve i p)

open scoped Classical in
/-- The average over the game of the reserve at `p`, counted only where `j` is active. -/
def tab (i j p) := q.game.avg fun e => if q.game.active j e then u.reserve i p e else 0

open scoped Classical in
/-- The piece at the slot `q.s i` and prime `p` of the hearth built from the carrier and the cuts of
floor and reply. -/
def meter (i t e p) :=
  piece z (q.s i) p (k.hearth (q.s i) p (u.carrier i t e) ((u.floor i).cut t))
    ((u.reply i e).cut t)

open scoped Classical in
/-- The area, over `t`, of the meter at `x`. -/
def capture (i p e x) := q.field.area fun t => u.meter i t e p x
open scoped Classical in
/-- The average over the game of the capture at `x`. -/
def pot (i p x) := q.game.avg fun e => u.capture i p e x

open scoped Classical in
@[legal] theorem legal_carrier : Legal u.carrier := by unfold carrier; legal
open scoped Classical in
@[legal] theorem legal_coin : Legal u.coin := by unfold coin; legal
open scoped Classical in
@[legal] theorem legal_reserve : Legal u.reserve := by unfold reserve; legal
open scoped Classical in
@[legal] theorem legal_fund : Legal u.fund := by unfold fund; legal
open scoped Classical in
@[legal] theorem legal_tab : Legal u.tab := by unfold tab; legal
open scoped Classical in
@[legal] theorem legal_meter : Legal u.meter := by unfold meter; legal
open scoped Classical in
@[legal] theorem legal_capture : Legal u.capture := by unfold capture; legal
open scoped Classical in
@[legal] theorem legal_pot : Legal u.pot := by unfold pot; legal

open scoped Classical in
theorem reserve_nonneg (i p e) : 0 ≤ u.reserve i p e := by
  unfold reserve
  focus_sum
  exact fun _ => Bundle.refund_nonneg ..

open scoped Classical in
theorem fund_nonneg (i p) : 0 ≤ u.fund i p := by
  unfold fund
  focus_sum
  exact u.reserve_nonneg i p

open scoped Classical in
theorem tab_bounds (i j p) : 0 ≤ u.tab i j p ∧ u.tab i j p ≤ u.fund i p := by
  unfold tab fund
  constructor <;> focus_sum <;> intro e <;> split <;>
    first | exact le_rfl | exact u.reserve_nonneg ..

open scoped Classical in
theorem chip_eq (t i e) : u.chip t i e = Scale.sumOn k.roof.pays (u.coin i t e) := by
  unfold chip Game.reward
  rw [u.low_cut]
  rfl

open scoped Classical in
theorem credit_eq (i) : u.credit i = Scale.sumOn k.roof.pays (u.fund i) := by
  unfold credit fund
  focus_sum +swap
  intro e
  unfold tip reserve
  focus_sum +swap
  exact fun t => u.chip_eq t i e

open scoped Classical in
theorem passed (i t e) :
    (k.enter (q.s i)).pass (u.carrier i t e) ((u.floor i).cut t) =
      (u.reply i e).cut t := by
  change q.game.b.see (q.game.showAt _ _ _ _ _) _ i ⊔ _ = _
  rw [q.game.show_see,u.high_cut]
  rfl

variable {p : HPrime} (l : k.Lit p)
include l

open scoped Classical in
theorem capture_mono (i e) : Monotone (u.capture i p e) := by
  intro x y le
  unfold capture
  focus_sum
  exact fun _ => l.piece_mono (by xtrop only [q.good i]) _ _ le

open scoped Classical in
theorem capture_nonneg (i e x) : 0 ≤ u.capture i p e x := by
  unfold capture
  focus_sum
  exact fun _ => (l.piece_bounds (by xtrop only [q.good i]) _ _ _).1

open scoped Classical in
theorem capture_le (i e x) : u.capture i p e x ≤ u.reserve i p e := by
  unfold capture reserve
  focus_sum
  intro t
  rw [coin,l.refund (q.good_f i),u.passed]
  exact (l.piece_bounds (by xtrop only [q.good i]) _ _ _).2

open scoped Classical in
theorem pot_mono (i) : Monotone (u.pot i p) := by
  intro x y le
  unfold pot
  focus_sum
  exact fun _ => u.capture_mono l _ _ le

open scoped Classical in
theorem pot_bounds (i x) : 0 ≤ u.pot i p x ∧ u.pot i p x ≤ u.fund i p := by
  unfold pot fund
  constructor
  · focus_sum
    exact fun _ => u.capture_nonneg l ..
  · focus_sum
    exact fun _ => u.capture_le l ..

omit l

open scoped Classical in
/-- Expected gain conditioned on engagement with j (unnormalized). -/
def gain (i j p x y) := q.game.avg fun e =>
  if q.game.active j e then u.capture i p e y - u.capture i p e x else 0

open scoped Classical in
@[legal] theorem legal_gain : Legal u.gain := by unfold gain; legal

include l

open scoped Classical in
theorem gain_tab (i j x y) : u.gain i j p x y ≤ u.tab i j p := by
  unfold gain tab
  focus_sum
  intro
  split
  · exact (sub_le_self _ (u.capture_nonneg l ..)).trans (u.capture_le l ..)
  · exact le_rfl

open scoped Classical in
theorem gain_pot (i j) {x y} (le : x ≤ y) :
    u.gain i j p x y ≤ u.pot i p y - u.pot i p x := by
  unfold gain pot
  focus_sum
  intro
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (u.capture_mono l _ _ le)

omit l

open scoped Classical in
theorem gain_rule (i j x y) (f : ℝˢ → z.G.R)
    (hit : ∀ h, Rail.In (q.radius j) h → ∀ e, q.game.active j e →
      q.game.pick j e = q.toss j h →
      f h ≤ₐ[k.g.v] (u.capture i p e y - u.capture i p e x).val)
    (hf : Legal f := by legal) :
    (q.α j * (q.roll j).area f).val ≤ₐ[k.g.v] u.gain i j p x y := by
  unfold gain
  rw [q.game.law _ _ ?_,show q.game.p j = q.p j from rfl,q.mean _ _ ?_] <;> try legal
  have := q.circle_mass j
  vfocus_sum +ae
  intro h hh
  vfocus_sum
  intro e
  let e' := q.game.force j (q.toss j h) e
  have le := hit h ((q.roll j).in_supp hh) e' (q.game.active_force ..) (q.game.pick_force ..)
  change (q.α j * f h).val ≤ₐ[k.g.v] (q.α j * (u.capture i p e' y - u.capture i p e' x)).val
  xrtrop only [le,q.α_ok j]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
