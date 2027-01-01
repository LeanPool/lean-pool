/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sweep.Balance
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Targets, replies and slips of a sweep run -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {q : Sweep k I}
variable (u : q.Run)

open scoped Classical in
/-- The flag `u.x.T i`, the target of the run at coordinate `i`. -/
abbrev target (i) := u.x.T i

open scoped Classical in
/-- The lower bound of the circle's window around the target. -/
def floor (i) := (q.circle i).lower (u.target i)
open scoped Classical in
/-- The upper bound of the circle's window around the target. -/
def ceiling (i) := (q.circle i).upper (u.target i)
open scoped Classical in
/-- The answer `u.answer i d` clamped to the circle's window around the target. -/
def reply (i d) := (q.circle i).clamp (u.target i) (u.answer i d)

open scoped Classical in
/-- Ordinary (vertical) swing. -/
def vertical (i d) :=
  (q.circle i).swing (u.target i) (u.answer i d)

open scoped Classical in
/-- The slot expense: change in the cost (negative degree)
from target to clamped reply. -/
def expense (i d) :=
  (k.body (q.s i) 0).dg (u.target i) -
  (k.body (q.s i) 0).dg (u.reply i d)

open scoped Classical in
/-- Expense, less vertical allowance. -/
def debit (i d) :=
  u.expense i d - q.H * q.μ i * (u.vertical i d + q.r i)

open scoped Classical in
/-- The high gate state of the sheet at time `u.time t`. -/
def high (t) := u.x.high (u.time t)
open scoped Classical in
/-- The low gate state of the sheet at time `u.time t`. -/
def low (t) := u.x.low (u.time t)
open scoped Classical in
/-- The game receipt for the old and new plays, high and low states, tilt and cut at `t`. -/
def slip (t) := q.game.receipt (u.old t) (u.new t) (u.high t) (u.low t)
  (q.tilt (u.time t)) (u.Z.cut t)
open scoped Classical in
/-- The game reward for the old and new plays, high and low states and cut at `t`. -/
def chip (t) := q.game.reward (u.old t) (u.new t) (u.high t) (u.low t) (u.Z.cut t)

open scoped Classical in
/-- The area integral over `t` of the slip `u.slip t i d`. -/
def statement (i d) := q.field.area (fun t => u.slip t i d)
open scoped Classical in
/-- The area integral over `t` of the reward `u.chip t i d`. -/
def tip (i d) := q.field.area (fun t => u.chip t i d)

open scoped Classical in
@[legal] theorem legal_target : Legal (target (q := q)) := by unfold target; legal
open scoped Classical in
@[legal] theorem legal_floor : Legal (floor (q := q)) := by unfold floor; legal
open scoped Classical in
@[legal] theorem legal_ceiling : Legal (ceiling (q := q)) := by unfold ceiling; legal
open scoped Classical in
@[legal] theorem legal_reply : Legal (reply (q := q)) := by unfold reply; legal
open scoped Classical in
@[legal] theorem legal_vertical : Legal (vertical (q := q)) := by unfold vertical; legal
open scoped Classical in
@[legal] theorem legal_expense : Legal (expense (q := q)) := by unfold expense; legal
open scoped Classical in
@[legal] theorem legal_debit : Legal (debit (q := q)) := by unfold debit; legal
open scoped Classical in
@[legal] theorem legal_high : Legal (high (q := q)) := by unfold high; legal
open scoped Classical in
@[legal] theorem legal_low : Legal (low (q := q)) := by unfold low; legal
open scoped Classical in
@[legal] theorem legal_slip : Legal (slip (q := q)) := by unfold slip; legal
open scoped Classical in
@[legal] theorem legal_chip : Legal (chip (q := q)) := by unfold chip; legal
open scoped Classical in
@[legal] theorem legal_statement : Legal (statement (q := q)) := by unfold statement; legal
open scoped Classical in
@[legal] theorem legal_tip : Legal (tip (q := q)) := by unfold tip; legal

open scoped Classical in
theorem target_box (i) : (u.target i).box (q.wall i) :=
  (q.face i).box (u.x.target i)

open scoped Classical in
theorem floor_box (i) : (u.floor i).box q.A :=
  ((u.target_box i).shift _ (q.circle i).lo).mono (by cash only [q.cover i,q.radius_ok i |>.1])

open scoped Classical in
theorem reply_nudged (i d) : (u.reply i d).Nudged (u.target i) (q.radius i) :=
  (q.circle i).nudged ..

open scoped Classical in
theorem reply_box (i d) : (u.reply i d).box q.A :=
  ((u.reply_nudged i d).box (u.target_box i)).mono (by cash only [q.cover i])

open scoped Classical in
theorem floor_le (i d) : u.floor i ≤ u.reply i d :=
  (q.circle i).under _ _

open scoped Classical in
theorem ceiling_ge (i d) : u.reply i d ≤ u.ceiling i :=
  (q.circle i).over_clamp _ _

open scoped Classical in
theorem vert_bound (i d) : |u.vertical i d| ≤ q.r i :=
  (q.circle i).swing_bound ..

open scoped Classical in
theorem swing_eq (i d) :
    (u.reply i d).tr - (u.floor i).tr =
      q.μ i * (u.vertical i d + q.r i) := by
  have eq : u.vertical i d = (u.reply i d).ntr - (u.target i).ntr := rfl
  have w := k.weftOK (q.good_f i)
  have m : q.μ i = (z.X (q.s i)).volumeUnit := (k.unit_slot (q.good_f i)).symm
  rw [eq,Flag.ntr_eq,Flag.ntr_eq,floor,Span.lower,Flag.tr_shift,Scale.res_neg,m,r,← w.unit_X]
  field_simp [(z.X (q.s i)).volumeUnit_pos.ne']
  ring

open scoped Classical in
theorem high_cut (t i) : (u.high t i).1 = (u.ceiling i).cut t := by
  rw [ceiling,Span.upper,Flag.cut_shift]
  exact ((q.face i).equal (u.x.target i)
    ((u.together t).shift (q.radius_mark i))).symm

open scoped Classical in
theorem low_cut (t i) : (u.low t i).1 = (u.floor i).cut t := by
  change (u.target i).cut (u.time t + q.radius i) = _
  rw [← sub_neg_eq_add,floor,Span.lower,Flag.cut_shift]
  exact ((q.face i).equal (u.x.target i)
    ((u.together t).shift (q.radius_mark i).neg)).symm

open scoped Classical in
theorem slip_bound (t i d) :
    let a := q.H + 2 * q.κ * z.G.res q.A
    let C := (u.reply i d).cut t
    let L := (u.floor i).cut t
    let b := k.body (q.s i) 0
    b.d L - b.d C - a * (C.dim - L.dim) + u.chip t i d ≤ u.slip t i d := by
  intro a C L b
  rw [slip,Game.receipt,u.low_cut,u.high_cut]
  change _ ≤ b.d L + q.tilt (u.time t) * L.dim -
    (b.d C + q.tilt (u.time t) * C.dim) + u.chip t i d
  have le : L.dim ≤ C.dim := Sub.dim_mono (u.floor_le i d t)
  have e : q.tilt (u.time t) ≤ a := by unfold a; cash only [q.tilt_width (u.time t)]
  cash only [mul_le_mul_of_nonneg_right e (sub_nonneg.mpr le)]

open scoped Classical in
theorem statement_bound (i d) :
    u.debit i d + u.tip i d ≤ u.statement i d +
      q.r i * (k.body (q.s i) 0).vol + 4 * q.κ * z.G.res q.A * q.μ i * q.r i := by
  let L := u.floor i
  let C := u.reply i d
  let b := k.body (q.s i) 0
  have l : L.box _ := u.floor_box i
  have c : C.box _ := u.reply_box i d
  have h :
      b.dg L - b.dg C - (q.H + 2 * q.κ * z.G.res q.A) * (C.tr - L.tr) + u.tip i d
        ≤ u.statement i d := by
    rw [← sub_sub_sub_cancel_right (b.dg L) (b.dg C) (z.G.res (-q.A) * b.vol),
        b.dg_window l q.field.le _ q.field.lo q.field.hi,
        b.dg_window c q.field.le _ q.field.lo q.field.hi,
        ← sub_sub_sub_cancel_right C.tr L.tr (z.G.res (-q.A) * (z.X (q.s i)).dim),
        ← q.field.trace c,← q.field.trace l]
    unfold tip statement lineInt
    focus_sum
    exact fun t => u.slip_bound t i d
  unfold L C b at h
  rw [u.swing_eq,floor,Span.lower,Bundle.dg_shift,Scale.res_neg] at h
  have l : 0 ≤ 2 * q.κ * z.G.res q.A * q.μ i := by
    xrtrop only [q.κ_ok,q.span_ok,q.μ_ok i]
  have m := mul_le_mul_of_nonneg_left (abs_le.mp (u.vert_bound i d)).2 l
  unfold debit expense
  unfold r at h m ⊢
  linear_combination h + m

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep.Run
