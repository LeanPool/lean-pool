/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Sweep.Ribbon
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Base and core terms of the sweep objective -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep

open Growth NSA Tally HX HX.Obj Square Square.Curve Meter

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (q : Sweep k I)
open scoped Classical in
/-- A global flag and its cardwise portraits within bounds. -/
structure Team (P : k.space.Flag) (V : q.Cards) : Prop where
  box : P.box q.A
  fixed : k.FixedFlag P
  boxed (i) : (V i).box q.A
  portrait (i) : k.Portrait (q.s i) P (V i)

open scoped Classical in
/-- The height of the flag `P` plus `q.κ/2` times its squared `nnorm`. -/
def base (P : k.space.Flag) := k.height P + q.κ * P.nnorm^2/2

open scoped Classical in
/-- Sweep objective. -/
def objective (T : q.Cards) (P : k.space.Flag) (V : q.Cards) :=
  q.base P + ∑ i, q.α i * q.ν i * huber (q.web i (V i)) (q.web i (T i)) (q.r i)

open scoped Classical in
/-- The area integral over `t` of `q.raw t` evaluated on the cut of `P` at `t`. -/
def core (P : k.space.Flag) := q.field.area (fun t => q.raw t (P.cut t))

open scoped Classical in
private theorem core_eq {P : k.space.Flag} (h : P.box q.A) :
    q.core P =
      (-k.globalSec.dg P +
       q.κ * ((P.pair P - z.G.res (-q.A)^2 * k.space.dim)/2) -
       q.H * (P.tr - z.G.res (-q.A) * k.space.dim)) / k.space.volumeUnit := by
  have g : k.globalSec.dg P = q.field.area (fun t => k.globalSec.d (P.cut t)) := by
    rw [Curve.Bundle.dg,h.lift q.field.le _ q.field.lo q.field.hi]
    rw [Curve.Bundle.d_top,Curve.Bundle.d_bot,k.globalSec_vol,
      mul_zero,mul_zero,sub_zero,zero_add]
    rfl
  rw [g,← q.field.moment h,← q.field.trace h]
  unfold core raw
  focus_sum; intro; ring

open scoped Classical in
theorem core_diff {P Q : k.space.Flag} (p : P.box q.A) (r : Q.box q.A) :
    q.core P - q.core Q =
      q.base P - q.base Q - q.H * (P.ntr - Q.ntr) := by
  have eq (X : k.space.Flag) : X.nnorm^2 = X.pair X / k.space.volumeUnit := by
    rw [Flag.nnorm_sq,← X.pair_finePt,Arena.Pt.pair_self]
  rw [q.core_eq p,q.core_eq r,base,base,eq,eq,Flag.ntr_eq,Flag.ntr_eq,
    height,height,← k.unit_space]
  ring

namespace Run

variable {q} (u : q.Run)

open scoped Classical in
theorem breakdown (P) :
    u.cost P = q.core P + ∑ i, u.component i P := by
  unfold cost price core component
  have e : q.field.area (fun t => ∑ i, u.tax t (P.cut t) i) =
      ∑ i, q.field.area (fun t => u.tax t (P.cut t) i) := by
    focus_sum +swap [q.field.area]
    intro; rfl
  rw [← e]
  focus_sum; intro; rfl

open scoped Classical in
theorem represents (p : u.Paid)
    {P Q V W} (a : q.Team P V) (b : q.Team Q W) :
    (u.cost P - u.cost Q).val =ₐ[k.g.v]
      (q.objective u.x.T P V - q.objective u.x.T Q W).val := by
  have e :
      ((∑ i, u.component i P) - ∑ i, u.component i Q).val =ₐ[k.g.v]
      ((∑ i, u.penalty i (V i)) - (∑ i, u.penalty i (W i)) + q.H * (P.ntr-Q.ntr)).val := by
    rw [q.H_sum,← mul_div_right_comm]
    vfocus_sum
    intro i
    exact u.component_diff i p (a.portrait i) (b.portrait i) (a.boxed i) (b.boxed i)
  rw [u.breakdown,u.breakdown]
  unfold penalty at e
  unfold objective
  xrtrop only [e,q.core_diff a.box b.box]

open scoped Classical in
theorem optimal (p : u.Paid)
    {V P W} (self : q.Team u.Z V) (comp : q.Team P W)
    (x : z.G.R) (lo : 0 ≤ x) (hi : x ≤ 1) :
    (q.objective u.x.T u.Z V + q.κ * x * P.nowe u.Z (-x)).val
      ≤ₐ[k.g.v] q.objective u.x.T P W := by
  xrtrop -triggers only [u.cost_le comp.box comp.fixed x lo hi,u.represents p self comp]

open scoped Classical in
theorem team (p : u.Paid) (d : I → q.game.D) :
    q.Team u.Z (fun i => u.answer i (d i)) where
  box := q.tape.box u.grid
  fixed := (u.clean p).fixed
  boxed i := q.tape.box (u.answer_grid i _)
  portrait i := u.portrait p i _

end Run

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sweep
