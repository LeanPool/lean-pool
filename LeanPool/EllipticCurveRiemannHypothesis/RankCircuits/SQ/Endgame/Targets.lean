/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Endgame.Game
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Relay.Lip
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Views, rows and poses of a tableau -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau

open Growth NSA Tally HX HX.Obj Square Square.Curve Setup Meter

open scoped Square.CastFees HX.Sizes DeckSums Sweep.SumPlus

variable {z : Station} {k : Setup z} {I : Type} [Fintype I]
variable (t : Tableau k I)

open scoped Classical in
/-- First and second anchor/global/main portraits. -/
def global : Bool → k.space.Flag
  | false => t.X
  | true => t.Y

open scoped Classical in
/-- The anchor `t.xa` for `false` and `t.ya` for `true`. -/
def view : Bool → t.AN
  | false => t.xa
  | true => t.ya

open scoped Classical in
/-- The family of flags `t.x` for `false` and `t.y` for `true`. -/
def row : Bool → t.Flags
  | false => t.x
  | true => t.y

open scoped Classical in
/-- The share `t.τ` for `false` and `0` for `true`. -/
def share : Bool → ℝˢ
  | false => t.τ
  | true => 0

open scoped Classical in
theorem alignment (j) : t.Alignment k t.m t.a (t.global j) (t.view j) (t.row j) :=
  match j with
  | false => t.valid.first
  | true => t.valid.second

open scoped Classical in
/-- Localized horizontal bill. -/
def horiz (F : t.AN) := (k.hEnergy t.a F).val

open scoped Classical in
/-- `D` lies on the anchor grid, has small horizontal cost, is near the view, and satisfies the
billing inequality. -/
structure Pose (j) (D : t.AN) : Prop where
  grid : D.On (t.game.face (anchor j)).grid
  cost : t.m.Mod (t.horiz D)
  near : (D.nd (t.view j)).val ≤ₐ[t.m.v] t.ε ^ 3
  bill (F : t.AN) (b : F.box (20*t.m.v)) (close : (F.nd t.ya).val ≺ t.b⁻¹) :
    -(t.share j) * t.ε ^ 2 ≲[t.ε ^ 2] t.peg j * (t.horiz F - t.horiz D)

open scoped Classical in
theorem view_fits (j) : (t.view j).Fits t.m := ⟨_,by xtrop,(t.alignment j).anchorBox⟩
open scoped Classical in
theorem row_fits (j i) : (t.row j i).Fits t.m := ⟨_,by xtrop,(t.alignment j).mainBox i⟩
open scoped Classical in
theorem global_fits (j) : (t.global j).Fits t.m := ⟨_,by xtrop,(t.alignment j).box⟩
open scoped Classical in
theorem y_fits (i) : (t.y i).Fits t.m := t.row_fits true i
open scoped Classical in
theorem x_fits (i) : (t.x i).Fits t.m := t.row_fits false i
open scoped Classical in
theorem X_fits : t.X.Fits t.m := t.global_fits false
open scoped Classical in
theorem Y_fits : t.Y.Fits t.m := t.global_fits true

open scoped Classical in
theorem pose (j) : ∃ D, t.Pose j D := by
  obtain ⟨-,ξ,ζ,mx,my,le,x,y,C,cn,cm,w⟩ := t.pay
  change ∀ F : t.AN, _ → _ ≤ₐ[t.m.v] t.horiz F + _ + _ at w
  obtain ⟨v,m,lo,⟨G,box,near,bill⟩⟩ :
      ∃ v, t.m.Mod v ∧
      (t.peg j * (v-ζ) ≲[t.ε ^ 2] t.share j * t.ε ^ 2) ∧
      AnchorRecovery k t.m t.ε t.a (t.view j) v := by
    cases j
    · exact ⟨ξ,mx,by simp only [peg,share]; xtrop only [le],x⟩
    · exact ⟨ζ,my,by simp only [peg,share]; xtrop only,y⟩
  obtain ⟨D,grid,n,-,e⟩ := t.game.round (anchor j) box
  change t.AN at D
  change D.Nudged G t.η at n
  have e' : t.horiz D ≤ t.horiz G := e
  have upper : t.horiz D ≤ₐ[t.m.v] v + t.ε ^ 3 := by
    change t.horiz G ≤ₐ[t.m.v] _ at bill; xtrop only [bill,e']
  refine ⟨D,grid,?_,?_,?_⟩
  · have db : D.box (2*t.m.v) := (t.game.face (anchor j)).box grid
    have fit : D.Fits t.m := ⟨_,by xtrop only,db⟩
    have fy : t.ya.Fits t.m := t.view_fits true
    xtrop only [fit.nd fy,cm,my,w D (db.mono (by xtrop +cash only)),upper,m]
  · xrtrop only [near,D.nd_triangle G (t.view j),
      n.nd_step (by xtrop only) (by xtrop only)]
  · intro F b close
    xtrop +cash only [close,cm,lo,w F b,upper]

open scoped Classical in
/-- `Y` lies on the grid of the main point `i` and has small energy cost for slot `t.s i`. -/
structure Target (i) (Y : t.Flag i) : Prop where
  grid : Y.On (t.game.face (main i)).grid
  cost : t.m.Mod (k.energy (t.s i) Y).val

open scoped Classical in
theorem good_anchor_f : t.a.Good k.f := t.game.good_f (anchor true)
open scoped Classical in
theorem good_f (i) : (t.s i).Good k.f := t.game.good_f (main i)

variable {t}

open scoped Classical in
theorem Pose.paid {j D} (h : t.Pose j D) : k.PaidFlag t.a D := by
  refine t.game.paid_face (anchor j) h.grid ?_
  change k.f.Mod ((k.body t.a 0).dg D).val
  have e : t.m.Mod (k.hEnergy t.a D).val := h.cost
  xtrop only [e,t.good_anchor_f,k.horiz_degree t.good_anchor_f D]

variable {i : I} {T : t.Flag i}

open scoped Classical in
theorem Target.box (h : t.Target i T) : T.box (12*t.m.v) :=
  (t.game.face (main i)).box h.grid

open scoped Classical in
theorem Target.fits (h : t.Target i T) : T.Fits t.m := ⟨_,by xtrop,h.box⟩

open scoped Classical in
theorem Target.paid (h : t.Target i T) : k.PaidFlag (t.s i) T := by
  refine t.game.paid_face (main i) h.grid ?_
  change k.f.Mod ((k.body (t.s i) 0).dg T).val
  xtrop only [h.cost,k.energy_degree (t.good_f i) T]

open scoped Classical in
theorem Target.afford (h : t.Target i T) : t.game.Affordable t.m (main i) T :=
  ⟨h.fits,h.paid,h.cost⟩

variable (t)
open scoped Classical in
theorem afford (j i) : t.game.Affordable t.m (main i) (t.row j i) :=
  ⟨t.row_fits j i, ((t.alignment j).main i).paid, (t.alignment j).cost i⟩

open scoped Classical in
theorem link (i j) : t.game.DeepLink t.m (main i) (anchor j) :=
  ⟨t.ridge.link i j, by xtrop, t.good_m i,t.deep,t.valid.clear i⟩

end OAI.NumberTheory.RankCircuits.SQ.Eng.Tableau
