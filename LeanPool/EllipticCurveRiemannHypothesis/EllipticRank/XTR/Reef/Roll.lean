/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Reef.Side
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.XTR.Reef.Splice

/-! # Tight sectors and roll quantities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

/-- The proposition that the sector `t` does not increase excess: `(t.see x).excess (t.see y) r ≤
x.excess y r` for all flags and `r`. -/
def Tight (t : V.Sector) :=
  ∀ (x y : V.Flag) r, (t.see x).excess (t.see y) r ≤ x.excess y r

section
variable (g : Bins G) (p : V.Flag) (i : g.Row)

theorem row_tight (q) : Tight (g.part q p i) := by
  intro x y r
  apply le_trans _ (Slices.excess (g.slices q p) x y r)
  refine Scale.single_le_sum (f := fun j => ((g.part q p j).see x).excess ((g.part q p j).see y) r)
    (by legal) (fun _ => Flag.excess_nonneg ..) i

theorem row_bill (a b c d : V.Flag) :
    ravg (fun q => ((g.part q p i).see a).quadGap ((g.part q p i).see b)
      ((g.part q p i).see c) ((g.part q p i).see d)) ≤
      a.quadGap b c d + g.loss a c p + g.loss b d p := by
  unfold Bins.loss; focus_sum; intro q
  refine le_trans ?_ (le_trans (Slices.sum_quadGap (g.slices q p) a b c d).le ?_)
  · exact Scale.single_le_sum (f := fun j => ((g.part q p j).see a).quadGap ((g.part q p j).see b)
      ((g.part q p j).see c) ((g.part q p j).see d)) (by legal) (fun _ => Flag.quadGap_nonneg ..) i
  · let s := g.slices q p
    linarith only [s.loss_nonneg a b,s.loss_nonneg b c,s.loss_nonneg c d,s.loss_nonneg d a]
end

theorem sector_dim (t : V.Sector) : t.obj.dim ≤ V.dim := by
  rw [Sector.dim_obj]
  exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (Sub.dim_le _) (Sub.dim_nonneg _))

variable {A : NSA.Obj.{0}} [locTier.Small A] {X : Board A V}
variable {f : Menu A} {m : G.R} {T : Scale}

/-- The dimension `t.obj.dim` of the object of the sector `t`. -/
def wt (t : V.Sector) := t.obj.dim
/-- The average over `x` of the energy between `t.see (X {i} x)` and `t.see (X ∅ x)`. -/
def tick (X : Board A V) (i : A) (t : V.Sector) :=
  ravg (fun x => e (t.see (X {i} x)) (t.see (X ∅ x)))

/-- The average over `x` of the quad gap of the four seen flags `t.see (X a x)`, `t.see (X b x)`,
`t.see (X c x)` and `t.see (X d x)`. -/
def rock (X : Board A V) (a b c d) (t : V.Sector) :=
  ravg (fun x => (t.see (X a x)).quadGap (t.see (X b x)) (t.see (X c x)) (t.see (X d x)))

@[legal] theorem legal_wt : Legal (@wt G κ C) := by unfold wt; legal
@[legal] theorem legal_tick : Legal (tick (V:=V) (A:=A)) := by unfold tick; legal
@[legal] theorem legal_rock : Legal (rock (V:=V) (A:=A)) := by unfold rock; legal

theorem rock_nn (a b c d t) (lx : Legal X := by legal) : 0 ≤ rock X a b c d t := by
  unfold rock; focus_sum; intro; exact Flag.quadGap_nonneg ..

/-- The proposition that `a, b, c, d` form a rectangle and each is disjoint from `s`. -/
def Away (s a b c d : HFinset A) :=
  Rect a b c d ∧ Off s a ∧ Off s b ∧ Off s c ∧ Off s d

/-- Sector observations with mean length localized at m;
mean singleton displacement and gap comparisons for induced flags.
Ask for flatness only away from pivot columns. -/
structure Roll (X : Board A V) (m : G.R) (s : HFinset A) (i : A)
    {J : NSA.Obj.{0}} [Testable J] [Nonempty J] (t : J → V.Sector) : Prop where
  legal : Legal t
  tight : ∀ j, Tight (t j)
  weight : Mild pebble m (ravg fun j => wt (t j))
  heavy : ¬ Small pebble m (ravg fun j => wt (t j))
  signal : ¬ Small pebble m (ravg fun j => tick X i (t j))
  flat : ∀ a b c d, Away s a b c d → Small beach m (ravg fun j => rock X a b c d (t j))

end OAI.NumberTheory.RankCircuits.XTR.Reef
