/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Lens
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FW.Cube

/-! # Stored views and marching maps -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : ★(Stage)} {V : C.Obj} (a : Console p V)

open FW

open scoped Classical in
/-- The internal real corresponding to `p.coin`. -/
@[internal] def prize (p : ★(Stage)) : ℝˢ := ★(p.coin)
open scoped Classical in
/-- The internal real corresponding to `p.streak`. -/
@[internal] def mist (p : ★(Stage)) : ℝˢ := ★(p.streak)

open scoped Classical in
/-- The internal step given by a scene `s` and a pending colour `i`. -/
@[internal] def move {s : Scene p} {i : Color} (h : s.Pending i) : Steps p :=
  ★(⟨s,i,h⟩)

open scoped Classical in
/-- The internal mask of the scene `s`. -/
@[internal] def stageMask (s : Scene p) : Masks p := ★(scene s)
open scoped Classical in
/-- The window of seats of the mask of the scene `s`. -/
@[internal] def stageScope (s : Scene p) : Window p := ★(Seat (scene s))

open scoped Classical in
/-- State subobject. -/
def store (s : Scene p) := a.view (stageScope s)

open scoped Classical in
@[legal] theorem legal_store : Legal a.store := by unfold store; legal

variable (r : Stories p)

open scoped Classical in
/-- State edge operator, identity if not pending. -/
def march (s : Scene p) (i : Color) :=
  if h : s.Pending i then a.run r (move h) else Hom.id V

open scoped Classical in
@[legal] theorem legal_march : Legal (a.march r) := by unfold march; legal

open scoped Classical in
/-- FW skeleton for any recipe. -/
def avatar : Skeleton p V where
  store := a.store
  edge := a.march r
  unit := G.res (prize p)
  signal := G.res (mist p)

variable (s : Scene p) (i : Color)

open scoped Classical in
theorem march_fixed (h : ¬ s.Pending i) : a.march r s i = Hom.id V :=
  dite_eq_right h

open scoped Classical in
theorem march_eq (h : s.Pending i) : a.march r s i = a.run r (move h) :=
  dite_eq_left h

open scoped Classical in
theorem march_sends (h : s.Pending i) :
    (a.march r s i).image (a.store s) ≤ a.store (s.push i 1) := by
  rw [march_eq _ _ _ _ h]
  apply a.play_sends
  standardize
  refine ⟨r.gate _,fun z _ _ ne _ => ?_⟩
  obtain ⟨_,_,path,_⟩ := Recipe.edge ne
  exact ⟨path.dst.1.false,path.dst.2⟩

open scoped Classical in
theorem march_square (j) (ne : i ≠ j) (hi : s.Pending i) (hj : s.Pending j) :
    (a.march r (s.push i 1) j).comp (a.march r s i) =
      (a.march r (s.push j 1) i).comp (a.march r s j) := by
  have hi' : (s.push j 1).Pending i := by
    standardize with ne hi; exact (push_pending 1 ne).mpr hi
  have hj' : (s.push i 1).Pending j := by
    standardize with ne hj; exact (push_pending 1 (Ne.symm ne)).mpr hj
  rw [a.march_eq r _ _ hi, a.march_eq r _ _ hj, a.march_eq r _ _ hi', a.march_eq r _ _ hj']
  apply a.cross
  standardize with ne
  exact Diamond.make (f:=⟨s,i,hi⟩) (g:=⟨s,j,hj⟩) rfl ne

end Console
end OAI.NumberTheory.EllipticRank.Geo
