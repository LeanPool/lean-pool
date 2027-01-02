/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectral.Change
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Bow
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Archive.Actor
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Harp.Rod

/-! # The harp: lines, stages and spectra -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Rack

open EC Spectral

variable {E : Env} (r : Rack) (j : Job E)

open scoped Classical in
/-- The lines: functions from tone space to `j.K`. -/
abbrev Line := r.ToneSpace j → j.K
open scoped Classical in
/-- The stages: matrices over the actors with entries in `j.K`. -/
abbrev Stage := Matrix (r.Actor j) (r.Actor j) j.K

open scoped Classical in
/-- The pitch bicharacter on registries, the product of `j.bow`. -/
def pitch : Bichar (r.Registry j) j.K := j.bow.pi _

open scoped Classical in
theorem pitch_perfect : (r.pitch j).Perfect := j.bow_perfect.pi _

open scoped Classical in
/-- The shift of registries on actors, adding to the first component and colored by the tile. -/
def strum : Shift (r.Registry j) (r.Actor j) r.Tile where
  go x := actorShift (fun _ => x)
  color := Prod.fst
  zero := by
    intro a; simp only [actorShift_apply,zero_add,Prod.mk.eta]
  add := by
    intro x y a; simp only [actorShift_apply,add_assoc]
  inv _ _ := rfl

open scoped Classical in
/-- The spectrum of the strum shift, using that the pitch is perfect. -/
def soundboard [Fintype (r.Actor j)] [DecidableEq (r.Actor j)] :
    Spectrum j.K (r.Actor j) (r.ToneSpace j) :=
  (r.strum j).spec (r.pitch_perfect j)

variable {r j}

open scoped Classical in
/-- The Fourier action of spectral arrays. -/
def play (u : r.Line j) : r.Stage j :=
  letI := Classical.typeDecidableEq (r.Actor j)
  (r.strum j).mat (r.pitch j) u

open scoped Classical in
/-- The line `p ↦ c p.1` determined by the tile coloring `c`. -/
def shade (c : r.Tile → j.K) : r.Line j :=
  fun p => c p.1

open scoped Classical in
/-- The line performing a register shift. -/
def hum (x : r.Stroke j) : r.Line j :=
  fun p => r.pitch j p.2 (x p.1)

open scoped Classical in
theorem hum_ne (x : r.Stroke j) (p : r.ToneSpace j) : hum x p ≠ 0 :=
  (r.pitch j).ne_zero _ _

open scoped Classical in
theorem recall_bow (v : r.Cord) (p : r.ToneSpace j) (z) :
    j.bow (recalled v p) z = hum (strikeCord v z) p := by
  simp only [recalled,hum,pitch,strikeCord,Bichar.pi_apply,Bichar.sum_left,
    Bichar.zsmul_left,Bichar.zsmul_right]

section
variable [DecidableEq (r.Actor j)]

open scoped Classical in
theorem play_eq (u : r.Line j) :
    play u = (r.strum j).mat (r.pitch j) u := by
  rename_i d
  have : d = Classical.typeDecidableEq _ := Subsingleton.elim ..
  subst d; rfl

open scoped Classical in
theorem play_shade (c : r.Tile → j.K) :
    play (shade c) = Matrix.diagonal (fun a => c a.1) := by
  rw [play_eq]; exact (r.strum j).color_mat (r.pitch_perfect j) c

open scoped Classical in
omit [DecidableEq (r.Actor j)] in
theorem strum_eq (a b : r.Actor j) (x : r.Stroke j) :
    a = (r.strum j).go (x a.1) b ↔ a = actorShift x b := by
  change (a = (b.1,x a.1 + b.2.1,b.2.2)) ↔ _
  rw [actorShift_apply]
  constructor
  · intro h
    have e := congrArg Prod.fst h
    change a.1 = b.1 at e
    rwa [e] at h
  · rintro rfl; rfl

open scoped Classical in
theorem play_const (x : j.K) :
    play (r := r) (j := j) (fun _ => x) = x • (1 : r.Stage j) :=
  (play_shade (fun _ => x)).trans (by
    ext; rw [Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply]
    split <;> simp)

open scoped Classical in
theorem play_hum (x : r.Stroke j) (a b : r.Actor j) :
    play (hum x) a b = if a = actorShift x b then 1 else 0 := by
  simp only [play_eq, ← strum_eq]
  simpa only [one_mul] using! (r.strum j).mode (r.pitch_perfect j) (fun _ => 1) x a b

variable [Fintype (r.Actor j)]

open scoped Classical in
theorem soundboard_mat (u : r.Line j) :
    (r.soundboard j).mat u = play u := (play_eq u).symm

open scoped Classical in
theorem soundboard_den :
    (r.soundboard j).den = Nat.card (r.Registry j) := (Nat.card_eq_fintype_card).symm

end

open scoped Classical in
theorem play_mul [Fintype (r.Actor j)] (u v : r.Line j) :
    play (u*v) = play u * play v := by
  rw [← soundboard_mat,map_mul,soundboard_mat,soundboard_mat]

open scoped Classical in
theorem play_add (u v : r.Line j) :
    play (u+v) = play u + play v :=
  letI := Classical.typeDecidableEq (r.Actor j)
  (r.strum j).mat_add (r.pitch j) u v

open scoped Classical in
@[simp] theorem play_one [DecidableEq (r.Actor j)] : play 1 = (1 : r.Stage j) :=
  play_shade (fun _ => 1)

open scoped Classical in
@[simp] theorem play_zero : play 0 = (0 : r.Stage j) :=
  letI := Classical.typeDecidableEq (r.Actor j)
  (play_shade (fun _ => 0)).trans Matrix.diagonal_zero

open scoped Classical in
/-- Array from a point readout. -/
def pluck (rod : r.Rod j) (f : Grid j.d → j.K) : r.Line j := f ∘ rod

open scoped Classical in
/-- One-axis play as a combination of actual shifts by a grid element. -/
theorem play_recall [DecidableEq (r.Actor j)] (v : r.Cord) (f : Grid j.d → j.K)
    (a b : r.Actor j) :
    play (pluck (recalled v) f) a b =
      ∑ z, if a = actorShift (strikeCord v z) b then kern j.bow f z else 0 := by
  rw [play_eq]
  have h := Shift.row_affine (s := r.strum j) (r.pitch_perfect j) j.bow_perfect
    (fun x => recalled v (a.1,x)) (fun z => strikeCord v z a.1) (fun _ => 1)
    (fun x z => by rw [one_mul]; exact recall_bow v (a.1,x) z)
    (i := a) (v := f) (u := pluck (recalled v) f) (fun _ => rfl) b
  simpa only [mul_one,strum_eq] using h

end OAI.NumberTheory.RankCircuits.Igneous.Rack
