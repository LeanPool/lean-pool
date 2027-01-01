/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.ScalarTune
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Console
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.TunedTrack
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Singing and resonance for phrases -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Prism Square Igneous Freeze VF ScaleSeq Por Assembly Window

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

variable {R} {r : Grove} {S : Session R r}

namespace Pickup
variable {n : ℤ} {s : Slot} {V : z.main.H.Obj} {c : Car V}
variable (A : Pickup S n s c)

open Pas
variable {b : Board lane V}

lemma sing {x} (p : Pitch s.a x) (u : A.Console b)
    (f : File gS b A.slope.flag) (P : Phrase) :
    A.plays P (iid lane) := by
  have sc := Solo.fold (R.venue A.sector) u.toVenue (R.y_file A.sector).book
      (R.vote_book A.sector P)
    u.head (u.output P) (u.template f P) (A.plays_const P p)
  exact sc

variable {m : ℤ} {t : Slot} (B : Pickup S m t c)

lemma resonate {P Q : Phrase} {x y err}
    (p : Pitch s.a x) (q : Pitch t.a y)
    (k : Counter S n m P Q x y err)
    (u : A.Console b) (v : B.Console b)
    (eq : A.slope = B.slope)
    (f : File gS b A.slope.flag) :
    A.sync B P Q err (iid lane) := by
  have w : Book gS b (fun _ => hum P Q A.slope.flag) := f.book.scale (by trop)
  have sc := Resonant.fold u.toVenue u.head (u.template f P) (v.template (eq ▸ f) Q) w
    (A.sync_const B p q k eq)
  exact sc

end Pickup
end OAI.NumberTheory.RankCircuits.Collision
