/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.InclineLens
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.SlopeBar
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Slopes for lenses of a session -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Session
variable {R} {r : Grove} (S : Session R r)

variable {i j : ℤ} {s t : Slot}
variable (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j)

/-- The car of the hot table for the lens of the pairing. -/
abbrev lensCar := S.hot.lens hs ht ij

/-- The lower slope of the lens of the pairing. -/
abbrev loSlope := InclineLens.lo (S.pairing hs ht ij)

lemma loSilent : (S.loSlope hs ht ij).Silent (S.lensCar hs ht ij) := by
  refine Slope.silent _ _ fun x p e => ?_
  have hs' := tag_thin hs p e
  have f := S.hot.focus hs ht ij hs' ht (s.thin_le x) le_rfl
  exact ⟨_,_,_,f,rfl,(S.hot.lens_law _ _ _).trans (S.hot.lens_law _ _ _).symm⟩

/-- The upper slope of the lens of the pairing. -/
abbrev hiSlope := InclineLens.hi (S.pairing hs ht ij)

lemma hiSilent : (S.hiSlope hs ht ij).Silent (S.lensCar hs ht ij) := by
  refine Slope.silent _ _ fun x p e => ?_
  have hs' := tag_thin ht p e
  have f := S.hot.focus hs ht ij hs hs' le_rfl (t.thin_le x)
  exact ⟨_,_,_,f,rfl,(S.hot.lens_law _ _ _).trans (S.hot.lens_law _ _ _).symm⟩

lemma lo_slope_via {d : ℝˢ} (k : Size d ε)
    (u : r.tube z.main s d ⟶ₕ z.main.Lens s t r.p)
    (e : u.comp (r.into z.main s d) = z.main.lo s t r.p) :
    (S.slopeBar hs k).flag.Via u (S.loSlope hs ht ij).flag := by
  refine Slope.via _ _ fun x _ => ?_
  rw [S.tailBar_image,e]
  exact InclineLens.lo_suffix _ _

lemma hi_slope_via {d : ℝˢ} (k : Size d ε)
    (u : r.tube z.main t d ⟶ₕ z.main.Lens s t r.p)
    (e : u.comp (r.into z.main t d) = z.main.hi s t r.p) :
    (S.slopeBar ht k).flag.Via u (S.hiSlope hs ht ij).flag := by
  refine Slope.via _ _ fun x _ => ?_
  rw [S.tailBar_image,e]
  exact InclineLens.hi_suffix _ _

lemma lensCross :
    0 ≤ (S.loSlope hs ht ij).flag.npair (S.hiSlope hs ht ij).flag :=
  InclineLens.cross _

end Session
end OAI.NumberTheory.RankCircuits.Collision
