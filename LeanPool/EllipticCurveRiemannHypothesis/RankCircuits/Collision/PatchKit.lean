/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Pixels
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.PatchTone
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Pane
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Patch kits for staged cells and lenses -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

namespace Session
variable {R} {r : Grove} (S : Session R r)

variable (u : Por.Span F ξ ε)

include S u in
lemma stage : Por.Stage F ξ ε r :=
  ⟨u,R.sharp,S.hp,S.zone,S.well.2.2⟩

variable {s t : Slot} {i j : ℤ} {w h : ℝˢ}
lemma patch_cell (W : Size w ε) (H : Size h ε)
    (hs : r.Tag ε i s) (f : (r.pane w h).Fits z.main s) :
    (S.cell W H hs f).Patch ((S.stage u).rectM W H).deck :=
  ⟨(S.stage u).land hs,(S.stage u).shutter_link W H hs f⟩

variable (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j)

lemma patch_lo : (S.lo hs ht ij).Patch ((S.stage u).lensM hs ht ij).deck :=
  ⟨(S.stage u).land hs,((S.stage u).lo_wire hs ht ij).link⟩

lemma patch_hi : (S.hi hs ht ij).Patch ((S.stage u).lensM hs ht ij).deck :=
  ⟨(S.stage u).land ht,(S.stage u).hi_link hs ht ij⟩

end Session
end OAI.NumberTheory.RankCircuits.Collision
