/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Phrase
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Unison

/-! # Chords, humming and resonance between flags -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj}
    {W : D.Obj}

/-- Solo tuning. (Bounds/nudges treated separately.) -/
structure Solo (fee : G.R) (X Y : V.Flag) (base out temp : W.Flag) : Prop where
  in_tr : Y.ntr =ₐ[2] X.ntr
  temp_tr : temp.ntr =ₐ[2] base.ntr
  owing : out.nowe temp 0 ≤ₐ[2] fee
  level : X.nd Y ^ 2 =ₐ[2] base.nd temp ^ 2

/-- The quadratic defect of `Y` against the segment from `L` to `H` at `t`. -/
def miss (Y L H : V.Flag) (t : ℝ) : G.R :=
  (1-G.ofReal t)*Y.nd L^2 + G.ofReal t*Y.nd H^2 -
    G.ofReal t*(1-G.ofReal t)*L.nd H^2 - Y.nd (L.seg H (std t)) ^ 2

/-- Conditions that the miss vanishes to precision `2` and the segment point is within `r` of the
base plus ramp. -/
structure Resonant (t r : ℝ) (base low high ramp : V.Flag) : Prop where
  gap : miss base low high t =ₐ[2] 0
  bleed : (low.seg high (std t)).nd (base + ramp)^2 ≤ₐ[2] G.ofReal r ^ 2

variable (P Q : Phrase)

/-- The weight `P.D / (P.D + Q.D)`. -/
def chord := P.D / (P.D + Q.D)
/-- The chord-weighted amplitude combination `(1-chord) * P.amp + chord * Q.amp`. -/
def amount := (1-chord P Q)*P.amp + chord P Q * Q.amp

/-- The flag `Y` scaled by the standard part of `amount P Q`. -/
def hum (Y : V.Flag) := Y.scale (std (amount P Q))

@[legal] lemma legal_hum :
    Legal (fun V : C.Obj => @hum G _ C V P Q) := by unfold hum; legal

open Velo
lemma chord_ok : UnitSeg (chord P Q) := by
  unfold UnitSeg chord
  refine ⟨div_nonneg P.pos.le (add_pos P.pos Q.pos).le, ?_⟩
  exact (div_le_one (add_pos P.pos Q.pos)).mpr (by linarith [Q.pos])

lemma chord_balance : (1-chord P Q)*P.D = chord P Q * Q.D := by
  have p := add_pos P.pos Q.pos
  unfold chord
  field_simp
  ring

lemma amount_nn : 0 ≤ amount P Q :=
  add_nonneg (mul_nonneg (chord_ok P Q).compl.1 P.amp_nn)
    (mul_nonneg (chord_ok P Q).1 Q.amp_nn)

lemma audible_hum (X : V.Flag) {Y} (b : Flag.box Y (1 / 2)) :
    Audible (X + hum P Q Y) X :=
  audible (Stage.nudged_add_right _ (b.scale _ _))

end OAI.NumberTheory.RankCircuits.Collision
