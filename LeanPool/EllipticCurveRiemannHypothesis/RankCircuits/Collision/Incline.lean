/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Profiles
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.ND
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Track

/-! # Inclined slopes and their signals -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

open Stairs

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

/-- A nested chain of suffix subobjects, parametrized by codimension. -/
structure Slope (V : C.Obj) where
  /-- The suffix subobject of `V` at each real codimension parameter. -/
  tail : ℝˢ → V.Sub
  legal : Legal tail
  nested : Nested tail
  fair {r} : StairFrac r → (tail r).dim = (1-G.res r)*V.dim

attribute [legal] Slope.legal

namespace Slope

variable (S : Slope V)

/-- The ramp flag of the tail of the slope. -/
abbrev flag := ramp S.tail
lemma fairFlag : Fair S.tail S.flag := S.nested.fair fun _ => S.fair
lemma follows : Follows S.tail S.flag := S.fairFlag.toFollows
lemma box : S.flag.box (1/2) := S.follows.box

lemma ntr : S.flag.ntr = 0 := by rw [Flag.ntr_eq,S.fairFlag.tr,zero_div]

lemma norm_sq (v : V.volumeUnit = V.dim) : S.flag.nnorm^2 = spread G := by
  rw [← Flag.npair_self,Flag.npair_eq,S.fairFlag.spread,
    ← v,mul_div_cancel_right₀ _ V.volumeUnit_pos.ne']

lemma via (R : Slope W) {f : V ⟶ₕ W}
    (h : ∀ r, StairFrac r → f.image (S.tail r) ≤ R.tail r) :
    S.flag.Via f R.flag := S.follows.via R.follows h

/-- The cell type of the grid of the scale `G`. -/
abbrev index (G : Scale) := (grid G).cell

/-- The profile of the tail at `X` and cell `i`, times the inverse volume unit. -/
def signal (X : V.Flag) (i : index G) :=
  profile S.tail X i * V.volumeUnit⁻¹

@[legal] theorem legal_signal : Legal S.signal := by unfold signal profile; legal

lemma signal_readout (X : V.Flag) (i : index G)
    (v : V.volumeUnit = V.dim) (w : W.volumeUnit = W.dim)
    {f : V ⟶ₕ W} (p : f.Surjective) (e : S.tail (frac i) = f.ker) :
    S.signal X i = G.res (frac i) * (X.ntr - (p.push X).ntr) := by
  have d : W.volumeUnit = G.res (frac i)*V.volumeUnit := by
    have h := S.fair (part i)
    rw [e,ker_dim p] at h
    rw [v,w]
    linear_combination -h
  rw [signal,profile_kernel X i p e,Flag.ntr_eq,Flag.ntr_eq]
  field_simp [W.volumeUnit_pos.ne',V.volumeUnit_pos.ne']
  rw [d]
  ring

end Slope
end OAI.NumberTheory.RankCircuits.Collision
