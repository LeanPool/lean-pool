/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Token
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Settle
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WFlags.Honor

/-! # Charge and ticket bounds -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees

namespace SQ.Setup

variable {z : Station} (k : Setup z)
variable {s : Slot} (hs : s.Good k.f)
variable {F : (z.X s).Flag} {r : ℝˢ} (v : k.Voucher s F r) (mr : k.f.Mod r)
include hs v mr

lemma charged :
    (k.body s 0).dg F =ₐ[k.f.v] (k.bank s).dg F := by
  as_aux_lemma =>
    have m : k.f.Mod ((k.bank s).dg F) := by
      trop only [hs,mr,v.bound (by trop)]
    exact k.dg_strong hs (by trop) (v.box.fits (by trop)) (by trop) (by trop)
      v.unruffled.settled m

lemma ticket :
    |((k.body s 0).height F : ℝˢ)| ≤ₐ[k.f.v] k.toll s r := by
  have d := z.dim_X (s := s) (by trop)
  have u := (z.X s).volumeUnit_eq (by rw [d]; rtrop only [hs])
  have t : |((k.body s 0).dg F : ℝˢ)| ≤ₐ[k.f.v] k.debit s r := by
    trop only [v.bound (by trop), k.charged hs v mr]
  rw [height, u,d]
  xrtrop only [hs,t]

end SQ.Setup
end OAI.NumberTheory.RankCircuits
