/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Flags.Pair

/-! # Indicator flags of subobjects -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Sub

open NSA Growth

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}

theorem indicator_lift (u : V.Sub) (f : V.Sub → G.R) (l : Legal f := by legal) :
    u.flag.lift f = f u - f ⊥ := by
  have k := Piece.integral_stair (G:=G) 1 G.mod_one (f u - f ⊥)
  rw [Scale.res_one, one_mul] at k
  rw [← k]
  layer t
  rw [cut_flag,Flag.cut_zero]
  split_ifs <;> rtrop

theorem indicator_tr (u : V.Sub) : u.flag.tr = u.dim := by
  rw [Flag.tr, u.indicator_lift _,dim_bot,sub_zero]

theorem indicator_pair (u : V.Sub) (X : V.Flag) : u.flag.pair X = X.moment u := by
  rw [Flag.pair,u.indicator_lift _,Flag.moment_bot,sub_zero]

theorem indicator_inf (u v : V.Sub) : (u ⊓ v).flag = u.flag ⊓ v.flag := by
  ext1; simp; split_ifs <;> simp

theorem indicator_over (u v : V.Sub) : u.flag.over v.flag = u.leak v := by
  have := Flag.tr_sort u.flag v.flag
  rw [← indicator_inf] at this
  rw [Flag.over_eq,leak, ← indicator_tr, ← indicator_tr]
  trop

end OAI.NumberTheory.RankCircuits.HX.Obj.Sub
