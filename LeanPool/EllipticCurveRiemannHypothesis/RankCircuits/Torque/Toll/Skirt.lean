/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Basis
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.STA.Restrict
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Stairs.Cold

/-! # Lower bounds for suffix and ramp flags under thinning -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees

namespace SQ.Fixture

lemma thin_self (s : Slot) {r} (hr : Stairs.StairFrac r) :
    (s.thin r).self ≤ s.self := by
  have e : (s.thin r).self = r^2*s.self := by
    simp only [Slot.self, Slot.ell, s.thin_I, s.thin_t hr, s.thin_nu hr]
    ring
  rw [e]
  exact mul_le_of_le_one_left s.self_pos.le (pow_le_one₀ hr.1.le hr.2.le)

variable {z : Station} (k : Fixture z)
variable {s : Slot}

lemma suffixX_lower (hs : s.Mod z.u) {r} (hr : Stairs.StairFrac r) :
    -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d (z.suffixX s r) := by
  let t := s.thin r
  have le : t ≤ s := s.thin_le _
  have ht : t.Mod z.u := by
    simp only [t, Slot.Mod, Slot.a, s.thin_I, s.thin_t hr]
    trop
  have price : (k.bank s).Budget z.u (k.bank t) (z.res s t) (z.tax t) :=
    z.slot_res (by trop) le (by trop) k.worn_base
  have g := price.grade ⊤ ⊥
  simp only [d_top, d_bot, Scale.R.val_zero, add_zero, Hom.stop, Hom.preimage_bot, le_top,
      inf_of_le_right, Hom.pass, Hom.image_top, bot_le, sup_of_le_left] at g
  unfold Station.suffixX
  xrtrop only [g, k.bank_covers t, thin_self s hr, k.vol_lower hs,
    k.d_upper ht (z.res s t).range] unfold [t]

lemma rampX_lower (hs : s.Mod z.u) :
    -(7*k.tax s) ≤ₐ[z.u.v] (k.bank s).dg (z.rampX s) := by
  apply k.bank_window hs ((z.rampX_box s).mono (by norm_num))
  refine (z.rampX_follows (by trop : z.Live s)).all
    (fun U => -(3*k.tax s) ≤ₐ[z.u.v] (k.bank s).d U)
      ?_ ?_ (fun _ => k.suffixX_lower hs)
  · rw [d_top]
    trop [k.vol_lower hs]
  · rw [d_bot]
    rtrop

end SQ.Fixture
end OAI.NumberTheory.RankCircuits
