/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Seat
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Still
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Torque.Toll.Skirt
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Assembly.Height

/-! # Debits, tolls and vouchers for flags -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees

namespace SQ.Fixture

variable {z : Station} (k : Fixture z)

/-- The quantity `39 * k.tax s + 32 * r * s.nu`. -/
@[trop_unfold] def debit (s : Slot) (r : ℝˢ) : ℝˢ :=
  39*k.tax s + 32*r*s.nu

/-- The debit at `r` divided by `s.mu`. -/
@[trop_unfold] def toll (s : Slot) (r : ℝˢ) : ℝˢ :=
  k.debit s r / s.mu

/-- Certificate that `F` is boxed and unruffled, with `r ≥ 0` and degree at least `-k.debit s r` up
to the allowed error. -/
structure Voucher (s : Slot) (F : (z.X s).Flag) (r : ℝˢ) : Prop where
  nonneg : 0 ≤ r
  box : F.box 2
  unruffled : z.Unruffled s F
  price : -(k.debit s r) ≤ₐ[z.u.v] (k.bank s).dg F

variable {s : Slot}

lemma voucher_rampX (hs : s.Mod z.u) : k.Voucher s (z.rampX s) 0 where
  nonneg := le_rfl
  box := (z.rampX_box s).mono (by norm_num)
  unruffled := z.rampX_unruffled (by trop)
  price := by trop only [k.rampX_lower hs]

open Pas in
lemma voucher_striped (hs : s.Mod z.u)
    {S : NSA.Obj.{0}} [HIdx S] (w : Hawser z S)
    {F : (z.X s).Flag} (hf : F.box 1)
    {f} (h : (w.cold s).Striped f F) :
    k.Voucher s F 0 where
  nonneg := le_rfl
  box := hf.mono (by norm_num)
  unruffled := w.striped_unruffled (by trop) h
  price := by trop only [k.striped_lower w hs hf h]

namespace Voucher

variable {k} {F : (z.X s).Flag} {r : ℝˢ} (v : k.Voucher s F r)
include v

lemma bound (hs : s.Mod z.u) :
    |((k.bank s).dg F : ℝˢ)| ≤ₐ[z.u.v] k.debit s r := by
  trop only [v.price,v.nonneg,k.bank_upper hs v.box]

lemma ticket (hs : s.Good z.u) :
    |((k.bank s).height F : ℝˢ)| ≤ₐ[z.u.v] k.toll s r := by
  have d := z.dim_X (s := s) (by trop)
  have u := (z.X s).volumeUnit_eq (by rw [d]; rtrop only [hs])
  rw [height,u,d]
  xrtrop only [hs,v.bound hs.1]

end Voucher
end SQ.Fixture
end OAI.NumberTheory.RankCircuits
