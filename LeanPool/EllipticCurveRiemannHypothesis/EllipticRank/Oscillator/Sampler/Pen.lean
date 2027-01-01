/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Oscillator.Sampler.Booking
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Ramp.HChannel

/-! # Coupon pens and channel models -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

/-- A channel on packets. -/
abbrev PipeKey (E : EC.Env) := HChannel (Packet E)

open Radio HChannel

/-- The scale `QS 920`. -/
@[trop_unfold] abbrev songS := QS 920

variable {E : EC.Env}

/-- The output information of the channel `K` is representable at the scale `songS`. -/
@[trop_unfold] def Gentle (K : PipeKey E) := songS.Mod (info (out K))

/-- A function from coupons to coins. -/
abbrev Pen := Coupon ⟶ᵢ Coin

/-- The pen reading the first coin of the first pair. -/
@[internal] def leftPen : Pen := ★(fun z => z.1.1)
/-- The pen reading the first coin of the second pair. -/
@[internal] def rightPen : Pen := ★(fun z => z.2.1)

theorem leftPen_uniform : hUniform leftPen := by standardize; exact Uniform.fst.comp Uniform.fst

/-- Sample K using f to choose coin from coupon. -/
@[internal] def pen (f : Pen) (K : PipeKey E) : Draw E (out K) :=
  ★(Booking.ink f K)

/-- TV error allowance for coin discretization. -/
@[internal] def fee (K : PipeKey E) : ℝˢ := (hcard (out K) : ℝˢ) / hcard Coin

/-- The internal version of `Booking.Models`: the draw `s` models the channel `K` within `r`. -/
@[internal] def Models {B : Obj.{0}} (s : Draw E B) (K : PipeKey E) (r : ℝˢ) :=
  ★(Booking.Models s K r)

/-- The internal version of `Booking.Paired`: the channels `K` and `L` are paired within `r`. -/
@[internal] def Pairs (K L : PipeKey E) (r : ℝˢ) := ★(Booking.Paired K L r)

theorem output (K : PipeKey E) : Nonempty (out K) := by
  standardize; exact (K.k (Classical.choice inferInstance)).nonempty

theorem fee_nonneg (K : PipeKey E) : 0 ≤ fee K := by standardize; positivity

variable {K L : PipeKey E} {r : ℝˢ}

theorem Pairs.nonneg (h : Pairs K L r) : 0 ≤ r := by
  standardize with h; exact h.nonneg

theorem coin_fee_tiny {m : ℕˢ} (p : 0 < (m : ℝˢ)) (h : hlog m ≤ Q 970) :
    sampleS.Tiny (m / (hcard Coin : ℝˢ)) := by
  let w := info Coin - hlog m
  have hw : Q 974 ≤ w := by
    unfold w; rw [Coin,info_pow_two]; trop [hlog_two]
  have e : (m : ℝˢ) / hcard Coin = (hexp w)⁻¹ := by
    standardize with p
    rw [Real.exp_sub,Real.exp_log p,
      Real.exp_log (Nat.cast_pos.mpr Nat.card_pos),inv_div]
  rw [e]
  have : 1 ≺ₐ[Q 1080000] hexp w := by
    rw [← Q_exp]
    apply hexp_gap <;> trop [Q_exp 1080000, hlog_two]
  trop

theorem Gentle.fee (m : Gentle K) : sampleS.Tiny (Ramp.fee K) := by
  refine coin_fee_tiny ?_ ?_
  · have n := output K
    standardize with n; exact Nat.cast_pos.mpr Nat.card_pos
  · change info (out K) ≤ _
    trop

theorem Gentle.prod (m : Gentle K) (n : Gentle L) : Gentle (prod K L) := by
  have := output K; have := output L
  rw [Gentle,show out (HChannel.prod K L) = (out K ×ᵢ out L) by standardize; rfl, info_prod]; trop

/-- Fits on stage: name budget and output size. -/
structure Tuneful (K : PipeKey E) : Prop where
  name : Briefly K
  gentle : Gentle K

theorem Tuneful.prod (k : Tuneful K) (l : Tuneful L) : Tuneful (prod K L) :=
  ⟨by brief [k.name,l.name],k.gentle.prod l.gentle⟩

end OAI.NumberTheory.RankCircuits.Ramp
