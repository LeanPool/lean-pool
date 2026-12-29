/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.SourceVer
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Book.Tight
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Consequences of `Tight` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

namespace Setup

variable {z : Station} {k : Setup z} {s : Slot}
    {Z : k.space.Sub} {U : (z.X s).Sub} {C : ℝˢ}

open scoped Classical in
theorem debt_nonneg (h : k.Fixed Z) :
    0 ≤ₐ[k.W.v] k.debt Z :=
  Tight.loss_nonneg h (by trop) (by trop)

open scoped Classical in
/-- Shorter source cuts also land in the portrait, even
without the expansion twist. -/
theorem Depicts.ev_source (hs : s.Good k.f) (h : k.Depicts s Z U)
    (clean : k.Clean C Z) {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ k.W.v) :
    (z.ev s b).image (k.source b Z) ⊆ₐ[k.f] U := by
  have t := Tight.loose hs clean
  have live : z.Live s := by xtrop only [hs]
  let e : ℤˢ := k.offset
  have stable : (z.ver s (z.powMat k.p₀ e)).image (k.loose s Z) ⊆ₐ[k.f] k.loose s Z :=
    t.paid.invariant hs (show k.W.Mod (z.price (z.powMat k.p₀ e)) by xtrop +zetaDelta only [])
  refine (LeAt.of_le ?_).trans (stable.trans (t.unique hs h).1)
  rw [loose,enter, ← Hom.image_comp, ← Hom.comp_assoc,
    (z.turn_inverse live (by xtrop +zetaDelta only [])).1, Hom.id_comp]
  have wb : z.Width b := by xtrop only [lo,hi]
  have p := z.ev_vx live (wb.pass k.exp_width (by trop -triggers only [hi]))
  rw [z.ver_one live,Hom.id_comp] at p
  rw [← p,Hom.image_comp]
  exact Hom.image_mono _ (Hom.image_le.mpr (k.source_one wb k.exp_width hi Z).ge)

end Setup

end OAI.NumberTheory.RankCircuits.SQ
