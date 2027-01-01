/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.SourceVer

/-! # Tightness results for SQ -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve

open scoped Square.CastFees

open scoped Classical in
/-- Clean cut results. -/
class Tight : Prop where
  loss_nonneg {z : Station} {k : Setup z} {Z} (h : k.Fixed Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) :
    0 ≤ₐ[k.W.v] k.loss b Z
  loss_le {z : Station} {k : Setup z} {Z} (h : k.Fixed Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ k.W.v) :
    k.loss b Z ≤ₐ[k.W.v] 2 * (k.debt Z).val
  source_upper {z : Station} {k : Setup z} {C Z} (h : k.Regular C Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) (U) :
    (z.sec b).d U ≤ₐ[k.W.v]
      b * (k.globalSec.d Z).val / k.len + C * ((k.loss b Z).val + (k.source b Z).delta U)
  source_lower {z : Station} {k : Setup z} {C Z} (h : k.Regular C Z)
      {b : ℝˢ} (lo : 0 ≤ b) (hi : b ≤ 2*k.W.v) :
    b * (k.globalSec.d Z).val / k.len - C * (k.loss b Z).val
      ≤ₐ[k.W.v] (z.sec b).d (k.source b Z)

  spec_enter {z : Station} (k : Setup z) {s : Slot} (hs : s.Good k.f)
      {p} (hp : z.Has p) :
    (z.sec k.W.v).Spec (k.skin s) p (k.enter s) (k.enterY s p)
  loose {z : Station} {k : Setup z} {s : Slot} (hs : s.Good k.f)
      {C Z} (h : k.Clean C Z) :
    k.Depicts s Z (k.loose s Z)
  loose_rebate {z : Station} {k : Setup z} {s : Slot} (hs : s.Good k.f)
      {C Z} (h : k.Clean C Z) :
    - ((k.body s 0).d (k.loose s Z)).val +
      (Scale.sumOn k.roof.pays
        ((z.sec k.W.v).refund (k.skin s) (k.enter s) (k.source k.W.v Z) ⊥)).val
    ≤ₐ[k.f.v] (C + s.nu) * ((k.debt Z).val + s.mu) + C * (k.debt Z).val

end OAI.NumberTheory.RankCircuits.SQ
