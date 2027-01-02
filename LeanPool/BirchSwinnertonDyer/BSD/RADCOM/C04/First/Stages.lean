/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C04.First.Seed

/-!
# Stages building a valid first system
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.First
open Tape OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

/-- Every first system with `Seed` satisfies the slot laws and then the local laws. -/
class SlotStage : Prop where
  slots (T : First) [T.Seed] : T.Slots
  localData (T : First) [T.Seed] [T.Slots] : T.Local

/-- Lower bound on `eht` for packets whose length is spread proportionally over subbands of a box.
-/
class LowerStage : Prop where
  lower (T : First) [T.Seed] [T.Slots]
      {d : Dim T.M} {B : Box} {w : ℝ}
      (p : Nat.Primes) (hp : Unram T.K p)
      (hw : 2 * B.h * lg p < w)
      {x : T.L d w}
      (hhom : ∀ I ≤ B.band,
        I.ell / B.ell * len x ≤ len (x ⊓ T.slots d w (B.withBand I)))
      (y : T.L d w) :
    ENNReal.ofReal ((w - 2 * B.h * lg p) * B.avgNu * len x) ≤
      (T.arith d w).eht y + ENNReal.ofReal (2 * w * B.nuHi * dist x y)

/-- Every first system with seed and slot laws admits a `Drawing`. -/
class DrawingStage : Prop where
  drawing (T : First) [T.Seed] [T.Slots] : T.Drawing

/-- May use lower stage for the lower price bound. -/
class CanvasStage : Prop where
  canvas (T : First) [T.Seed] [T.Slots] [T.Drawing] : T.Canvas
  price (T : First) [T.Seed] [T.Slots] [T.Drawing]
    {C : ℝ} (hc : 0 < C) (hf : T.FiberPrice C) : T.Price C

/-- Every first system with seed, slot and drawing data satisfies the radix laws `Radices`. -/
class DigitStage : Prop where
  digit (T : First) [T.Seed] [T.Slots] [T.Drawing] : T.Radices

end OAI.NumberTheory.BSD.RADCOM.First
