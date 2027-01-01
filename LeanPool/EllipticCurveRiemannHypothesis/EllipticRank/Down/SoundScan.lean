/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Contract
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Fluency

/-! # Sound scan -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Rolling
open NSA

variable {z : Plates true} [Rooted z] (r : Rolling z)

/-- The ambient joint rank dominates the aggregate over a split
into three. -/
def SoundScan :=
  ∀ b : Span z, ∃ c d : Span z,
    z.unit = b.amount + c.amount + d.amount ∧
    ∀ (s : Slot), z.Live s → b.sheets.Live s →
     ∀ (p : HPrime), z.Has p →
      ∀ (I : NSA.Obj.{0}) [h : z.G.Small I]
        (t : I → Slot) (A : I → z.localMat p),
        Legal t → Legal A → (∀ i, t i ≤ s) →
        (∀ i, z.Flies s p .canon .canon (A i)) →
        (∀ e : Span z, ∀ i, (r.trial e).Flies s p .canon .canon (A i)) →
        let v (e : Span z) : z.G.R :=
          @Plates.fluency _ (r.trial e).toPlates s p I h t A
        v b + v c + v d ≤ z.fluency s p t A

end OAI.NumberTheory.RankCircuits.Square.Rolling
