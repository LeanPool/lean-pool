/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Datum
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Glass
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Emits
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Strata
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Total
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Value
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Rebase.Current
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.SoundScan

/-! # The rolling structure from spans -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
open ScaleSeq

variable (z : Plates true) [Rooted z]

/-- The `Rolling` structure on `z` built from the printing, total and grid of a span. -/
def roll : Rolling z where
  printing := Span.printing
  pages b := show Pages b.paper from ⟨⟩
  total := Span.total
  grid := Span.grid
  strut _ _ _ := rfl

/-- Finer cuts and prices. -/
theorem roll_sound : (roll z).Sound where
  bounded h := Span.bounded _ _ h
  cuts h := Span.cuts _ _ h
  price _ m := Span.sale _ m

/-- Joint rank comparison. -/
theorem roll_soundScan : (roll z).SoundScan := by
  intro b
  obtain ⟨c,d,e,i⟩ := b.fill
  refine ⟨c,d,e,?_⟩
  intro s hs _ p hp I _ t A lt la h f _
  exact (add_le_add (add_le_add (b.current hs hp lt la h f) (c.current hs hp lt la h f))
    (d.current hs hp lt la h f)).trans (i _)

end OAI.NumberTheory.RankCircuits.Square
