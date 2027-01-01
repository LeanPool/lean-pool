/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Bank
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.BookReduction
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Lock
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Game.Draft
import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Inv.Execute.Close

/-! # The main theorem -/

namespace OAI.NumberTheory.EllipticRank.Inv.Palette

/-- Inventory pricing theorem:
a bank realizing the wallet laws implies simultaneous
prices and heights for every small set of tickets. -/
public theorem inventory {P : Palette} {E : P.Extra} (W : P.Bank E) :
    P.Contract E := by
  refine of_books (fun B => ?_)
  by_contra bad
  obtain ⟨s⟩ := W.seal B
  obtain ⟨_,r⟩ := Book.threat bad
  exact s.deny r

end OAI.NumberTheory.EllipticRank.Inv.Palette
