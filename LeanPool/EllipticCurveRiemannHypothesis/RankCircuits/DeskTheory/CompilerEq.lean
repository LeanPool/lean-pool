/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WCompiler
import all LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WCompiler

/-! # Compiler equivalence -/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof

open Spectrum

lemma compile_eq {S : Scene} {p : Nat.Primes} {α : Type}
    (l : WLabel S) (f : α → Ainf p) (j : ℤ) (c h d : ℝ) :
    l.compile f j c h d = (Multiset.range l.k).map (l.test f j c h d) := by
        unfold WLabel.compile; rfl

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
