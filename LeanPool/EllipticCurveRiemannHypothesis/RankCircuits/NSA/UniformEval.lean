/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.FMeasure

/-!
# Evaluation of uniform measures after transfer

`standardize` states nonemptiness of a finite set as `∃ i, i ∈ s`. The lemma here is
`FProb.eval_uniform` in that form, so that it rewrites transferred goals.
-/

public section

namespace OAI.NumberTheory.RankCircuits.NSA.FProb

open scoped Classical in
theorem eval_uniform_exists {I : Type*} (s : Finset I) (h : ∃ i, i ∈ s) (f : I → ℝ) :
    (uniform s h).eval f = (∑ i ∈ s, f i) / s.card :=
  eval_uniform s h f

end OAI.NumberTheory.RankCircuits.NSA.FProb
