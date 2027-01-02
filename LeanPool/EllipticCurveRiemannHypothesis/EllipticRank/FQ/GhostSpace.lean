/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.FQ.ShelfSpace
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WBase

import LeanPool.EllipticCurveModularity.RankCircuits.EC.Extend

/-! # Ghost spaces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Space
open OAI.NumberTheory.RankCircuits Cardinal

variable {n : ℕ}

theorem cp (p : Nat.Primes) : Space (n+1) (Cp p) := by
  unfold Space
  rw [EC.mk_Cp, ← mk_real]
  exact real

theorem ainf (p : Nat.Primes) : Space (n+2) (Ainf p) :=
  inj (fun x i => W.ghost i x) (.arrow .countable (cp p)) fun _ _ h => W.ext (congrFun h)

end OAI.NumberTheory.EllipticRank.FQ.Space
