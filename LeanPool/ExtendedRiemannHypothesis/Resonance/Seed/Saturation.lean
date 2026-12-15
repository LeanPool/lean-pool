/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

import LeanPool.ExtendedRiemannHypothesis.Read.CostBounds
public import LeanPool.ExtendedRiemannHypothesis.Comparison.Saturation
public import LeanPool.ExtendedRiemannHypothesis.Read.FiniteRead
public import LeanPool.ExtendedRiemannHypothesis.Resonance.Birth.Defs
import LeanPool.ExtendedRiemannHypothesis.Resonance.Birth.Read

/-!
# Saturation through births

Preservation of standalone saturation along extensions; used for
seed localization and further upgrades.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation

attribute [local instance] finiteRead

open Birth NumberField Primes

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K}
variable {J : ColdPrice (ZMod Q.q)} {C C' n : ℕ}
variable {sa : ScaleParams} {s : Scale Q.q sa} {d : Digit s} {F : Profile}

/-- Standalone saturation pays at most the birth error along an extension. -/
theorem pull {S T : State} {f : Hom S T} {ε : ℝ} {o : Fin n → S.E → 𝓞 K}
    (hf : Born f ε) (h : Saturation Q J C d F S.view o)
    (he : ε + n * (C / d.R) ≤ n * (C' / d.R)) :
    Saturation Q J C' d F T.view (fun i ↦ o i ∘ f) := by
  let x (e : S.E) (i : Fin n) := Q.res (o i e)
  change _ ≤ J.readCost S.view x _ at h
  change _ ≤ J.readCost T.view (x ∘ f) _
  linarith only [h, he, (abs_le.mp (hf.read J x (F.scale d.τ))).1]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Saturation
