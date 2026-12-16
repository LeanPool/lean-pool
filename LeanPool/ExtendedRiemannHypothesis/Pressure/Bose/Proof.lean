/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Pressure.Bose.Law

import LeanPool.ExtendedRiemannHypothesis.Pressure.Bose.Increment
import LeanPool.ExtendedRiemannHypothesis.Pressure.Sector.Proof

/-!
# Proof of the Bose laws
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

attribute [local instance] Graded.law

private theorem laws {R K : Type} [CommRing R] [Field K]
    (P : Pricing R K) {t : ℝ} (ht : 0 < t) : LawAt P t where
  press_empty := press_empty P t
  press_comap := press_comap P t
  press_prod T U w u := press_prod P t T U w u
  press_addRows T r w := press_addRows P t T r w ht
  press_mono := press_mono P ht
  press_convex := press_convex P t
  shift_le := shift_le P ht
  model_translate r a A s := model_translate P t r a A s
  affine_lower := affine_lower P t
  increment := increment P ht
  wire := wire P ht

public theorem law : Law where
  at_scale := laws

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
