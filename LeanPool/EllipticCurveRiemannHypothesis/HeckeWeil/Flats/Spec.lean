/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public section

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

class API : Prop where
  exists_price (k : ℕ) : ∃ p : Price ℚ (EuclideanSpace ℝ (Fin k)), p.d = dist

end OAI.NumberTheory.HeckeWeil.Flats
