/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Transcendence.Geo.SA.Defs
public import Mathlib.Basic.Complex.Basic

/-! The two coordinates of complex numbers. -/

namespace OAI.NumberTheory.Transcendence.Geo

public instance : SACoord ℂ :=
  ⟨fun f => f = Complex.re ∨ f = Complex.im⟩

end OAI.NumberTheory.Transcendence.Geo
