/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Multiplexing
import LeanPool.BealConjecture.Cone.Geometry

/-! # Fee in the Window Protocol development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith

variable {K X J D : Type} [Field K] [NumberField K]
variable {A : Env X} {N : ℕ} (P : Mux K A J D N)

/-- The fee for the window protocol, given by `∑ i, P.weight i * (psi (ratio (P.base i)) +
  (P.win i).rms)`. -/
def fee [Finite X] [Fintype D] : ℝ :=
  ∑ i, P.weight i * (psi (ratio (P.base i)) + (P.win i).rms)

/-- Shift paid for by the size term. -/
def discount (κ : ℝ) (i : D) := -κ * (P.win i).tau

/-- The covered condition, expressed by `∀ i v, v ∉ V → v.abv (P.win i).d = 1`. -/
def Covered (V : Finset (FinPlace K)) : Prop :=
  ∀ i v, v ∉ V → v.abv (P.win i).d = 1

omit [NumberField K] in
lemma weight_pos (i : D) : 0 < P.weight i :=
  div_pos (P.win i).cut.I.mass_pos (P.base i).pos

end OAI.NumberTheory.Beal.WindowPrice.Mux
