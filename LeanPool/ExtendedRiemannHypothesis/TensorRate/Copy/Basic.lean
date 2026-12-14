/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Price
public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Logarithmic price bounds

For upper bounds, the log price of the zero tensor is treated as minus infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice

/-! ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

open scoped Classical in
/-- Tensor as priced object. -/
abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

open scoped Classical in
/-- Log price ≤ c. -/
def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

open scoped Classical in
/-- Binary-selector width. -/
abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end

open scoped Classical in
/-- One coordinate leg per index, placed at the given site. -/
abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
