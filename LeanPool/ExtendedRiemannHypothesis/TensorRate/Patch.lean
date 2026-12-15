/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Basic
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Width

/-!
# Width on a convex Euclidean patch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice

open scoped Classical in
/-- In any ordinary system, on an isometrically embedded convex region,
width equals normalized Gaussian width. -/
def FlatLaw : Prop :=
  ∀ {K S E : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    (p : Rates K S)
    (C : Set E), Convex ℝ C →
    ∀ (f : C → S), (∀ x y, p.d (f x) (f y) = dist x y) →
    ∀ {I : Type} [Fintype I] (g : I → C),
      p.width (f ∘ g) = W (Finset.univ.image (fun i => (g i : E)))

open scoped Classical in
/-- Patch construction with a width bound for the specified tensor placement. -/
class Patch : Prop where
  width {K E I : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] [Fintype I]
    (p : Price K E) (h : p.d = dist) (g : I → E) :
    p.width g = W (Finset.univ.image g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
