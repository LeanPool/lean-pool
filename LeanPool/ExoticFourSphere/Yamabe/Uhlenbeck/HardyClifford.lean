/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # Clifford symbols -/

namespace ExoticFourSphere

namespace Yamabe.Uhlenbeck.Estimates

open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The algebraic hypothesis on a first order symbol. -/
@[expose] public def Clifford (c : Fin 4 → V →L[ℝ] W) : Prop :=
  ∀ (a : Fin 4 → ℝ) (v : V), ‖∑ i, a i • c i v‖ ^ 2 = (∑ i, a i ^ 2) * ‖v‖ ^ 2

end Yamabe.Uhlenbeck.Estimates

end ExoticFourSphere
