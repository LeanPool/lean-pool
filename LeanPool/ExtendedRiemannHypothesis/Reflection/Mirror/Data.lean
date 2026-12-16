/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.Transcendence.Tensor.Price

/-!
# Mirror geometry

Geometric data of ERH manuscript Theorem `t:mirrorbound`.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/-- Holding sets `K₀ ⊆ K₁` and controls `S`, with mirror cutoff `T`.
We express support inequalities by elementary inner products, using finiteness of the sets.
`zero_cone` together with `origin` means `K₀` has support zero in this cone.
`same_support` with `subset` means the holding sets have equal support in that cone. -/
structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
