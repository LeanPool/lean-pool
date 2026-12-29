/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Slope.TiltDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Shape

/-! Ambient arithmetic categories. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet
variable (W : Coh)

/-- The standard package: strict metric coherent arithmetic category,
tilted tensor compatibility, free shape on generic category. -/
class Core extends W.Strict, W.Metric, W.TiltCompat where
  free : W.G.FreeShape

attribute [instance] Core.free

/-- Trimmed at the object level: generic objects are all intervals of
bundles up to isomorphism. Often used alongside Dense. -/
class Trimmed : Prop where
  interval (X : W.G.Ob) :
    ∃ A lo hi f, W.Host A hi ∧ lo ≤ hi ∧
      (f :ₒ (W.η.ob A).cell lo hi ⟶ X) ∧ f.Iso

/-- Invertible neutral bundles of every rank. -/
class Scaled : Prop where
  exists_scale (t : ℝ) : 0 < t →
    ∃ A B f, W.Neutral A ∧ W.Neutral B ∧ W.r A = t ∧ (f :ₒ A * B ⟶ 1) ∧ f.Iso

end OAI.NumberTheory.BSD.RADCOM.Coh
