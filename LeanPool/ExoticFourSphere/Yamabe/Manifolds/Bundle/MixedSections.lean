/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.MixedDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.VectorBundle

/-!
# Bundle: Mixed Sections
-/

namespace ExoticFourSphere

@[expose] public section

open Yamabe.Sobolev

namespace Yamabe.Manifolds.Bundle

variable {P X E : Type*}
  [TopologicalSpace P] [Space P]
  [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mixed regularity of a family of sections, in a frame of the target vector bundle. -/
def MixedSectionWithin (b : VectorBundle X E) (n : ℕ∞) (m : ℕ) (f : P → X → E) (s : Set P)
    (p : P) (x : X) : Prop :=
  MixedRegularityWithin n m (fun q y => (b.frame x y).symm (f q y)) s p x

/-- Abbreviation for `b.MixedSectionWithin n m f Set.univ`. -/
abbrev MixedSection (b : VectorBundle X E) n m (f : P → X → E) :=
  b.MixedSectionWithin n m f Set.univ

attribute [jet_goal f 2] MixedSectionWithin
attribute [jet_abbrev] MixedSection

end Yamabe.Manifolds.Bundle

end

end ExoticFourSphere
