/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.RoundSphere.Spherical
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates
public import Mathlib.Analysis.Convex.Contractible
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Local

/-!
# Round Sphere: Stereographic
-/

namespace ExoticFourSphere

public section

namespace Yamabe.RoundSphere

open Manifolds

/-- A stereographic parametrization. -/
structure StereographicCharts (X : Type) [TopologicalSpace X] [Space X] where
  /-- Pole of `StereographicCharts`, of type `X`. -/
  pole : X
  /-- F of `StereographicCharts`, of type `E4 → X`. -/
  f : E4 → X
  /-- Inverse of `StereographicCharts`, of type `X → E4`. -/
  inv : X → E4
  left (y : E4) : inv (f y) = y
  right {x : X} : x ≠ pole → f (inv x) = x
  ne (y : E4) : f y ≠ pole
  smooth : Smooth ⊤ f
  smooth_inv {x : X} : x ≠ pole → SmoothAt ⊤ inv x
  isOpen : IsOpen ({pole}ᶜ : Set X)

namespace StereographicCharts

variable {X : Type} [TopologicalSpace X] [Space X] (s : StereographicCharts X)

/-- Abbreviation for `{s.pole}ᶜ`. -/
abbrev region : Set X := {s.pole}ᶜ

theorem mem (y : E4) : s.f y ∈ s.region := s.ne y

theorem injective : Function.Injective s.f :=
  Function.LeftInverse.injective s.left

theorem range : Set.range s.f = s.region := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact s.mem y
  · intro hx
    exact ⟨_, s.right hx⟩

theorem continuous : Continuous s.f := s.smooth.continuous

theorem so_inv : SmoothOn ⊤ s.inv s.region :=
  fun _ hx ↦ (s.smooth_inv hx).smoothWithin

theorem continuous_inv : ContinuousOn s.inv s.region :=
  fun _ hx ↦ (s.smooth_inv hx).continuousAt.continuousWithinAt

/-- The homeo homeomorphism between the spaces in `E4 ≃ₜ s.region`. -/
@[expose] def homeo : E4 ≃ₜ s.region where
  toFun x := ⟨s.f x,s.mem _⟩
  invFun x := s.inv x
  left_inv x := s.left x
  right_inv x := Subtype.ext (s.right x.property)
  continuous_toFun := s.continuous.subtype_mk _
  continuous_invFun := s.continuous_inv.domRestrict

theorem openEmbedding : Topology.IsOpenEmbedding s.f :=
  s.isOpen.isOpenEmbedding_subtypeVal.comp s.homeo.isOpenEmbedding

theorem region_contractible : ContractibleSpace s.region :=
  s.homeo.symm.contractibleSpace

end StereographicCharts
end Yamabe.RoundSphere

end

end ExoticFourSphere
