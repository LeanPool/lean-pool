/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.FreeLimitCompletions.Basic
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Comma categories with limits and colimits

Let `L : X ⥤ Z` and `R : Y ⥤ Z` be functors between categories with limits and colimits of the
shapes of a class `D`. If `L` preserves the colimits and `R` the limits, then the comma category
`Comma L R` has the limits and colimits of `D`, and they are computed on the two sides. A functor
to the comma category is a `D`-functor as soon as its two projections are.

This follows from the results of Mathlib on the limits of a comma category; the file puts them in
the form needed for a class of shapes.
-/

@[expose] public section

universe w t v u v' u' v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Limits Functor

namespace LeanPool.FreeLimitCompletions

noncomputable section

/-! ## Comma categories -/

section Comma

variable {J : Type u'} [Category.{v'} J] {X : Type u₁} [Category.{v₁} X] {Y : Type u₂}
  [Category.{v₂} Y] {T : Type u₃} [Category.{v₃} T] {L : X ⥤ T} {R : Y ⥤ T}

theorem preservesLimitsOfShape_comma_fst [HasLimitsOfShape J X] [HasLimitsOfShape J Y]
    [PreservesLimitsOfShape J R] : PreservesLimitsOfShape J (Comma.fst L R) where
  preservesLimit := preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)

theorem preservesLimitsOfShape_comma_snd [HasLimitsOfShape J X] [HasLimitsOfShape J Y]
    [PreservesLimitsOfShape J R] : PreservesLimitsOfShape J (Comma.snd L R) where
  preservesLimit := preservesLimit_of_preserves_limit_cone
    (Comma.coneOfPreservesIsLimit _ (limit.isLimit _) (limit.isLimit _)) (limit.isLimit _)

variable (D : ShapeClass.{w, t})

/-- A comma category is in `Cat_D` if the functor on the right preserves the limits and the functor
on the left preserves the colimits. -/
theorem hasDLimits_comma [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : HasDLimits D (Comma L R) where
  hasLimitsOfShape k :=
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    inferInstance
  hasColimitsOfShape k :=
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance

theorem isDFunctor_comma_fst [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : IsDFunctor D (Comma.fst L R) :=
  ⟨fun k =>
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    preservesLimitsOfShape_comma_fst,
  fun k =>
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance⟩

theorem isDFunctor_comma_snd [hX : HasDLimits D X] [hY : HasDLimits D Y]
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R) : IsDFunctor D (Comma.snd L R) :=
  ⟨fun k =>
    have := hR k
    have := hX.hasLimitsOfShape k
    have := hY.hasLimitsOfShape k
    preservesLimitsOfShape_comma_snd,
  fun k =>
    have := hL k
    have := hX.hasColimitsOfShape k
    have := hY.hasColimitsOfShape k
    inferInstance⟩

/-- The `D`-functors with values in a comma category are detected by the two projections. -/
theorem isDFunctor_of_comma {Z : Type u} [Category.{v} Z] {F : Z ⥤ Comma L R}
    (hL : ∀ k, PreservesColimitsOfShape (D.colimShape k) L)
    (hR : ∀ k, PreservesLimitsOfShape (D.limShape k) R)
    (h₁ : IsDFunctor D (F ⋙ Comma.fst L R)) (h₂ : IsDFunctor D (F ⋙ Comma.snd L R)) :
    IsDFunctor D F := by
  refine ⟨fun k => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩, fun k => ⟨fun {K} => ⟨fun {c} hc => ?_⟩⟩⟩
  · have := hR k
    have := h₁.1 k
    have := h₂.1 k
    exact ⟨Comma.fstSndJointlyReflectLimit
      (isLimitOfPreserves (F ⋙ Comma.fst L R) hc) (isLimitOfPreserves (F ⋙ Comma.snd L R) hc)⟩
  · have := hL k
    have := h₁.2 k
    have := h₂.2 k
    exact ⟨Comma.fstSndJointlyReflectColimit
      (isColimitOfPreserves (F ⋙ Comma.fst L R) hc)
      (isColimitOfPreserves (F ⋙ Comma.snd L R) hc)⟩

end Comma

end

end LeanPool.FreeLimitCompletions
