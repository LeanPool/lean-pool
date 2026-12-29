/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import LeanPool.BealConjecture.Transcendence.Shared.Smooth

/-! # Smooth over reduced implies reduced -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

lemma Smooth.isReduced (f : X ⟶ Y) [Smooth f] [IsReduced Y] : IsReduced X := by
  refine @isReduced_of_isReduced_stalk X fun x => ?_
  obtain ⟨U,hU,V,hV,hx,e,_⟩ := Smooth.exists_isStandardSmooth f x
  have h : _root_.IsReduced Γ(X,V) := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.Smooth Γ(Y,U) Γ(X,V) :=
      RingHom.smooth_algebraMap.mp (Smooth.smooth_appLE f hU hV e)
    exact OAI.NumberTheory.Transcendence.isReduced_of_smooth Γ(Y,U) Γ(X,V)
  exact @isReduced_localizationPreserves _ _ _ _ _ (_) (hV.isLocalization_stalk ⟨x,hx⟩) h

end AlgebraicGeometry
