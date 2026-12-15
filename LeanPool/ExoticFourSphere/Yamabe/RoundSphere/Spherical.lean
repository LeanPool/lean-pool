/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Space.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A manifold is diffeomorphic to the standard four-sphere if it admits a homeomorphism to the
unit sphere in Euclidean five-space that is smooth in both directions. -/

namespace ExoticFourSphere

/-! Hypothesis obtained from a putative diffeomorphism to the sphere. -/

public section

namespace Yamabe.RoundSphere

open Manifolds

/-- Abbreviation for `EuclideanSpace ℝ (Fin (4 + 1))`. -/
abbrev R5 := EuclideanSpace ℝ (Fin (4 + 1))
/-- Abbreviation for `↥(Metric.sphere (0 : R5) 1)`. -/
abbrev S4 := ↥(Metric.sphere (0 : R5) 1)

/-- Diffeomorphic to the four-sphere (as embedded in Euclidean space). -/
@[expose] def DiffeomorphicSphere (X : Type) [TopologicalSpace X] [Space X] : Prop :=
  ∃ e : X ≃ₜ S4, Smooth ⊤ e ∧ Smooth ⊤ e.symm

end Yamabe.RoundSphere

end

end ExoticFourSphere
