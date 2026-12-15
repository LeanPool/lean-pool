/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.AntiSelfDual.Gram
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.DualityRepresentations
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Symbol
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.SmoothGroupHom.Representation

/-!
# Anti Self Dual: Representations
-/

namespace ExoticFourSphere

public noncomputable section

namespace Yamabe.AntiSelfDual
open Monopole Manifolds

variable {K : Type} [Group K] [TopologicalSpace K] [Space K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

/-- One-form representation. -/
abbrev sourceRepresentation : K →G (Source W ≃L[ℝ] Source W) :=
  (SO4.gl.comp r).arrowGL ρ

/-- Self-dual representation. -/
abbrev selfDualRepresentation : K →G (DualityComponents W ≃L[ℝ] DualityComponents W) :=
  DualityComponents.rotMap.comp (r.prod ρ)

/-- Self-dual plus scalar. -/
abbrev targetRepresentation : K →G (Target W ≃L[ℝ] Target W) :=
  (selfDualRepresentation r ρ).prodGL ρ

end Yamabe.AntiSelfDual

end

end ExoticFourSphere
