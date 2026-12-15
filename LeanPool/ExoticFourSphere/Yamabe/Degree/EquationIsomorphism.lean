/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Degree.GaugeDegree
public import Mathlib.Topology.Algebra.ContinuousAffineEquiv

/-!
# Degree: Equation Isomorphism
-/

namespace ExoticFourSphere


noncomputable section
public section

namespace Yamabe.Degree
open Gauge Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {G' X' Y' : Type}
  [Group G'] [TopologicalSpace G'] [Space G'] [LieGroup G']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']

/-- Change of coordinates in equivariant equations: Lie group isomorphism
and compatible affine equivalence of domains and linear equivalence of targets. -/
structure EquationIso
    (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (a' : AffineAction G' X') (b' : SmoothRepresentation G' Y') (f' : X' → Y') where
  /-- Group hom of `EquationIso`, of type `G →G G'`. -/
  groupHom : G →G G'
  /-- Inverse hom of `EquationIso`, of type `G' →G G`. -/
  inverseHom : G' →G G
  left_inv : Function.LeftInverse inverseHom groupHom
  right_inv : Function.RightInverse inverseHom groupHom
  /-- Domain equiv of `EquationIso`, of type `X ≃ᴬ[ℝ] X'`. -/
  domainEquiv : X ≃ᴬ[ℝ] X'
  /-- Target equiv of `EquationIso`, of type `Y ≃L[ℝ] Y'`. -/
  targetEquiv : Y ≃L[ℝ] Y'
  map_action : ∀ g x, domainEquiv (a.act g x) = a'.act (groupHom g) (domainEquiv x)
  map_representation : ∀ g y, targetEquiv (b.lin g y) = b'.lin (groupHom g) (targetEquiv y)
  map_f : ∀ x, targetEquiv (f x) = f' (domainEquiv x)

end Yamabe.Degree

end

end

end ExoticFourSphere
