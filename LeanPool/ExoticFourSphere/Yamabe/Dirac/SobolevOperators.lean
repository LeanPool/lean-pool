/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.NormedInstances.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Dirac.Operator
public import LeanPool.ExoticFourSphere.Yamabe.Elliptic.SobolevOperatorDef

/-! Sobolev realizations of Dirac operators. -/

namespace ExoticFourSphere

@[expose] public section

noncomputable section

open scoped Yamabe.NormedInstances

namespace Yamabe.Dirac.CliffordAction

open Manifolds Elliptic

variable {X M : Type}
  [TopologicalSpace X] [Space X] [Model X M]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  {G E S T : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {rot : G →G (E ≃L[ℝ] E)}
  (r : CliffordAction rot S T)
  (m : ℕ) (θ : Solder X E) (P : Bundle X G) (A : Connection X G)

/-- Abbreviation for `Elliptic.sobolevOperator m (P.push r.ρ) (P.push r.τ) (r.operator θ P A)`. -/
abbrev sobolevOperator := Elliptic.sobolevOperator m (P.push r.ρ) (P.push r.τ) (r.operator θ P A)

/-- Abbreviation for `Elliptic.sobolevOperator m (P.push r.τ) (P.push r.ρ) (r.neg θ P A)`. -/
abbrev oppositeSobolev := Elliptic.sobolevOperator m (P.push r.τ) (P.push r.ρ) (r.neg θ P A)

/-- Abbreviation for `r.oppositeSobolev m θ P A ∘L r.sobolevOperator (m + 1) θ P A`. -/
abbrev sobolevLaplacian := r.oppositeSobolev m θ P A ∘L r.sobolevOperator (m + 1) θ P A

end Yamabe.Dirac.CliffordAction

end

end

end ExoticFourSphere
