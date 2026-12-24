/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.Differential
public import LeanPool.LatticeDiracDerivation.Core.VariationalTools
public import LeanPool.GlobalPhaseNoether.NoetherTheorem

/-! Canonical momentum identities for real coordinate directions. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! ### Canonical kinetic momentum

The definitions below are the real-coordinate directional derivative of the
finite kinetic term. -/

/-- The affine velocity line used for a directional kinetic derivative. -/
def velocityLineCanonical (v direction : Velocity Site) (eps : ℝ) : Velocity Site where
  psiDot := fun site => c3Line (v.psiDot site) (direction.psiDot site) eps
  chiDot := fun site => c3Line (v.chiDot site) (direction.chiDot site) eps

/-- The Ψ contribution to the canonical kinetic momentum. -/
def psiCanonicalMomentum (v direction : Velocity Site) : ℝ :=
  ∑ site, c3RealPair (v.psiDot site) (direction.psiDot site)

/-- The χ contribution to the canonical kinetic momentum. -/
def chiCanonicalMomentum (B : ℝ) (v direction : Velocity Site) : ℝ :=
  B * ∑ site, c3RealPair (v.chiDot site) (direction.chiDot site)

/-- The complete canonical kinetic momentum pairing. -/
def canonicalKineticMomentum (B : ℝ) (v direction : Velocity Site) : ℝ :=
  psiCanonicalMomentum v direction + chiCanonicalMomentum B v direction

theorem canonical_momentum_is_kinetic_directional_derivative
    (B : ℝ) (v direction : Velocity Site) :
    HasDerivAt
      (fun eps : ℝ => LeanDirac.kinetic B (velocityLineCanonical v direction eps))
      (canonicalKineticMomentum B v direction) 0 :=
  Stage1Native.kinetic_velocity_hasDerivAt B
    ⟨v.psiDot, v.chiDot⟩ ⟨direction.psiDot, direction.chiDot⟩

end
end LeanNoether
