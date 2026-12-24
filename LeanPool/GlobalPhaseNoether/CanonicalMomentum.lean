module

public import LeanPool.C19Core.Differential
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

theorem kinetic_velocity_hasDerivAt_canonical
    (B : ℝ) (v direction : Velocity Site) :
    HasDerivAt
      (fun eps : ℝ => LeanDirac.kinetic B (velocityLineCanonical v direction eps))
      (canonicalKineticMomentum B v direction) 0 := by
  have hp := HasDerivAt.fun_sum (u := Finset.univ)
    (fun site _ => density_quadratic_line_hasDerivAt
      (v.psiDot site) (direction.psiDot site) c3Zero)
  have hc := HasDerivAt.fun_sum (u := Finset.univ)
    (fun site _ => density_quadratic_line_hasDerivAt
      (v.chiDot site) (direction.chiDot site) c3Zero)
  have h := (hp.div_const 2).add ((hc.const_mul B).div_const 2)
  convert h using 1
  · funext eps
    simp [LeanDirac.kinetic, velocityLineCanonical, c3Line, c3QuadraticLine]
  · unfold canonicalKineticMomentum psiCanonicalMomentum chiCanonicalMomentum
    simp_rw [← Finset.mul_sum]
    ring

theorem canonical_momentum_is_kinetic_directional_derivative
    (B : ℝ) (v direction : Velocity Site) :
    HasDerivAt
      (fun eps : ℝ => LeanDirac.kinetic B (velocityLineCanonical v direction eps))
      (canonicalKineticMomentum B v direction) 0 :=
  kinetic_velocity_hasDerivAt_canonical B v direction

end
end LeanNoether

