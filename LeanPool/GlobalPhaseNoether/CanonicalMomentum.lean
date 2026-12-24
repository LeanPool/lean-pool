module

public import LeanPool.C19Core.Differential
public import LeanPool.GlobalPhaseNoether.NoetherTheorem

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} [Fintype Site]

/-! ### Canonical V40.5 kinetic momentum

The current C19Core fields are used here, rather than the older V3.7
compatibility namespace.  The definitions below are the real-coordinate
directional derivative of the actual V40.5 kinetic term. -/

def velocityLineV40_5 (v direction : Velocity Site) (eps : ℝ) : Velocity Site where
  psiDot := fun site => c3Line (v.psiDot site) (direction.psiDot site) eps
  chiDot := fun site => c3Line (v.chiDot site) (direction.chiDot site) eps

def psiCanonicalMomentum (v direction : Velocity Site) : ℝ :=
  ∑ site, c3RealPair (v.psiDot site) (direction.psiDot site)

def chiCanonicalMomentum (B : ℝ) (v direction : Velocity Site) : ℝ :=
  B * ∑ site, c3RealPair (v.chiDot site) (direction.chiDot site)

def canonicalKineticMomentum (B : ℝ) (v direction : Velocity Site) : ℝ :=
  psiCanonicalMomentum v direction + chiCanonicalMomentum B v direction

theorem kinetic_velocity_hasDerivAt_v40_5
    (B : ℝ) (v direction : Velocity Site) :
    HasDerivAt
      (fun eps : ℝ => LeanDirac.kinetic B (velocityLineV40_5 v direction eps))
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
    simp [LeanDirac.kinetic, velocityLineV40_5, c3Line, c3QuadraticLine]
  · unfold canonicalKineticMomentum psiCanonicalMomentum chiCanonicalMomentum
    simp_rw [← Finset.mul_sum]
    ring

theorem canonical_momentum_is_kinetic_directional_derivative
    (B : ℝ) (v direction : Velocity Site) :
    HasDerivAt
      (fun eps : ℝ => LeanDirac.kinetic B (velocityLineV40_5 v direction eps))
      (canonicalKineticMomentum B v direction) 0 :=
  kinetic_velocity_hasDerivAt_v40_5 B v direction

end
end LeanNoether

