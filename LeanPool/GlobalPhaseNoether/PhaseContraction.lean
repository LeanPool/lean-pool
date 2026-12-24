module

public import LeanPool.C19Core.SubstrateActionVariation
public import LeanPool.GlobalPhaseNoether.CanonicalMomentum

/-! Contraction of the action variation with the common phase tangent. -/

@[expose] public section

namespace LeanNoether

open BigOperators
open LeanDirac
noncomputable section

variable {Site : Type} {Edge : Type*}

/-! ### Phase-generator contraction

The common global phase tangent is the real tangent `I * field`.  This file
proves its contraction with the complete potential first variation is
zero, term by term.  No prepared background or equation of motion is used. -/

/-- The common phase tangent on the two native fields. -/
def commonPhaseTangent (s : State Site) : State Site where
  psi := fun site => fun component => Complex.I * s.psi site component
  chi := fun site => fun component => Complex.I * s.chi site component

/-- The common phase tangent on the velocity fields. -/
def commonPhaseVelocityTangent (v : Velocity Site) : Velocity Site where
  psiDot := fun site => fun component => Complex.I * v.psiDot site component
  chiDot := fun site => fun component => Complex.I * v.chiDot site component

lemma c3RealPair_phase_tangent (u : C3) :
    c3RealPair u (fun component => Complex.I * u component) = 0 := by
  unfold c3RealPair
  apply Finset.sum_eq_zero
  intro component hcomponent
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma c3RealPair_two_phase_tangent (u : C3) :
    c3RealPair u (fun component => (2 : ℂ) * Complex.I * u component) = 0 := by
  unfold c3RealPair
  apply Finset.sum_eq_zero
  intro component hcomponent
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma wedge_common_phase_tangent (s : State Site) (site : Site) :
    wedge ((commonPhaseTangent s).chi site) (s.psi site) +
        wedge (s.chi site) ((commonPhaseTangent s).psi site) =
      fun component => (2 : ℂ) * Complex.I *
        wedge (s.chi site) (s.psi site) component := by
  funext component
  fin_cases component <;>
    simp [commonPhaseTangent, wedge] <;>
    ring

lemma wedge_first_variation_common_phase (s : State Site) (site : Site) :
    wedgeFirstVariation s (commonPhaseTangent s) site =
      fun component => (2 : ℂ) * Complex.I *
        wedge (s.chi site) (s.psi site) component := by
  exact wedge_common_phase_tangent s site

lemma bond_area_first_variation_common_phase (s : State Site)
    (edge : Bond Site) :
    c3RealPair (bondAreaDifference s edge)
      (bondAreaFirstVariation s (commonPhaseTangent s) edge) = 0 := by
  unfold bondAreaFirstVariation
  rw [wedge_first_variation_common_phase, wedge_first_variation_common_phase]
  unfold difference
  have hdiff :
      (fun component =>
        (2 : ℂ) * Complex.I * wedge (s.chi edge.target) (s.psi edge.target) component -
          (2 : ℂ) * Complex.I * wedge (s.chi edge.source) (s.psi edge.source) component) =
        (fun component => (2 : ℂ) * Complex.I *
          (bondAreaDifference s edge) component) := by
    funext component
    simp [bondAreaDifference, difference]
    ring
  rw [hdiff]
  apply c3RealPair_two_phase_tangent

lemma chi_bond_first_variation_common_phase (s : State Site)
    (edge : Bond Site) :
    c3RealPair (chiBondDifference s edge)
      (chiBondFirstVariation (commonPhaseTangent s) edge) = 0 := by
  unfold chiBondDifference chiBondFirstVariation difference commonPhaseTangent
  have hdiff :
      (fun component =>
        Complex.I * s.chi edge.target component -
          Complex.I * s.chi edge.source component) =
        (fun component => Complex.I *
          (chiBondDifference s edge) component) := by
    funext component
    simp [chiBondDifference, difference]
    ring
  rw [hdiff]
  apply c3RealPair_phase_tangent

lemma canonicalKineticMomentum_common_phase_zero
    [Fintype Site]
    (B : ℝ) (v : Velocity Site) :
    canonicalKineticMomentum B v (commonPhaseVelocityTangent v) = 0 := by
  unfold canonicalKineticMomentum psiCanonicalMomentum chiCanonicalMomentum
  have hp : (∑ site,
      c3RealPair (v.psiDot site)
        ((commonPhaseVelocityTangent v).psiDot site)) = 0 := by
    apply Finset.sum_eq_zero
    intro site hsite
    exact c3RealPair_phase_tangent (v.psiDot site)
  have hc : (∑ site,
      c3RealPair (v.chiDot site)
        ((commonPhaseVelocityTangent v).chiDot site)) = 0 := by
    apply Finset.sum_eq_zero
    intro site hsite
    exact c3RealPair_phase_tangent (v.chiDot site)
  rw [hp, hc]
  ring

theorem substrate_potential_phase_contraction_zero
    [Fintype Site] [Fintype Edge]
    (chi0Value : ℝ) (s : State Site) (bond : Edge → Bond Site) :
    substratePotentialFirstVariation chi0Value s (commonPhaseTangent s) bond = 0 := by
  unfold substratePotentialFirstVariation
  have hsite : ∀ site : Site,
      substrateSitePotentialFirstVariation chi0Value s
        (commonPhaseTangent s) site = 0 := by
    intro site
    unfold substrateSitePotentialFirstVariation
    simp only [commonPhaseTangent]
    rw [c3RealPair_phase_tangent, c3RealPair_phase_tangent]
    simp [substrateRadialWellFirstVariation]
  have harea : ∀ edge : Edge,
      exteriorAreaBondFirstVariation chi0Value s
        (commonPhaseTangent s) (bond edge) = 0 := by
    intro edge
    unfold exteriorAreaBondFirstVariation
    rw [bond_area_first_variation_common_phase]
    ring
  have hspring : ∀ edge : Edge,
      substrateChiSpringBondFirstVariation s
        (commonPhaseTangent s) (bond edge) = 0 := by
    intro edge
    unfold substrateChiSpringBondFirstVariation
    rw [chi_bond_first_variation_common_phase]
    ring
  simp_rw [hsite, harea, hspring]
  simp

theorem substrate_lagrangian_phase_directional_derivative_zero
    [Fintype Site] [Fintype Edge]
    (chi0Value B : ℝ) (s : State Site) (v : Velocity Site)
    (bond : Edge → Bond Site) :
    HasDerivAt
      (fun eps : ℝ =>
        substrateLagrangian chi0Value B
          (stateLine s (commonPhaseTangent s) eps)
              (velocityLineCanonical v (commonPhaseVelocityTangent v) eps)
          bond)
      0 0 := by
  have hk := kinetic_velocity_hasDerivAt_canonical
    B v (commonPhaseVelocityTangent v)
  have hp := substrate_potential_hasDerivAt
    chi0Value s (commonPhaseTangent s) bond
  have hp0 : substratePotentialFirstVariation chi0Value s
      (commonPhaseTangent s) bond = 0 :=
    substrate_potential_phase_contraction_zero chi0Value s bond
  have h := hk.sub hp
  rw [hp0] at h
  rw [canonicalKineticMomentum_common_phase_zero] at h
  convert h using 1
  · funext eps
    rfl
  · norm_num

end
end LeanNoether

