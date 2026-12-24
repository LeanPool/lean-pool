/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.LatticeDiracDerivation.Core.SubstrateActionVariation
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

/-- Independent phase rates give separate tangent directions for Ψ and χ. -/
def fieldPhaseTangent (psiRate chiRate : ℝ) (s : State Site) : State Site where
  psi := fun site component => (psiRate : ℂ) * Complex.I * s.psi site component
  chi := fun site component => (chiRate : ℂ) * Complex.I * s.chi site component

private theorem realPair_scaled_phase_tangent (rate : ℝ) (u : C3) :
    c3RealPair u (fun component => (rate : ℂ) * Complex.I * u component) = 0 := by
  unfold c3RealPair
  apply Finset.sum_eq_zero
  intro component _
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma c3RealPair_phase_tangent (u : C3) :
    c3RealPair u (fun component => Complex.I * u component) = 0 := by
  simpa using realPair_scaled_phase_tangent 1 u

lemma c3RealPair_two_phase_tangent (u : C3) :
    c3RealPair u (fun component => (2 : ℂ) * Complex.I * u component) = 0 := by
  simpa using realPair_scaled_phase_tangent 2 u

private theorem wedge_field_phase_first_variation (s : State Site) (site : Site)
    (psiRate chiRate : ℝ) :
    wedgeFirstVariation s (fieldPhaseTangent psiRate chiRate s) site =
      fun component => ((psiRate + chiRate : ℝ) : ℂ) * Complex.I *
        wedge (s.chi site) (s.psi site) component := by
  funext component
  fin_cases component <;> simp [fieldPhaseTangent, wedgeFirstVariation, c3Add, wedge] <;> ring

lemma wedge_common_phase_tangent (s : State Site) (site : Site) :
    wedge ((commonPhaseTangent s).chi site) (s.psi site) +
        wedge (s.chi site) ((commonPhaseTangent s).psi site) =
      fun component => (2 : ℂ) * Complex.I *
        wedge (s.chi site) (s.psi site) component := by
  change wedgeFirstVariation s (commonPhaseTangent s) site = _
  simpa [fieldPhaseTangent, commonPhaseTangent, wedgeFirstVariation,
    show (1 : ℂ) + 1 = 2 by norm_num] using
    wedge_field_phase_first_variation s site 1 1

lemma wedge_first_variation_common_phase (s : State Site) (site : Site) :
    wedgeFirstVariation s (commonPhaseTangent s) site =
      fun component => (2 : ℂ) * Complex.I *
        wedge (s.chi site) (s.psi site) component :=
  wedge_common_phase_tangent s site

private theorem bond_area_field_phase (s : State Site) (edge : Bond Site)
    (psiRate chiRate : ℝ) :
    c3RealPair (bondAreaDifference s edge)
      (bondAreaFirstVariation s (fieldPhaseTangent psiRate chiRate s) edge) = 0 := by
  unfold bondAreaFirstVariation
  rw [wedge_field_phase_first_variation, wedge_field_phase_first_variation]
  convert realPair_scaled_phase_tangent (psiRate + chiRate) (bondAreaDifference s edge) using 1
  apply congrArg (c3RealPair (bondAreaDifference s edge))
  funext component
  simp [bondAreaDifference, difference]
  ring

lemma bond_area_first_variation_common_phase (s : State Site) (edge : Bond Site) :
    c3RealPair (bondAreaDifference s edge)
      (bondAreaFirstVariation s (commonPhaseTangent s) edge) = 0 := by
  simpa [fieldPhaseTangent, commonPhaseTangent] using bond_area_field_phase s edge 1 1

private theorem chi_bond_field_phase (s : State Site) (edge : Bond Site)
    (psiRate chiRate : ℝ) :
    c3RealPair (chiBondDifference s edge)
      (chiBondFirstVariation (fieldPhaseTangent psiRate chiRate s) edge) = 0 := by
  convert realPair_scaled_phase_tangent chiRate (chiBondDifference s edge) using 1
  apply congrArg (c3RealPair (chiBondDifference s edge))
  funext component
  simp [chiBondDifference, chiBondFirstVariation, difference, fieldPhaseTangent]
  ring

lemma chi_bond_first_variation_common_phase (s : State Site) (edge : Bond Site) :
    c3RealPair (chiBondDifference s edge)
      (chiBondFirstVariation (commonPhaseTangent s) edge) = 0 := by
  simpa [fieldPhaseTangent, commonPhaseTangent] using chi_bond_field_phase s edge 1 1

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

/-- The complete potential is stationary in each independent phase direction. -/
theorem substrate_potential_field_phase_contraction_zero
    [Fintype Site] [Fintype Edge]
    (chi0Value psiRate chiRate : ℝ) (s : State Site) (bond : Edge → Bond Site) :
    substratePotentialFirstVariation chi0Value s
      (fieldPhaseTangent psiRate chiRate s) bond = 0 := by
  unfold substratePotentialFirstVariation
  have hsite : ∀ site : Site,
      substrateSitePotentialFirstVariation chi0Value s
        (fieldPhaseTangent psiRate chiRate s) site = 0 := by
    intro site
    unfold substrateSitePotentialFirstVariation
    simp only [fieldPhaseTangent]
    rw [realPair_scaled_phase_tangent, realPair_scaled_phase_tangent]
    simp [substrateRadialWellFirstVariation]
  have harea : ∀ edge : Edge,
      exteriorAreaBondFirstVariation chi0Value s
        (fieldPhaseTangent psiRate chiRate s) (bond edge) = 0 := by
    intro edge
    unfold exteriorAreaBondFirstVariation
    rw [bond_area_field_phase]
    ring
  have hspring : ∀ edge : Edge,
      substrateChiSpringBondFirstVariation s
        (fieldPhaseTangent psiRate chiRate s) (bond edge) = 0 := by
    intro edge
    unfold substrateChiSpringBondFirstVariation
    rw [chi_bond_field_phase]
    ring
  simp_rw [hsite, harea, hspring]
  simp

theorem substrate_potential_phase_contraction_zero
    [Fintype Site] [Fintype Edge]
    (chi0Value : ℝ) (s : State Site) (bond : Edge → Bond Site) :
    substratePotentialFirstVariation chi0Value s (commonPhaseTangent s) bond = 0 := by
  simpa [fieldPhaseTangent, commonPhaseTangent] using
    substrate_potential_field_phase_contraction_zero chi0Value 1 1 s bond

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
  have hk := canonical_momentum_is_kinetic_directional_derivative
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
