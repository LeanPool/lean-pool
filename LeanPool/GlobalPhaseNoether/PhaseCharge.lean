/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Definitions
public import LeanPool.GlobalPhaseNoether.PhaseContraction

/-! Real phase pairings for the finite complex state. -/

@[expose] public section

namespace LeanNoether

open BigOperators

variable {I : Type}

/-! The common complex phase has a real antisymmetric pairing.  The explicit
real/imaginary form avoids identifying this observable with a Dirac density. -/

/-- The sum of the imaginary parts of `conj (x i) * y i` over the finite index set. -/
def phasePair [Fintype I] (x y : I → ℂ) : ℝ :=
  ∑ i, ((x i).re * (y i).im - (x i).im * (y i).re)

theorem phasePair_swap [Fintype I] (x y : I → ℂ) :
    phasePair y x = -phasePair x y := by
  unfold phasePair
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem phasePair_self [Fintype I] (x : I → ℂ) : phasePair x x = 0 := by
  unfold phasePair
  apply Finset.sum_eq_zero
  intro i hi
  ring

theorem phasePair_add_left [Fintype I] (x y z : I → ℂ) :
    phasePair (x + y) z = phasePair x z + phasePair y z := by
  unfold phasePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

theorem phasePair_add_right [Fintype I] (x y z : I → ℂ) :
    phasePair x (y + z) = phasePair x y + phasePair x z := by
  unfold phasePair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

theorem phasePair_smul_left [Fintype I] (a : ℝ) (x y : I → ℂ) :
    phasePair (a • x) y = a * phasePair x y := by
  unfold phasePair
  calc
    (∑ i, (((a • x) i).re * (y i).im - ((a • x) i).im * (y i).re)) =
        ∑ i, a * ((x i).re * (y i).im - (x i).im * (y i).re) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Pi.smul_apply, Complex.mul_re, Complex.mul_im]
      ring
    _ = a * ∑ i, ((x i).re * (y i).im - (x i).im * (y i).re) := by
      rw [Finset.mul_sum]

theorem phasePair_smul_right [Fintype I] (a : ℝ) (x y : I → ℂ) :
    phasePair x (a • y) = a * phasePair x y := by
  rw [phasePair_swap, phasePair_smul_left, phasePair_swap]
  ring

/-- The phase pairing of a complex field with its velocity. -/
def materialCharge [Fintype I] (x xDot : I → ℂ) : ℝ :=
  phasePair x xDot

/-- The weighted phase pairing from the source field `x` to the target field `y`. -/
def phaseCurrent [Fintype I] (weight : ℝ) (x y : I → ℂ) : ℝ :=
  weight * phasePair x y

theorem phaseCurrent_swap [Fintype I] (weight : ℝ) (x y : I → ℂ) :
    phaseCurrent weight y x = -phaseCurrent weight x y := by
  unfold phaseCurrent
  rw [phasePair_swap]
  ring

theorem materialCharge_common_real_scale [Fintype I] (a : ℝ)
    (x xDot : I → ℂ) :
    materialCharge (a • x) (a • xDot) = a ^ 2 * materialCharge x xDot := by
  unfold materialCharge
  rw [phasePair_smul_left, phasePair_smul_right]
  ring

theorem phaseCurrent_zero_of_real_aligned [Fintype I]
    (weight : ℝ) (a b : I → ℝ) :
    phaseCurrent weight (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) = 0 := by
  unfold phaseCurrent phasePair
  simp

section Centered

open LeanDirac
noncomputable section

variable {Site : Type} {Edge : Type*} [Fintype Site] [Fintype Edge]

/-- The Ψ and χ canonical charges on a time link, with kinetic weight `B` on χ. -/
def phaseLinkCharge (B h : ℝ) (left right : State Site) : ℝ × ℝ :=
  ((∑ site, phasePair (left.psi site) (right.psi site)) / h,
    (B * ∑ site, phasePair (left.chi site) (right.chi site)) / h)

/-- Weak centered Euler–Lagrange equation for the complete two-field substrate potential. -/
def SatisfiesCenteredEquation (chi0Value B h : ℝ) (old now next : State Site)
    (bond : Edge → Bond Site) : Prop :=
  let acceleration := Stage1Native.centeredSecondDifference h
    ⟨old.psi, old.chi⟩ ⟨now.psi, now.chi⟩ ⟨next.psi, next.chi⟩
  ∀ direction : State Site,
    canonicalKineticMomentum B ⟨acceleration.psiDot, acceleration.chiDot⟩
      ⟨direction.psi, direction.chi⟩ =
      -substratePotentialFirstVariation chi0Value now direction bond

private theorem pair_phase_velocity (h : ℝ) (left right : C3) :
    c3RealPair (fun j => (right j - left j) / (h : ℂ)) (fun j => Complex.I * right j) =
      phasePair left right / h := by
  unfold c3RealPair phasePair
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro component _
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

/-- The link charges are the kinetic momentum paired with the two independent phase generators
at the arrival state. -/
theorem phaseLinkCharge_eq_canonical (B h : ℝ) (left right : State Site) :
    let velocity : Velocity Site :=
      ⟨fun site component => (right.psi site component - left.psi site component) / (h : ℂ),
        fun site component => (right.chi site component - left.chi site component) / (h : ℂ)⟩
    let direction := commonPhaseTangent right
    phaseLinkCharge B h left right =
      (psiCanonicalMomentum velocity ⟨direction.psi, direction.chi⟩,
        chiCanonicalMomentum B velocity ⟨direction.psi, direction.chi⟩) := by
  simp [phaseLinkCharge, commonPhaseTangent, psiCanonicalMomentum, chiCanonicalMomentum,
    pair_phase_velocity, Finset.sum_div, mul_div_assoc]

private theorem pair_phase_acceleration (h : ℝ) (old now next : C3) :
    c3RealPair (fun j => (next j - 2 * now j + old j) / (h : ℂ) ^ 2)
      (fun j => Complex.I * now j) =
      (phasePair now next - phasePair old now) / h ^ 2 := by
  unfold c3RealPair phasePair
  rw [← Finset.sum_sub_distrib, Finset.sum_div, ← Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro component _
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, one_mul, zero_sub, sub_zero, zero_add, add_zero]
  ring

private theorem pair_zero_direction (u : C3) : c3RealPair u (fun _ => 0) = 0 := by
  simp [c3RealPair]

/-- Each of the two link charges is conserved by the centered Euler–Lagrange update. -/
theorem phaseLinkCharge_conserved
    (chi0Value B h : ℝ) (hn : h ≠ 0) (old now next : State Site) (bond : Edge → Bond Site)
    (step : SatisfiesCenteredEquation chi0Value B h old now next bond) :
    phaseLinkCharge B h now next = phaseLinkCharge B h old now := by
  have psi := step (fieldPhaseTangent 1 0 now)
  have chi := step (fieldPhaseTangent 0 1 now)
  rw [substrate_potential_field_phase_contraction_zero, neg_zero] at psi chi
  simp only [canonicalKineticMomentum, psiCanonicalMomentum, chiCanonicalMomentum,
    fieldPhaseTangent, Stage1Native.centeredSecondDifference, Complex.ofReal_one,
    Complex.ofReal_zero, one_mul, zero_mul, pair_phase_acceleration, pair_zero_direction,
    Finset.sum_const_zero, mul_zero, add_zero, zero_add] at psi chi
  rw [← Finset.sum_div, Finset.sum_sub_distrib] at psi chi
  rw [← mul_div_assoc] at chi
  have hsq : h ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have eqPsi := sub_eq_zero.mp ((div_eq_zero_iff.mp psi).resolve_right hsq)
  have eqChi := (div_eq_zero_iff.mp chi).resolve_right hsq
  rw [mul_sub] at eqChi
  exact Prod.ext (congrArg (· / h) eqPsi) (congrArg (· / h) (sub_eq_zero.mp eqChi))

end
end Centered

end LeanNoether
end
