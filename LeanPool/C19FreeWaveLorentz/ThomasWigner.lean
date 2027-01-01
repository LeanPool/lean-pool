/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from gpartin/LeanLorentzInvariance at exact revision
912b5d8e186a1c8c1bc644643b2ea4b439b9c597 (upstream MIT). -/
module

public import LeanPool.C19FreeWaveLorentz.CanonicalAction
public import LeanPool.LatticeDiracDerivation.FiniteLorentz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# First finite cross-axis boost test

The inherited C19 action supplies the free Dirac spinor readout and its
finite axial boosts. This module tests their cross-axis composition. It does
not identify finite lattice observer measurements with exact Lorentz maps.
-/

@[expose] public section

namespace LeanLorentz

open LeanDirac
noncomputable section

/-- Applying the previously derived infinitesimal C19 boost commutator in
the same action-derived four-component readout. -/
theorem inherited_cross_axis_boost_commutator (z : CubicalCell4) :
    (fun component =>
      standardCubicalBoost 0 (standardCubicalBoost 1 z) component -
        standardCubicalBoost 1 (standardCubicalBoost 0 z) component) =
      fun component => -Complex.I * standardCubicalSpin 2 z component :=
  cubical_boost_commutator_01 z

/-- The half-commutator certificate in each cyclic plane is inherited
directly from the current C19 cubical generators. This is an infinitesimal
statement, separate from the finite-angle theorem below. -/
theorem inherited_half_commutator_01 (z : CubicalCell4) :
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 0 (standardCubicalBoost 1 z) component -
       standardCubicalBoost 1 (standardCubicalBoost 0 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 2 z component := by
  funext component
  rw [congrFun (cubical_boost_commutator_01 z) component]
  ring

theorem inherited_half_commutator_12 (z : CubicalCell4) :
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 1 (standardCubicalBoost 2 z) component -
       standardCubicalBoost 2 (standardCubicalBoost 1 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 0 z component := by
  funext component
  rw [congrFun (cubical_boost_commutator_12 z) component]
  ring

theorem inherited_half_commutator_20 (z : CubicalCell4) :
    (fun component => (1 / 2 : ℂ) *
      (standardCubicalBoost 2 (standardCubicalBoost 0 z) component -
       standardCubicalBoost 0 (standardCubicalBoost 2 z) component)) =
      fun component => (-Complex.I / 2) * standardCubicalSpin 1 z component := by
  funext component
  rw [congrFun (cubical_boost_commutator_20 z) component]
  ring

/-- The order defect for two finite inherited cubical boosts. This is an
identity for the action-derived free spinor maps, with no inserted rotation
angle. The bivector coefficient is determined by the two rapidities. -/
theorem finite_boost_order_defect_01
    (a b : ℝ) (z : CubicalCell4) :
    (fun component =>
      standardCubicalFiniteBoost 0 a
          (standardCubicalFiniteBoost 1 b z) component -
        standardCubicalFiniteBoost 1 b
          (standardCubicalFiniteBoost 0 a z) component) =
      fun component =>
        2 * (Real.sinh (a / 2) : ℂ) * (Real.sinh (b / 2) : ℂ) *
          standardCubicalPlaneBivector 2 z component := by
  funext component
  fin_cases component <;>
    simp [standardCubicalFiniteBoost, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf

/-- Exact four-term expansion of two inherited finite boosts. The even
plane term is what survives after the one-axis boost terms are removed. -/
theorem finite_boost_product_01
    (a b : ℝ) (z : CubicalCell4) :
    standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) =
      fun component =>
        ((Real.cosh (a / 2) * Real.cosh (b / 2) : ℝ) : ℂ) * z component +
        ((Real.sinh (a / 2) * Real.cosh (b / 2) : ℝ) : ℂ) *
          standardCubicalGamma 0 z component +
        ((Real.cosh (a / 2) * Real.sinh (b / 2) : ℝ) : ℂ) *
          standardCubicalGamma 1 z component +
        ((Real.sinh (a / 2) * Real.sinh (b / 2) : ℝ) : ℂ) *
          standardCubicalPlaneBivector 2 z component := by
  funext component
  fin_cases component <;>
    simp [standardCubicalFiniteBoost, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf

/-- The C19-derived oriented plane generator squares to minus the identity. -/
theorem finite_boost_plane_square (z : CubicalCell4) :
    standardCubicalPlaneBivector 2
        (standardCubicalPlaneBivector 2 z) =
      fun component => -z component := by
  funext component
  fin_cases component <;>
    simp [standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Scalar part of the product of two perpendicular inherited boosts. -/
def finiteBoostScalar (a b : ℝ) : ℝ :=
  Real.cosh (a / 2) * Real.cosh (b / 2)

/-- Oriented plane coefficient forced by the product of two boosts. -/
def finiteBoostPlane (a b : ℝ) : ℝ :=
  Real.sinh (a / 2) * Real.sinh (b / 2)

/-- The even part of the composed boost, extracted from its four-term
expansion rather than defined from a preselected angle. -/
def finiteBoostEven (a b : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (finiteBoostScalar a b : ℂ) * z component +
      (finiteBoostPlane a b : ℂ) *
        standardCubicalPlaneBivector 2 z component

/-- Reversing the oriented plane term gives the algebraic conjugate. -/
def finiteBoostEvenConj (a b : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (finiteBoostScalar a b : ℂ) * z component -
      (finiteBoostPlane a b : ℂ) *
        standardCubicalPlaneBivector 2 z component

/-- The even part has the scalar norm dictated by the inherited boost
coefficients. In particular its inverse exists because the cosh term is
positive; that positivity is proved separately. -/
theorem finite_boost_even_conj_mul
    (a b : ℝ) (z : CubicalCell4) :
    finiteBoostEvenConj a b (finiteBoostEven a b z) =
      fun component =>
        ((finiteBoostScalar a b ^ 2 + finiteBoostPlane a b ^ 2 : ℝ) : ℂ) *
          z component := by
  funext component
  fin_cases component <;>
    simp [finiteBoostEven, finiteBoostEvenConj, finiteBoostScalar,
      finiteBoostPlane, standardCubicalPlaneBivector,
      standardCubicalGamma, cubicalStandardAlphaY,
      cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem finite_boost_scalar_pos (a b : ℝ) :
    0 < finiteBoostScalar a b :=
  mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

/-- Positive normalization of the even factor extracted from two boosts. -/
def finiteBoostEvenNorm (a b : ℝ) : ℝ :=
  Real.sqrt (finiteBoostScalar a b ^ 2 + finiteBoostPlane a b ^ 2)

theorem finite_boost_even_norm_pos (a b : ℝ) :
    0 < finiteBoostEvenNorm a b := by
  unfold finiteBoostEvenNorm
  apply Real.sqrt_pos.2
  have hc := finite_boost_scalar_pos a b
  nlinarith [sq_pos_of_pos hc, sq_nonneg (finiteBoostPlane a b)]

theorem finite_boost_even_norm_sq (a b : ℝ) :
    finiteBoostEvenNorm a b ^ 2 =
      finiteBoostScalar a b ^ 2 + finiteBoostPlane a b ^ 2 := by
  unfold finiteBoostEvenNorm
  rw [Real.sq_sqrt (by positivity)]

/-- The two half-angle coordinates are obtained from the actual boost
product, before naming any rotation angle. -/
def finiteWignerCosHalf (a b : ℝ) : ℝ :=
  finiteBoostScalar a b / finiteBoostEvenNorm a b

/-- The computed sine of half the finite Wigner rotation. -/
def finiteWignerSinHalf (a b : ℝ) : ℝ :=
  -(finiteBoostPlane a b / finiteBoostEvenNorm a b)

theorem finite_wigner_half_coordinates_unit (a b : ℝ) :
    finiteWignerCosHalf a b ^ 2 + finiteWignerSinHalf a b ^ 2 = 1 := by
  have hn := finite_boost_even_norm_sq a b
  have hn0 := (finite_boost_even_norm_pos a b).ne'
  unfold finiteWignerCosHalf finiteWignerSinHalf
  field_simp
  nlinarith

/-- Candidate rotation on the action-derived free spinor, using the
inherited cubical rotor and coefficients calculated from the two boosts. -/
def finiteWignerRotor (a b : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  standardCubicalRotorCoefficients
    (finiteWignerCosHalf a b) (finiteWignerSinHalf a b) 2 z

theorem finite_wigner_rotor_preserves_density
    (a b : ℝ) (z : CubicalCell4) :
    cubicalCell4Density (finiteWignerRotor a b z) =
      cubicalCell4Density z := by
  exact standard_cubical_rotor_coefficients_preserves_density
    _ _ _ _ (finite_wigner_half_coordinates_unit a b)

theorem finite_boost_plane_gamma_0 (z : CubicalCell4) :
    standardCubicalPlaneBivector 2 (standardCubicalGamma 0 z) =
      fun component => -standardCubicalGamma 1 z component := by
  funext component
  fin_cases component <;>
    simp [standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaY, cubicalStandardAlphaZ]

theorem finite_boost_plane_gamma_1 (z : CubicalCell4) :
    standardCubicalPlaneBivector 2 (standardCubicalGamma 1 z) =
      standardCubicalGamma 0 z := by
  funext component
  fin_cases component <;>
    simp [standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaY, cubicalStandardAlphaZ] <;>
    ring_nf <;> simp [Complex.I_sq]

/-- Coefficients of the two odd terms in the exact finite-boost product. -/
def finiteBoostX (a b : ℝ) : ℝ :=
  Real.sinh (a / 2) * Real.cosh (b / 2)

/-- The coefficient of the second odd boost generator. -/
def finiteBoostY (a b : ℝ) : ℝ :=
  Real.cosh (a / 2) * Real.sinh (b / 2)

/-- The remaining map after removing the candidate rotor has only a scalar
and two boost-generator terms. These coefficients are computed from the
product rather than chosen as a desired result. -/
def finiteResultantX (a b : ℝ) : ℝ :=
  (finiteBoostScalar a b * finiteBoostX a b -
    finiteBoostPlane a b * finiteBoostY a b) /
      finiteBoostEvenNorm a b

/-- The second axis coefficient of the computed resultant boost. -/
def finiteResultantY (a b : ℝ) : ℝ :=
  (finiteBoostScalar a b * finiteBoostY a b +
    finiteBoostPlane a b * finiteBoostX a b) /
      finiteBoostEvenNorm a b

/-- The computed resultant boost on the inherited four-component spinor. -/
def finiteResultantBoost (a b : ℝ) (z : CubicalCell4) : CubicalCell4 :=
  fun component =>
    (finiteBoostEvenNorm a b : ℂ) * z component +
      (finiteResultantX a b : ℂ) * standardCubicalGamma 0 z component +
      (finiteResultantY a b : ℂ) * standardCubicalGamma 1 z component

theorem finite_boost_product_coefficients (a b : ℝ) (z : CubicalCell4) :
    standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) =
      fun component =>
        (finiteBoostScalar a b : ℂ) * z component +
        (finiteBoostX a b : ℂ) * standardCubicalGamma 0 z component +
        (finiteBoostY a b : ℂ) * standardCubicalGamma 1 z component +
        (finiteBoostPlane a b : ℂ) *
          standardCubicalPlaneBivector 2 z component :=
  finite_boost_product_01 a b z

/-- Exact finite two-axis factorization on the four-component C19 readout.
The output boost and rotor coefficients are computed from the inherited
finite boosts; no Wigner angle is assumed. -/
theorem finite_wigner_spinor_factorization
    (a b : ℝ) (z : CubicalCell4) :
    finiteWignerRotor a b (finiteResultantBoost a b z) =
      standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) := by
  rw [finite_boost_product_coefficients]
  have hn := (finite_boost_even_norm_pos a b).ne'
  have hs := finite_boost_even_norm_sq a b
  have hnC : (finiteBoostEvenNorm a b : ℂ) ≠ 0 := by exact_mod_cast hn
  have hsC : (finiteBoostEvenNorm a b : ℂ) ^ 2 =
      (finiteBoostScalar a b : ℂ) ^ 2 +
        (finiteBoostPlane a b : ℂ) ^ 2 := by exact_mod_cast hs
  funext component
  fin_cases component <;>
    simp [finiteWignerRotor, standardCubicalRotorCoefficients,
      standardCubicalSpin, finiteResultantBoost,
      finiteWignerCosHalf, finiteWignerSinHalf,
      finiteResultantX, finiteResultantY,
      standardCubicalPlaneBivector, standardCubicalGamma,
      cubicalStandardAlphaY, cubicalStandardAlphaZ,
      native_cubical_spin_scale_eq_half] <;>
    field_simp [hnC] <;>
    ring_nf
  · simp only [Fin.isValue, Complex.I_pow_three, mul_neg, neg_mul, add_neg_cancel_right,
      Complex.I_pow_four, mul_one, sub_add_cancel, sub_neg_eq_add]
    linear_combination -hsC *
      ((finiteBoostX a b : ℂ) * z 2 + (finiteBoostY a b : ℂ) * Complex.I * z 3)
  · simp only [Fin.isValue, Complex.I_pow_three, mul_neg, neg_mul, sub_neg_eq_add,
      sub_add_cancel, Complex.I_pow_four, mul_one, add_sub_cancel_right]
    linear_combination -hsC *
      (-(finiteBoostX a b : ℂ) * z 3 - (finiteBoostY a b : ℂ) * Complex.I * z 2)
  · simp only [Fin.isValue, Complex.I_pow_three, mul_neg, neg_mul, add_neg_cancel_right,
      Complex.I_pow_four, mul_one, sub_add_cancel, sub_neg_eq_add]
    linear_combination -hsC *
      ((finiteBoostX a b : ℂ) * z 0 + (finiteBoostY a b : ℂ) * Complex.I * z 1)
  · simp only [Fin.isValue, Complex.I_pow_three, mul_neg, neg_mul, sub_neg_eq_add,
      sub_add_cancel, Complex.I_pow_four, mul_one, add_sub_cancel_right]
    linear_combination -hsC *
      (-(finiteBoostX a b : ℂ) * z 1 - (finiteBoostY a b : ℂ) * Complex.I * z 0)

/-- The scalar and odd coefficients of the unrotated two-boost product
satisfy the unit hyperboloid identity. -/
theorem finite_boost_coefficients_mass_shell (a b : ℝ) :
    finiteBoostEvenNorm a b ^ 2 -
      finiteBoostX a b ^ 2 - finiteBoostY a b ^ 2 = 1 := by
  rw [finite_boost_even_norm_sq]
  calc
    finiteBoostScalar a b ^ 2 + finiteBoostPlane a b ^ 2 -
        finiteBoostX a b ^ 2 - finiteBoostY a b ^ 2 =
      (Real.cosh (a / 2) ^ 2 - Real.sinh (a / 2) ^ 2) *
        (Real.cosh (b / 2) ^ 2 - Real.sinh (b / 2) ^ 2) := by
          unfold finiteBoostScalar finiteBoostPlane finiteBoostX finiteBoostY
          ring
    _ = 1 := by rw [Real.cosh_sq_sub_sinh_sq, Real.cosh_sq_sub_sinh_sq]; ring

/-- The rotation of the two odd coefficients preserves their squared
length. This is the second ingredient needed to identify the remainder as a
normalized boost rather than an arbitrary linear map. -/
theorem finite_resultant_vector_norm (a b : ℝ) :
    finiteResultantX a b ^ 2 + finiteResultantY a b ^ 2 =
      finiteBoostX a b ^ 2 + finiteBoostY a b ^ 2 := by
  have hn := (finite_boost_even_norm_pos a b).ne'
  have hs := finite_boost_even_norm_sq a b
  unfold finiteResultantX finiteResultantY
  field_simp
  nlinarith [hs]

/-- The factor left after the Wigner rotor has positive scalar coefficient
and satisfies the unit mass-shell equation in the two-axis spinor algebra.
Its comparison with an operational lattice boost is a separate question. -/
theorem finite_resultant_boost_mass_shell (a b : ℝ) :
    finiteBoostEvenNorm a b ^ 2 -
      finiteResultantX a b ^ 2 - finiteResultantY a b ^ 2 = 1 := by
  linear_combination
    finite_boost_coefficients_mass_shell a b - finite_resultant_vector_norm a b

/-- The oriented Wigner angle is named only after the exact finite
factorization and its unit rotor have been proved. -/
def finiteWignerAngle (a b : ℝ) : ℝ :=
  -2 * Real.arctan (finiteBoostPlane a b / finiteBoostScalar a b)

theorem finite_wigner_angle_ratio (a b : ℝ) :
    Real.tan (-(finiteWignerAngle a b / 2)) =
      finiteBoostPlane a b / finiteBoostScalar a b := by
  have h : -(finiteWignerAngle a b / 2) =
      Real.arctan (finiteBoostPlane a b / finiteBoostScalar a b) := by
    unfold finiteWignerAngle
    ring
  rw [h, Real.tan_arctan]

theorem finite_wigner_angle_normalization (a b : ℝ) :
    Real.sqrt
        (1 + (finiteBoostPlane a b / finiteBoostScalar a b) ^ 2) =
      finiteBoostEvenNorm a b / finiteBoostScalar a b := by
  have hc := finite_boost_scalar_pos a b
  have hn := finite_boost_even_norm_pos a b
  have hs := finite_boost_even_norm_sq a b
  have hsq :
      (Real.sqrt
          (1 + (finiteBoostPlane a b / finiteBoostScalar a b) ^ 2)) ^ 2 =
        (finiteBoostEvenNorm a b / finiteBoostScalar a b) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hc.ne']
    nlinarith [hs]
  nlinarith [Real.sqrt_nonneg
    (1 + (finiteBoostPlane a b / finiteBoostScalar a b) ^ 2),
      div_nonneg hn.le hc.le]

theorem finite_wigner_angle_cos_half (a b : ℝ) :
    Real.cos (nativeCubicalSpinScale * finiteWignerAngle a b) =
      finiteWignerCosHalf a b := by
  have hphase : nativeCubicalSpinScale * finiteWignerAngle a b =
      -Real.arctan (finiteBoostPlane a b / finiteBoostScalar a b) := by
    rw [native_cubical_spin_scale_eq_half]
    unfold finiteWignerAngle
    ring
  rw [hphase, Real.cos_neg, Real.cos_arctan,
    finite_wigner_angle_normalization]
  unfold finiteWignerCosHalf
  have hc := (finite_boost_scalar_pos a b).ne'
  have hn := (finite_boost_even_norm_pos a b).ne'
  field_simp

theorem finite_wigner_angle_sin_half (a b : ℝ) :
    Real.sin (nativeCubicalSpinScale * finiteWignerAngle a b) =
      finiteWignerSinHalf a b := by
  have hphase : nativeCubicalSpinScale * finiteWignerAngle a b =
      -Real.arctan (finiteBoostPlane a b / finiteBoostScalar a b) := by
    rw [native_cubical_spin_scale_eq_half]
    unfold finiteWignerAngle
    ring
  rw [hphase, Real.sin_neg, Real.sin_arctan,
    finite_wigner_angle_normalization]
  unfold finiteWignerSinHalf
  have hc := (finite_boost_scalar_pos a b).ne'
  have hn := (finite_boost_even_norm_pos a b).ne'
  field_simp

/-- The rotor computed from two finite boosts is the inherited cubical
continuous turn at the derived angle. -/
theorem finite_wigner_rotor_eq_inherited_turn (a b : ℝ) (z : CubicalCell4) :
    finiteWignerRotor a b z =
      standardCubicalContinuousTurn (finiteWignerAngle a b) 2 z := by
  unfold finiteWignerRotor standardCubicalContinuousTurn
  rw [finite_wigner_angle_cos_half, finite_wigner_angle_sin_half]

/-- The complete finite result, stated with the existing action-derived
rotation operator rather than the intermediate coefficient implementation. -/
theorem finite_wigner_inherited_turn_factorization
    (a b : ℝ) (z : CubicalCell4) :
    standardCubicalContinuousTurn (finiteWignerAngle a b) 2
        (finiteResultantBoost a b z) =
      standardCubicalFiniteBoost 0 a
        (standardCubicalFiniteBoost 1 b z) := by
  rw [← finite_wigner_rotor_eq_inherited_turn]
  exact finite_wigner_spinor_factorization a b z


end
end LeanLorentz
