/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Born.MathlibProjectionComparison
public import LeanPool.AxQM.Postulates.API.ProjectiveMeasurement

/-! Compare the actual prepared rest-input filter and action-charge ratios with
the independent AxQM projective measurement library (W. W. Yin, F. H. L.
Koppens; exact native owner proof base 5f66a5b8cbee6eedd7d631f214adfcc77788992f;
accepted LeanPool AxQM provider at
a861f6d25d262ad87f6a524b6c299c4786f80e72; upstream AxQMLib
1bc3602193961227cad4f5fd3ae794fb584c05b6, Apache-2.0). This is a finite normalized
mathematical readout, not a physical apparatus event or empirical frequency. -/

@[expose] public noncomputable section
namespace C19Born.AxQMComparison
open LeanDirac C19Pauli C19Born.Angles C19Born.TauCetiComparison
open C19Born.MathlibProjectionComparison
open scoped InnerProductSpace ComplexConjugate

/-- The independent two-dimensional quantum system carried by the native readout space. -/
abbrev modelSystem : AxQM.QSystem := { space := Carrier }

/-- The real inverse norm, embedded in the complex scalar field. -/
def normalScalar (v : UniformCell2) : ℂ := ((‖readInput v‖⁻¹ : ℝ) : ℂ)

/-- The native readout normalized to unit norm when the input is nonzero. -/
def normalizedRead (v : UniformCell2) : Carrier := normalScalar v • readInput v

theorem normal_scalar_norm (v : UniformCell2) :
    ‖normalScalar v‖ = ‖readInput v‖⁻¹ := by
  simp [normalScalar, Complex.norm_real]

theorem normalized_read_norm {v : UniformCell2} (hv : v ≠ 0) :
    ‖normalizedRead v‖ = 1 := by
  rw [normalizedRead, norm_smul, normal_scalar_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (read_nonzero hv))

/-- The independent pure state represented by the normalized native readout. -/
def pureRead (v : UniformCell2) (hv : v ≠ 0) : AxQM.PureState modelSystem :=
  ⟨normalizedRead v, normalized_read_norm hv⟩

/-- A reference amplitude determines both basis directions; no free basis
    vector or probability is postulated. -/
def complementInput (w : UniformCell2) : UniformCell2 :=
  ![-conj (w 1), conj (w 0)]

theorem complement_nonzero {w : UniformCell2} (hw : w ≠ 0) :
    complementInput w ≠ 0 := by
  intro h
  apply hw
  funext j
  fin_cases j
  · simpa [complementInput] using congrArg (fun z : ℂ => conj z) (congrFun h 1)
  · simpa [complementInput] using congrArg (fun z : ℂ => conj z) (congrFun h 0)

/-- The normalized reference and its explicit orthogonal complement. -/
def readoutFamily (w : UniformCell2) : Fin 2 → Carrier :=
  ![normalizedRead w, normalizedRead (complementInput w)]

theorem reference_complement_orthogonal (w : UniformCell2) :
    ⟪readInput w, readInput (complementInput w)⟫_ℂ = 0 := by
  rw [inner_readout]
  change conj (w 0) * -(conj (w 1)) + conj (w 1) * conj (w 0) = 0
  ring

theorem complement_reference_orthogonal (w : UniformCell2) :
    ⟪readInput (complementInput w), readInput w⟫_ℂ = 0 := by
  rw [← inner_conj_symm, reference_complement_orthogonal]
  simp

theorem readout_orthonormal (w : UniformCell2) (hw : w ≠ 0) :
    Orthonormal ℂ (readoutFamily w) := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [readoutFamily, inner_self_eq_norm_sq_to_K, normalized_read_norm hw]
  · change ⟪normalizedRead w, normalizedRead (complementInput w)⟫_ℂ = 0
    simp only [normalizedRead, inner_smul_left, inner_smul_right,
      reference_complement_orthogonal, mul_zero]
  · change ⟪normalizedRead (complementInput w), normalizedRead w⟫_ℂ = 0
    simp only [normalizedRead, inner_smul_left, inner_smul_right,
      complement_reference_orthogonal, mul_zero]
  · simp [readoutFamily, inner_self_eq_norm_sq_to_K,
      normalized_read_norm (complement_nonzero hw)]

/-- The orthonormal basis obtained from the two normalized native readouts. -/
def readoutBasis (w : UniformCell2) (hw : w ≠ 0) :
    OrthonormalBasis (Fin 2) ℂ modelSystem.space :=
  OrthonormalBasis.mk (readout_orthonormal w hw)
    ((readout_orthonormal w hw).linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp [Carrier])).ge

@[simp] theorem readout_basis_apply (w : UniformCell2) (hw : w ≠ 0) (i : Fin 2) :
    readoutBasis w hw i = readoutFamily w i := by
  simp [readoutBasis]

/-- The independent projective measurement of the native reference basis. -/
def nativeMeasurement (w : UniformCell2) (hw : w ≠ 0) :
    AxQM.Measurement (Fin 2) modelSystem :=
  AxQM.Measurement.ofOrthonormalBasis (S := modelSystem) (readoutBasis w hw)

theorem native_measurement_projective (w : UniformCell2) (hw : w ≠ 0) :
    (nativeMeasurement w hw).IsProjective :=
  AxQM.Measurement.isProjective_ofOrthonormalBasis (S := modelSystem) (readoutBasis w hw)

/-- Independently constructed AxQM measurement's first component recovers
    the actual native positive filter, for the arbitrary complex reference. -/
theorem positive_measurement_filter (v w : UniformCell2) (hw : w ≠ 0) :
    (nativeMeasurement w hw).op 0 (readInput v) =
      readInput (filter2 (axis w) 1 v) := by
  rw [nativeMeasurement, AxQM.Measurement.ofOrthonormalBasis_op,
    InnerProductSpace.rankOne_apply]
  rw [← Submodule.starProjection_unit_singleton ℂ
    ((readoutBasis w hw).orthonormal.norm_eq_one 0)]
  rw [readout_basis_apply]
  change (ℂ ∙ normalizedRead w).starProjection (readInput v) = _
  rw [normalizedRead]
  have hn : normalScalar w ≠ 0 := by
    rw [normalScalar]
    exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (read_nonzero hw))
  simpa only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn), referenceLine] using
    (positive_filter_eq v w hw).symm

/-- The independent resolution of identity identifies the opposite native
    filter with the other measurement operator. -/
theorem negative_measurement_filter (v w : UniformCell2) (hw : w ≠ 0) :
    (nativeMeasurement w hw).op 1 (readInput v) =
      readInput (filter2 (axis w) (-1) v) := by
  have h := congrArg (fun M : modelSystem →L[ℂ] modelSystem => M (readInput v))
    ((native_measurement_projective w hw).sum_op_eq_one)
  simp only [Fin.sum_univ_two] at h
  change (nativeMeasurement w hw).op 0 (readInput v) +
    (nativeMeasurement w hw).op 1 (readInput v) = readInput v at h
  rw [positive_measurement_filter v w hw] at h
  exact add_left_cancel (h.trans (native_filters_sum v w).symm)

theorem measurement_probability_norm (v w : UniformCell2) (hv : v ≠ 0)
    (hw : w ≠ 0) (i : Fin 2) :
    (nativeMeasurement w hw).bornProb (pureRead v hv).toState i =
      ‖(nativeMeasurement w hw).op i (readInput v)‖ ^ 2 / ‖readInput v‖ ^ 2 := by
  rw [nativeMeasurement, AxQM.Measurement.bornProb_ofOrthonormalBasis_toState,
    AxQM.Measurement.ofOrthonormalBasis_op, InnerProductSpace.rankOne_apply, norm_smul,
    (readoutBasis w hw).orthonormal.norm_eq_one i, mul_one]
  change ‖inner ℂ (readoutBasis w hw i) (normalScalar v • readInput v)‖ ^ 2 = _
  rw [inner_smul_right, norm_mul, normal_scalar_norm, mul_pow, inv_pow, div_eq_mul_inv]
  ring

/-- The actual two native action-charge fractions coincide with the
    independently defined two-outcome projective measurement probabilities. -/
theorem native_charge_to_measurement (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0) :
    componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      (nativeMeasurement w hw).bornProb (pureRead v hv).toState 0 ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      (nativeMeasurement w hw).bornProb (pureRead v hv).toState 1 := by
  rw [measurement_probability_norm v w hv hw 0,
    measurement_probability_norm v w hv hw 1, positive_measurement_filter v w hw,
    negative_measurement_filter v w hw, positive_filter_eq v w hw, negative_filter_eq v w hw]
  exact native_charge_to_projector_norms L v w hv hw

theorem independent_unequal_measurement_witness (L : ℕ) [NeZero L] :
    (nativeMeasurement complexReference complex_reference_nonzero).bornProb
      (pureRead complexInput complex_input_nonzero).toState 0 = 9 / 10 ∧
    (nativeMeasurement complexReference complex_reference_nonzero).bornProb
      (pureRead complexInput complex_input_nonzero).toState 1 = 1 / 10 := by
  have h := native_charge_to_measurement L complexInput complexReference
    complex_input_nonzero complex_reference_nonzero
  have hw := complex_reference_witness L
  exact ⟨h.1.symm.trans hw.2.1, h.2.symm.trans hw.2.2⟩

end C19Born.AxQMComparison
