/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanBornRuleDerivation at exact revision
5f66a5b8cbee6eedd7d631f214adfcc77788992f.
The upstream repository is MIT-licensed; preserve its existing notice.
-/
module

public import LeanPool.C19Born.Spin
public import TauCeti.Analysis.InnerProductSpace.Projectivization

/-! The actual nonzero rest transverse amplitudes define a ray in an
independent Hilbert-space projectivization. Compare its coordinate-ray
transition probabilities with the component-to-total charges evaluated
from the unchanged action. This is a mathematical weight identity, not a
physical detector-frequency or exclusive-record theorem. -/

@[expose] public section

noncomputable section
namespace C19Born.TauCetiComparison
open LeanDirac C19Pauli C19Born.Angles
open scoped InnerProductSpace LinearAlgebra.Projectivization ComplexConjugate

/-- The two-dimensional complex Hilbert space for readout amplitudes. -/
abbrev Carrier := EuclideanSpace ℂ (Fin 2)

/-- Identify a native transverse cell with its complex Hilbert readout. -/
def readInput (v : UniformCell2) : Carrier := WithLp.toLp 2 v

theorem read_norm_sq (v : UniformCell2) :
    ‖readInput v‖ ^ 2 = uniformCell2Density v := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ j : Fin 2, ‖v j‖ ^ 2 = _
  simp only [Complex.sq_norm, uniformCell2Density]

theorem read_nonzero {v : UniformCell2} (hv : v ≠ 0) : readInput v ≠ 0 := by
  intro h
  apply hv
  funext j
  have hj := congrArg (fun w : Carrier => w j) h
  simpa [readInput] using hj

/-- The unit vector supported on the chosen coordinate of the readout space. -/
def coordinateBasis (j : Fin 2) : Carrier := EuclideanSpace.single j 1

theorem orthonormal_coordinates : Orthonormal ℂ coordinateBasis :=
  EuclideanSpace.orthonormal_single

theorem coordinate_norm (j : Fin 2) : ‖coordinateBasis j‖ = 1 :=
  orthonormal_coordinates.norm_eq_one j

theorem coordinate_nonzero (j : Fin 2) : coordinateBasis j ≠ 0 := by
  intro h
  have hn := coordinate_norm j
  rw [h, norm_zero] at hn
  norm_num at hn

theorem coordinate_inner (v : UniformCell2) (j : Fin 2) :
    ⟪coordinateBasis j, readInput v⟫_ℂ = v j := by
  rw [coordinateBasis, EuclideanSpace.inner_single_left]
  simp [readInput]

/-- The ray of a nonzero native input represented in the Hilbert readout space. -/
def sourceRay (v : UniformCell2) (hv : v ≠ 0) : Projectivization ℂ Carrier :=
  Projectivization.mk ℂ (readInput v) (read_nonzero hv)

/-- The ray represented by the chosen unit coordinate vector. -/
def coordinateRay (j : Fin 2) : Projectivization ℂ Carrier :=
  Projectivization.mk ℂ (coordinateBasis j) (coordinate_nonzero j)

/-- Independent ray transition probability from the source to a coordinate ray. -/
def importedProbability (v : UniformCell2) (hv : v ≠ 0) (j : Fin 2) : ℝ :=
  (coordinateRay j).rayTransitionProbability (sourceRay v hv)

theorem imported_probability_eq (v : UniformCell2) (hv : v ≠ 0) (j : Fin 2) :
    importedProbability v hv j = Complex.normSq (v j) / uniformCell2Density v := by
  unfold importedProbability coordinateRay sourceRay
  rw [Projectivization.rayTransitionProbability_mk, coordinate_inner,
    coordinate_norm, read_norm_sq, Complex.sq_norm, one_pow, one_mul]

/-- Coordinate label zero is the negative native spin on the first cube axis. -/
def nativeSign (j : Fin 2) : ℝ := if j = 0 then -1 else 1

theorem projected_density_eq (v : UniformCell2) (j : Fin 2) :
    uniformCell2Density (filter2 (axisDir 0) (nativeSign j) v) =
      Complex.normSq (v j) := by
  fin_cases j <;>
    simp [nativeSign, uniformCell2Density, filter2, block, axisDir, Fin.sum_univ_two,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- For arbitrary nonzero amplitudes, the native action charge fraction is
the independent ray transition probability, without normalizing the input
by hand or choosing a probability as input. -/
theorem native_charge_to_ray (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) =
      importedProbability v hv j := by
  rw [component_ratio L hv, ← (agreement L hv (axisDir 0) (nativeSign j) false).2,
    projected_density_eq, imported_probability_eq]

theorem positive_source_density (v : UniformCell2) (hv : v ≠ 0) :
    0 < uniformCell2Density v := by
  rw [← read_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (read_nonzero hv)) _

/-- Both native channel charges exhaust the source charge: the imported
probabilities cover the complete actual two-dimensional input. -/
theorem complete_probability_mass (v : UniformCell2) (hv : v ≠ 0) :
    ∑ j : Fin 2, importedProbability v hv j = 1 := by
  simp_rw [imported_probability_eq v hv]
  rw [← Finset.sum_div]
  change uniformCell2Density v / uniformCell2Density v = 1
  exact div_self (positive_source_density v hv).ne'

theorem native_charge_range (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    0 ≤ componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ∧
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) ≤ 1 := by
  rw [native_charge_to_ray L v hv]
  unfold importedProbability
  exact ⟨Projectivization.rayTransitionProbability_nonneg _ _,
    Projectivization.rayTransitionProbability_le_one _ _⟩

/-- Zero native charge fraction is exactly orthogonality to the selected
coordinate line, not a postulated exclusive detector event. -/
theorem native_charge_zero_iff (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 0 ↔
      v j = 0 := by
  rw [native_charge_to_ray L v hv]
  unfold importedProbability coordinateRay sourceRay
  rw [Projectivization.rayTransitionProbability_mk_eq_zero_iff, coordinate_inner]

theorem native_charge_one_iff (L : ℕ) [NeZero L] (v : UniformCell2)
    (hv : v ≠ 0) (j : Fin 2) :
    componentCharge L v (axisDir 0) (nativeSign j) / actionCharge (rest L v) = 1 ↔
      coordinateRay j = sourceRay v hv := by
  rw [native_charge_to_ray L v hv]
  unfold importedProbability
  exact Projectivization.rayTransitionProbability_eq_one_iff

/-- A real-amplitude witness with unequal squared coordinate weights. -/
def unequalInput : UniformCell2 := ![(3 : ℂ), (4 : ℂ)]

theorem unequal_nonzero : unequalInput ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [unequalInput] at hh

theorem unequal_density : uniformCell2Density unequalInput = 25 := by
  norm_num [unequalInput, uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply]

/-- A non-normalized source produces two distinct strictly positive ray
probabilities and the corresponding native action-charge fractions. -/
theorem unequal_native_ray_weights (L : ℕ) [NeZero L] :
    importedProbability unequalInput unequal_nonzero 0 = 9 / 25 ∧
    importedProbability unequalInput unequal_nonzero 1 = 16 / 25 ∧
    componentCharge L unequalInput (axisDir 0) (-1) / actionCharge (rest L unequalInput) =
      9 / 25 ∧
    componentCharge L unequalInput (axisDir 0) 1 / actionCharge (rest L unequalInput) =
      16 / 25 := by
  have h0 := native_charge_to_ray L unequalInput unequal_nonzero 0
  have h1 := native_charge_to_ray L unequalInput unequal_nonzero 1
  have p0 : importedProbability unequalInput unequal_nonzero 0 = 9 / 25 := by
    rw [imported_probability_eq, unequal_density]
    norm_num [unequalInput, Complex.normSq_apply]
  have p1 : importedProbability unequalInput unequal_nonzero 1 = 16 / 25 := by
    rw [imported_probability_eq, unequal_density]
    norm_num [unequalInput, Complex.normSq_apply]
  exact ⟨p0, p1, by simpa [nativeSign] using h0.trans p0,
    by simpa [nativeSign] using h1.trans p1⟩

/-- The actual two transverse components give the complex inner product in
the independent Hilbert carrier, including their relative phase. -/
theorem inner_readout (v w : UniformCell2) :
    ⟪readInput w, readInput v⟫_ℂ = conj (w 0) * v 0 + conj (w 1) * v 1 := by
  rw [PiLp.inner_apply]
  change (∑ j : Fin 2, ⟪w j, v j⟫_ℂ) = _
  simp only [RCLike.inner_apply', Fin.sum_univ_two]

/-- The exact imported ray probability has the angle law of the native
polarizations, for arbitrary nonzero complex amplitudes on both sides. -/
theorem native_ray_angle (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0) :
    (sourceRay w hw).rayTransitionProbability (sourceRay v hv) =
      (1 + (axis v).dot (axis w)) / 2 := by
  unfold sourceRay
  rw [Projectivization.rayTransitionProbability_mk, read_norm_sq, read_norm_sq,
    Complex.sq_norm, inner_readout]
  have nv := (positive_source_density v hv).ne'
  have nw := (positive_source_density w hw).ne'
  unfold Direction.dot axis
  field_simp [nv, nw]
  simp only [uniformCell2Density, Fin.sum_univ_two, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The two actual action charges for the analyzer axis generated by an
arbitrary nonzero reference amplitude are the imported ray probability and
its complement. The analyzer is determined by the native polarization, not
by a prescribed probability or chosen detector distribution. -/
theorem native_charge_to_reference_ray (L : ℕ) [NeZero L]
    (v w : UniformCell2) (hv : v ≠ 0) (hw : w ≠ 0) :
    componentCharge L v (axis w) 1 / actionCharge (rest L v) =
      (sourceRay w hw).rayTransitionProbability (sourceRay v hv) ∧
    componentCharge L v (axis w) (-1) / actionCharge (rest L v) =
      1 - (sourceRay w hw).rayTransitionProbability (sourceRay v hv) := by
  rw [component_ratio L hv, component_ratio L hv,
    aligned_share L hv (axis_unit_of_input hv) (axis_aligned hv) _
      (axis_unit_of_input hw) 1 (by norm_num),
    aligned_share L hv (axis_unit_of_input hv) (axis_aligned hv) _
      (axis_unit_of_input hw) (-1) (by norm_num), native_ray_angle]
  constructor <;> ring

/-- A complex-amplitude witness for the reference-generated analyzer. -/
def complexInput : UniformCell2 := ![(1 : ℂ), Complex.I]

/-- The non-coordinate complex reference spinor for the witness. -/
def complexReference : UniformCell2 := ![(2 : ℂ), Complex.I]

theorem complex_input_nonzero : complexInput ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [complexInput] at hh

theorem complex_reference_nonzero : complexReference ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [complexReference] at hh

/-- Off-coordinate complex analyzer: neither amplitude is a coordinate
state, and the native opposite weights are unequal and nonzero. -/
theorem complex_reference_witness (L : ℕ) [NeZero L] :
    (sourceRay complexReference complex_reference_nonzero).rayTransitionProbability
        (sourceRay complexInput complex_input_nonzero) = 9 / 10 ∧
    componentCharge L complexInput (axis complexReference) 1 /
      actionCharge (rest L complexInput) = 9 / 10 ∧
    componentCharge L complexInput (axis complexReference) (-1) /
      actionCharge (rest L complexInput) = 1 / 10 := by
  have h := native_charge_to_reference_ray L complexInput complexReference
    complex_input_nonzero complex_reference_nonzero
  have hp : (sourceRay complexReference complex_reference_nonzero).rayTransitionProbability
      (sourceRay complexInput complex_input_nonzero) = 9 / 10 := by
    rw [native_ray_angle]
    norm_num [complexInput, complexReference, axis, Direction.dot, uniformCell2Density,
      Fin.sum_univ_two, Complex.normSq_apply]
  rw [hp] at h
  exact ⟨hp, h.1, by linarith [h.2]⟩

end C19Born.TauCetiComparison
