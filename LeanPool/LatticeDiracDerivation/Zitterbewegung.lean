/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanDiracDerivation at commit
becd260e0abe9adfa01f4bc2e9d9777a583ea7b6.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license. See the existing project MIT notice.
-/

module

public import LeanPool.LatticeDiracDerivation.CompleteFreeDirac
public import LeanPool.LatticeDiracDerivation.ScaleIdentifiability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Rest-sector coherent cross-frequency current

Restores the historical free-sector zitterbewegung readout using the
current action-derived Hamiltonian and the same invertible spectral map.
The integrated current is an expectation-value readout, not a localized
electron trajectory, a nonlinear result, or an SI calibration.
-/

@[expose] public section

namespace LeanDirac.Zitterbewegung

open Complex
noncomputable section

/-- The unit coherent-state normalization from two equal rest branches. -/
def normalization : ℝ := 1 / Real.sqrt 2

/-- The actual positive-frequency rest branch in the native four-component readout. -/
def positiveBranch (t : ℝ) : CubicalCell4
  | 0 => ⟨normalization * Real.cos (chi0 * t),
      -(normalization * Real.sin (chi0 * t))⟩
  | _ => 0

/-- The actual negative-frequency rest branch in the native four-component readout. -/
def negativeBranch (t : ℝ) : CubicalCell4
  | 2 => ⟨normalization * Real.cos (chi0 * t),
      normalization * Real.sin (chi0 * t)⟩
  | _ => 0

/-- The coherent superposition of the two opposite rest-frequency branches. -/
def coherentState (t : ℝ) : CubicalCell4 :=
  fun j => positiveBranch t j + negativeBranch t j

/-- The inverse canonical spectral readout giving the actual native two-channel phase. -/
def nativePhase (t : ℝ) : UniformTwoChannelPhase :=
  canonicalSpectralReadoutInverse chi0 chi0 0 0 0 (coherentState t)

/-- The projected native Dirac current of the coherent rest readout. -/
def velocity (t : ℝ) : ℝ := cubicalDiracCurrent 2 (coherentState t)

/-- The integrated projected current readout with zero integration constant. -/
def positionReadout (t : ℝ) : ℝ :=
  (c19ContinuumSpeed / (2 * chi0)) * Real.sin (2 * chi0 * t)

theorem normalization_sq : normalization ^ 2 = (1 : ℝ) / 2 := by
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  unfold normalization
  field_simp [hsqrt]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem rest_readout (t : ℝ) :
    canonicalSpectralMomentumReadout chi0 chi0 (fun _ => 0) (nativePhase t) =
      coherentState t := by
  simpa [canonicalSpectralMomentumReadout, nativePhase] using
    canonical_spectral_readout_right_inverse chi0 chi0 0 0 0
      (by norm_num [chi0]) (by norm_num [chi0]) (by ring) (coherentState t)

theorem rest_eigenbranches (t : ℝ) :
    cubicalStandardHamiltonian (chi0 : ℂ) 0 0 0 (positiveBranch t) =
       (fun j => (chi0 : ℂ) * positiveBranch t j) ∧
    cubicalStandardHamiltonian (chi0 : ℂ) 0 0 0 (negativeBranch t) =
       (fun j => -(chi0 : ℂ) * negativeBranch t j) := by
  constructor <;> funext j <;> fin_cases j <;>
    simp [cubicalStandardHamiltonian, cubicalStandardSpatial,
      cubicalStandardBeta, positiveBranch, negativeBranch]

theorem density_one (t : ℝ) : cubicalCell4Density (coherentState t) = 1 := by
  simp [cubicalCell4Density, coherentState, positiveBranch, negativeBranch,
    Complex.normSq, Fin.sum_univ_succ]
  ring_nf
  rw [normalization_sq]
  nlinarith [Real.sin_sq_add_cos_sq (chi0 * t)]

theorem pure_branch_currents_zero (t : ℝ) :
    (∀ axis : Fin 3, cubicalDiracCurrent axis (positiveBranch t) = 0) ∧
    (∀ axis : Fin 3, cubicalDiracCurrent axis (negativeBranch t) = 0) := by
  constructor <;> intro axis <;> fin_cases axis <;>
    simp [cubicalDiracCurrent, cubicalCell4RealPair, cubicalVelocityOperator,
      cubicalStandardAlphaX, cubicalStandardAlphaY, cubicalStandardAlphaZ,
      positiveBranch, negativeBranch, Complex.mul_re, Fin.sum_univ_succ]

theorem velocity_cross_term (t : ℝ) :
    velocity t = c19ContinuumSpeed * Real.cos (2 * chi0 * t) := by
  rw [show 2 * chi0 * t = 2 * (chi0 * t) by ring, Real.cos_two_mul]
  simp [velocity, coherentState, positiveBranch, negativeBranch,
    cubicalDiracCurrent, cubicalCell4RealPair, cubicalVelocityOperator,
    cubicalStandardAlphaZ, Complex.mul_re, Complex.mul_im, Fin.sum_univ_succ]
  ring_nf
  rw [normalization_sq]
  have htrig : Real.sin (chi0 * t) ^ 2 =
      1 - Real.cos (chi0 * t) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (chi0 * t)]
  rw [htrig]
  ring

theorem action_generator_readout (t : ℝ) :
    canonicalSpectralMomentumReadout chi0 chi0 (fun _ => 0)
      (uniformVacuumNativeGenerator chi0 (fun _ => 0) (nativePhase t)) =
      fun j => -I * cubicalStandardHamiltonian (chi0 : ℂ) 0 0 0
        (coherentState t) j := by
  have h := canonical_spectral_native_generator_exact chi0 chi0 (fun _ => 0)
    (by norm_num [chi0]) (by norm_num [chi0]) (by simp) (nativePhase t)
  rw [rest_readout] at h
  have hdefect : canonicalSpectralMomentumReadout chi0 chi0 (fun _ => 0)
      (uniformNativeSpatialDefectPhase (fun _ => 0) (nativePhase t)) =
      fun _ => 0 := by
    funext j
    fin_cases j <;>
      simp [canonicalSpectralMomentumReadout, uniformNativeSpatialDefectPhase,
        c19_spatial_remainder_zero_at_origin, canonicalSpectralReadout,
        nativePositiveAmplitude, nativeNegativeAmplitude,
        normalizedPositiveFrequencyEmbedding, normalizedNegativeFrequencyEmbedding,
        positivePauliSpatial]
  rw [hdefect] at h
  simpa [uniformContinuumPx, uniformContinuumPy, uniformContinuumPz] using h


/-- The same coherent native phase is admitted by the exact periodic
transverse action at rest.  No spatial or temporal approximation is
inserted into this continuous-time generator identification. -/
theorem periodic_rest_action {L : ℕ} [NeZero L]
    (mode : PeriodicC19FourierMode L (fun _ => 0)) (t : ℝ) :
    periodicNativeTransverseTangentGenerator chi0
        (periodicFullNativeTangentEmbed mode (nativePhase t)) =
      periodicFullNativeTangentEmbed mode
        (uniformVacuumNativeGenerator chi0 (fun _ => 0) (nativePhase t)) :=
  (periodic_full_native_action_to_canonical_spectral chi0 chi0
    (by norm_num [chi0]) (by norm_num [chi0]) (by norm_num [chi0])
    (by simp) mode (nativePhase t)).1
theorem trajectory_derivative (t : ℝ) (j : Fin 4) :
    let flow := canonicalSpectralMomentumReadout chi0 chi0 (fun _ => 0)
      (uniformVacuumNativeGenerator chi0 (fun _ => 0) (nativePhase t))
    HasDerivAt (fun s => (coherentState s j).re) (flow j).re t ∧
    HasDerivAt (fun s => (coherentState s j).im) (flow j).im t := by
  dsimp only
  rw [action_generator_readout]
  have hc := ((hasDerivAt_const_mul (x := t) chi0).cos).const_mul normalization
  have hs := ((hasDerivAt_const_mul (x := t) chi0).sin).const_mul normalization
  constructor <;> fin_cases j
  · suffices hd : HasDerivAt (fun s => normalization * Real.cos (chi0 * s))
        (-(chi0 * (normalization * Real.sin (chi0 * t)))) t by
      simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
        cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using hd
    apply hc.congr_deriv
    ring
  · simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using
      (hasDerivAt_const t (0 : ℝ))
  · suffices hd : HasDerivAt (fun s => normalization * Real.cos (chi0 * s))
        (-(chi0 * (normalization * Real.sin (chi0 * t)))) t by
      simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
        cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using hd
    apply hc.congr_deriv
    ring
  · simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using
      (hasDerivAt_const t (0 : ℝ))
  · suffices hd : HasDerivAt (fun s => -(normalization * Real.sin (chi0 * s)))
        (-(chi0 * (normalization * Real.cos (chi0 * t)))) t by
      simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
        cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using hd
    apply hs.neg.congr_deriv
    ring
  · simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using
      (hasDerivAt_const t (0 : ℝ))
  · suffices hd : HasDerivAt (fun s => normalization * Real.sin (chi0 * s))
        (chi0 * (normalization * Real.cos (chi0 * t))) t by
      simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
        cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using hd
    apply hs.congr_deriv
    ring
  · simpa [coherentState, positiveBranch, negativeBranch, cubicalStandardHamiltonian,
      cubicalStandardSpatial, cubicalStandardBeta, Complex.mul_re, Complex.mul_im] using
      (hasDerivAt_const t (0 : ℝ))

theorem position_derivative (t : ℝ) : HasDerivAt positionReadout (velocity t) t := by
  unfold positionReadout
  rw [velocity_cross_term]
  have h := ((hasDerivAt_const_mul (x := t) (2 * chi0)).sin).const_mul
    (c19ContinuumSpeed / (2 * chi0))
  apply h.congr_deriv
  calc
    c19ContinuumSpeed / (2 * chi0) *
        (Real.cos (2 * chi0 * t) * (2 * chi0)) =
      (c19ContinuumSpeed / (2 * chi0) * (2 * chi0)) *
        Real.cos (2 * chi0 * t) := by ring
    _ = c19ContinuumSpeed * Real.cos (2 * chi0 * t) := by
      rw [show c19ContinuumSpeed / (2 * chi0) * (2 * chi0) =
        c19ContinuumSpeed by norm_num [chi0]]

theorem frequency_and_amplitude :
    2 * chi0 = 38 ∧ c19ContinuumSpeed / (2 * chi0) = Real.sqrt 12 / 38 ∧
      c19ContinuumSpeed / (2 * chi0) = freeFermionNativeComptonLength / 2 := by
  refine ⟨free_fermion_rest_gap_is_thirty_eight, ?_, ?_⟩
  · norm_num [chi0, c19ContinuumSpeed]
  · unfold freeFermionNativeComptonLength
    have hmass : chi0 ≠ 0 := by norm_num [chi0]
    field_simp [hmass]

end
end LeanDirac.Zitterbewegung
