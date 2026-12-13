/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance. The source commit is pinned in the project card.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.DiracPacketAmplitude

/-! # Four-component Dirac packet comparison along generated frame paths -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open LeanDirac hiding chi0
open BigOperators LeanEinstein.V37Substrate

/-- Prepare a positive-frequency mode from either native transverse position channel. -/
def positiveDiracChartData {I : Type*} (a : PacketChart I .matter) (i : I)
    (position : UniformCell2) : UniformTwoChannelPhase :=
  (position, fun j => -Complex.I * ((observedMomentum .matter (a.k i)).1 : ℂ) * position j)

theorem positive_dirac_chart_residual {I : Type*} (a : PacketChart I .matter) (i : I)
    (position : UniformCell2) :
    diracChartResidual a i (positiveDiracChartData a i position) = 0 := by
  let mode := observedMomentum .matter (a.k i)
  let data := positiveDiracChartData a i position
  let z := diracChartSpinor a i data
  have hs : mode.1 ^ 2 = chi0 ^ 2 + mode.2 0 ^ 2 + mode.2 1 ^ 2 + mode.2 2 ^ 2 := by
    unfold mode observedMomentum
    change (Real.sqrt (branchContinuumSq .matter (a.k i))) ^ 2 = _
    rw [Real.sq_sqrt]
    · simp only [branchContinuumSq, branchMassSq, momentumNormSq, mul_pow,
        c19_continuum_speed_square]
      ring
    · unfold branchContinuumSq branchMassSq momentumNormSq
      positivity
  have hc : (mode.1 : ℂ) ^ 2 =
      (chi0 : ℂ) ^ 2 + (mode.2 0 : ℂ) ^ 2 + (mode.2 1 : ℂ) ^ 2 + (mode.2 2 : ℂ) ^ 2 := by
    exact_mod_cast hs
  have hd : uniformTwoChannelKleinGordonVector chi0 (mode.2 0) (mode.2 1) (mode.2 2) data =
      uniformTwoChannelScale (-Complex.I * (mode.1 : ℂ)) data := by
    apply Prod.ext
    · rfl
    · funext j
      change -((chi0 : ℂ) ^ 2 + (mode.2 0 : ℂ) ^ 2 + (mode.2 1 : ℂ) ^ 2 +
        (mode.2 2 : ℂ) ^ 2) * position j =
        (-Complex.I * (mode.1 : ℂ)) * (-Complex.I * (mode.1 : ℂ) * position j)
      rw [← hc]
      linear_combination -(mode.1 : ℂ) ^ 2 * position j * Complex.I_sq
  have he (j : Fin 4) :
      cubicalStandardHamiltonian chi0 (mode.2 0) (mode.2 1) (mode.2 2) z j =
      (mode.1 : ℂ) * z j := by
    have h := congrArg
      (fun d => cubicalPhaseReadout chi0 (mode.2 0) (mode.2 1) (mode.2 2) d j) hd
    rw [cubical_phase_readout_intertwines _ _ _ _ (by norm_num [chi0]),
      cubical_phase_readout_scale] at h
    change -Complex.I * cubicalStandardHamiltonian chi0 (mode.2 0) (mode.2 1) (mode.2 2) z j =
      (-Complex.I * (mode.1 : ℂ)) * z j at h
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
      (by simpa only [mul_assoc] using h)
  change covariantSpinorDiracResidual chi0 mode.1 (mode.2 0) (mode.2 1) (mode.2 2) z = 0
  rw [covariant_spinor_dirac_residual_is_hamiltonian_residual]
  funext j
  have hj := he j
  fin_cases j
  all_goals first | exact sub_eq_zero.mpr hj.symm | exact neg_eq_zero.mpr (sub_eq_zero.mpr hj.symm)

/-- The spinor step uses the inherited frame step directly.
Retained for packet-window clients written against the explicit conversion. -/
abbrev FrameStep.spinorStep (step : FrameStep) : CovariantObservableLorentzStep := step

private def momentumState (mode : FourVector) : CovariantObservableMomentumState :=
  ⟨mode.1, mode.2⟩

private theorem frame_spinor_kinematics (steps : List FrameStep) (mode : FourVector) :
    covariantObservableApplyKinematicWord steps (momentumState mode) =
      momentumState (steps.foldl (fun value step => step.apply value) mode) := by
  induction steps generalizing mode with
  | nil => rfl
  | cons step rest ih =>
    simp only [covariantObservableApplyKinematicWord, List.foldl_cons]
    cases step with
    | boost axis η =>
      exact ih (nativeContinuumBoost axis η mode)
    | rotation axis angle =>
      exact ih (nativeContinuumRotation axis angle mode)

private theorem rotation_component_error (axis : Fin 3) (angle : ℝ) (z w : CubicalCell4)
    (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖standardCubicalContinuousTurn angle axis z j -
      standardCubicalContinuousTurn angle axis w j‖ ≤
      (|Real.cos (nativeCubicalSpinScale * angle)| +
        |Real.sin (nativeCubicalSpinScale * angle)|) * error := by
  let c := Real.cos (nativeCubicalSpinScale * angle)
  let s := Real.sin (nativeCubicalSpinScale * angle)
  let g := standardCubicalPlaneBivector axis
  have form (v : CubicalCell4) : standardCubicalContinuousTurn angle axis v j =
      (c : ℂ) * v j - (s : ℂ) * g v j := by
    change (c : ℂ) * v j - 2 * Complex.I * (s : ℂ) * standardCubicalSpin axis v j = _
    rw [standardCubicalSpin, native_cubical_spin_scale_eq_half]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hg : ‖g z j - g w j‖ ≤ error := by
    fin_cases axis <;>
      exact standard_gamma_component_error _ _ _ error
        (fun l => standard_gamma_component_error _ _ _ error h l) j
  rw [form, form, show (c : ℂ) * z j - (s : ℂ) * g z j -
    ((c : ℂ) * w j - (s : ℂ) * g w j) =
      (c : ℂ) * (z j - w j) - (s : ℂ) * (g z j - g w j) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, add_mul]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using add_le_add
    (mul_le_mul_of_nonneg_left (h j) (abs_nonneg c))
    (mul_le_mul_of_nonneg_left hg (abs_nonneg s))

/-- Row-sum bound for each inherited finite spinor map, including its inverse
when the inverse appears in the word. -/
def diracStepErrorFactor : CovariantObservableLorentzStep → ℝ
  | .boost _ η => |Real.cosh (η / 2)| + |Real.sinh (η / 2)|
  | .rotation _ angle => |Real.cos (nativeCubicalSpinScale * angle)| +
      |Real.sin (nativeCubicalSpinScale * angle)|

private theorem dirac_word_component_error (word : CovariantObservableLorentzWord)
    (z w : CubicalCell4) (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖covariantObservableApplyLorentzWord word z j - covariantObservableApplyLorentzWord word w j‖ ≤
      (word.map diracStepErrorFactor).prod * error := by
  induction word generalizing z w error with
  | nil => simpa [covariantObservableApplyLorentzWord] using h j
  | cons step rest ih =>
    simp only [covariantObservableApplyLorentzWord, List.map_cons, List.prod_cons]
    rw [mul_assoc, mul_left_comm (diracStepErrorFactor step)]
    apply ih
    intro l
    cases step with
    | rotation axis angle => exact rotation_component_error axis angle z w error h l
    | boost axis η => exact standard_boost_component_error axis η z w error h l

/-- Prepare the output native phase variables using the inverse readout at the output momentum. -/
def transportedDiracChartData {I : Type*} (a b : PacketChart I .matter)
    (steps : List FrameStep) (data : I → UniformTwoChannelPhase) (i : I) : UniformTwoChannelPhase :=
  let p := (observedMomentum .matter (b.k i)).2
  cubicalPhaseReadoutInverse chi0 (p 0) (p 1) (p 2)
    (covariantObservableApplyLorentzWord steps
      (diracChartSpinor a i (data i)))

/-- Four-component Euclidean size in the first chart's spinor coordinates. -/
def diracSpinorSize (z : CubicalCell4) : ℝ := Real.sqrt (∑ j, ‖z j‖ ^ 2)

private theorem dirac_frame_component_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (j : Fin 4) (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))) :
    let backward := covariantObservableInverseLorentzWord steps
    let moved := transportedDiracChartData a b steps data
    let reference (j : Fin 4) (i : I) := diracChartSpinor a i (data i) j
    let nativeA (j : Fin 4) (i : I) := centeredDiracChartSpinor a i (data i).1 j
    let nativeB (j : Fin 4) (i : I) := covariantObservableApplyLorentzWord backward
      (centeredDiracChartSpinor b i (moved i).1) j
    let amp := (∑ i, diracChartAmplitudeError a i (data i).1) +
      (∑ i, (backward.map diracStepErrorFactor).prod * diracChartAmplitudeError b i (moved i).1)
    let phase (j : Fin 4) :=
      ‖correctedMatterPacket a (reference j) t x -
        correctedMatterPacket b (reference j) t' x'‖ +
      (correctedMatterPacketRemainder a (reference j) t +
        correctedMatterPacketRemainder b (reference j) t')
    ‖chartPacket a (nativeA j) t x - chartPacket b (nativeB j) t' x'‖ ≤ amp + phase j := by
  dsimp only
  let forward := steps
  let backward := covariantObservableInverseLorentzWord forward
  let moved := transportedDiracChartData a b steps data
  have hread (i : I) : diracChartSpinor b i (moved i) =
      covariantObservableApplyLorentzWord forward (diracChartSpinor a i (data i)) := by
    let p := (observedMomentum .matter (b.k i)).2
    exact cubical_phase_readout_right_inverse chi0 (p 0) (p 1) (p 2) (by norm_num [chi0]) _
  have hB (i : I) : diracChartResidual b i (moved i) = 0 := by
    change covariantObservableResidualAt chi0 (momentumState (observedMomentum .matter (b.k i)))
      (diracChartSpinor b i (moved i)) = 0
    rw [hread, hmode, ← frame_spinor_kinematics]
    exact covariant_observable_lorentz_word_preserves_solutions forward chi0
      (momentumState (observedMomentum .matter (a.k i))) _ (hsolve i)
  apply (massive_wave_interference_bound a b _ _ _ t t' x x' hstepA hstepB).trans
  apply add_le_add _ le_rfl
  apply add_le_add
  · exact Finset.sum_le_sum fun i _ =>
      centered_dirac_chart_amplitude_bound a i (data i) hstepA (hsolve i) j
  · apply Finset.sum_le_sum
    intro i _
    have h := dirac_word_component_error backward
      (centeredDiracChartSpinor b i (moved i).1) (diracChartSpinor b i (moved i))
      (diracChartAmplitudeError b i (moved i).1)
      (centered_dirac_chart_amplitude_bound b i (moved i) hstepB (hB i)) j
    rw [hread, covariant_observable_apply_inverse_lorentz_word] at h
    exact h

/-- The signed phase and centered amplitude budget for an entire free spinor packet.
Both end charts follow the C19 centered evolution. The path relates their
reference momenta and spinor coordinates. The bound uses the actual
phase-corrected gap at the supplied observation events. -/
theorem dirac_frame_packet_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))) :
    let backward := covariantObservableInverseLorentzWord steps
    let moved := transportedDiracChartData a b steps data
    let reference (j : Fin 4) (i : I) := diracChartSpinor a i (data i) j
    let nativeA (j : Fin 4) (i : I) := centeredDiracChartSpinor a i (data i).1 j
    let nativeB (j : Fin 4) (i : I) := covariantObservableApplyLorentzWord backward
      (centeredDiracChartSpinor b i (moved i).1) j
    let amp := (∑ i, diracChartAmplitudeError a i (data i).1) +
      (∑ i, (backward.map diracStepErrorFactor).prod * diracChartAmplitudeError b i (moved i).1)
    let phase (j : Fin 4) :=
      ‖correctedMatterPacket a (reference j) t x -
        correctedMatterPacket b (reference j) t' x'‖ +
      (correctedMatterPacketRemainder a (reference j) t +
        correctedMatterPacketRemainder b (reference j) t')
    diracSpinorSize (fun j => chartPacket a (nativeA j) t x - chartPacket b (nativeB j) t' x') ≤
      Real.sqrt (∑ j, (amp + phase j) ^ 2) := by
  dsimp only [diracSpinorSize]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _)
      (dirac_frame_component_bound a b data steps t t' x x' j hstepA hstepB hsolve hmode) 2

/-- Interference comparison for one component of the actual centered Dirac spinor.
The second spinor is inverse-boosted into the first chart before comparing components.
The amplitude budget uses the mode positions and centered differences in the two charts. -/
theorem dirac_axial_packet_interference_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → LeanDirac.UniformTwoChannelPhase)
    (axis : Fin 3) (η t t' : ℝ) (x x' : Fin 3 → ℝ) (j : Fin 4)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      nativeContinuumBoost axis η (observedMomentum .matter (a.k i))) :
    let boosted := boostedDiracChartData a b axis η data
    let reference i := diracChartSpinor a i (data i) j
    let nativeA i := centeredDiracChartSpinor a i (data i).1 j
    let nativeB i := LeanDirac.standardCubicalFiniteBoost axis (-η)
      (centeredDiracChartSpinor b i (boosted i).1) j
    let factor := |Real.cosh ((-η) / 2)| + |Real.sinh ((-η) / 2)|
    let correctedGap :=
      ‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, diracChartAmplitudeError a i (data i).1) +
        (∑ i, factor * diracChartAmplitudeError b i (boosted i).1)) +
      (correctedGap +
        (correctedMatterPacketRemainder a reference t +
          correctedMatterPacketRemainder b reference t')) := by
  have h := dirac_frame_component_bound a b data [.boost axis η] t t' x x' j hstepA hstepB hsolve
    (fun i => by simpa only [List.foldl_cons, List.foldl_nil, FrameStep.apply] using hmode i)
  simpa only [covariantObservableInverseLorentzWord, List.reverse_singleton, List.map_cons,
    List.map_nil, covariantObservableInverseLorentzStep, covariantObservableApplyLorentzWord,
    covariantObservableApplyLorentzStep, List.prod_cons, List.prod_nil, mul_one,
    diracStepErrorFactor, transportedDiracChartData, boostedDiracChartData] using h

/-- Conjugate a positive x boost by the inherited 45-degree rotation.
Only the two end charts have native histories. -/
def faceDiagonalFrame (η : ℝ) : List FrameStep :=
  [.rotation 0 (Real.pi / 4), .boost 2 (-η), .rotation 0 (-(Real.pi / 4))]

/-- The transformed rest four-vector has equal x and y components proportional to its
rest energy, and zero z component. Positive rapidity and positive rest energy
give positive x and y components. -/
theorem face_diagonal_frame_direction (η energy : ℝ) :
    (faceDiagonalFrame η).foldl (fun value step => step.apply value)
      (energy, fun _ => 0) =
      (Real.cosh η * energy,
        ![Real.sqrt 2 / 2 * Real.sinh η * energy,
          Real.sqrt 2 / 2 * Real.sinh η * energy, 0]) := by
  have hc (u : ℝ) : Real.cos (u / 2) ^ 2 - Real.sin (u / 2) ^ 2 = Real.cos u := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linarith [Real.cos_sq_add_sin_sq (u / 2)]
  have hs (u : ℝ) : 2 * Real.cos (u / 2) * Real.sin (u / 2) = Real.sin u := by
    have h := Real.sin_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linear_combination -h
  have hch : Real.cosh (η / 2) ^ 2 + Real.sinh (η / 2) ^ 2 = Real.cosh η := by
    rw [← Real.cosh_two_mul]
    congr 1
    ring
  have hsh : 2 * Real.cosh (η / 2) * Real.sinh (η / 2) = Real.sinh η := by
    have h := Real.sinh_two_mul (η / 2)
    rw [show 2 * (η / 2) = η by ring] at h
    linear_combination -h
  simp [faceDiagonalFrame, FrameStep.apply, nativeContinuumRotation, nativeContinuumBoost,
    covariantObservableFiniteRotationMomentum, covariantObservableFiniteBoostEnergy,
    covariantObservableFiniteBoostMomentum, native_cubical_spin_scale_eq_half,
    one_div, inv_mul_eq_div,
    hc, hs, neg_div, Real.cosh_neg, Real.sinh_neg, hch, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination (Real.sqrt 2 / 2 * energy) * hsh

end

end LeanLorentz
