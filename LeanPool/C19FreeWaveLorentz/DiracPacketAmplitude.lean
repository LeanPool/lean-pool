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

public import LeanPool.C19FreeWaveLorentz.MatterPacketInterference
public import LeanPool.LatticeDiracDerivation.GeneratedLorentzTransformations

/-! # Centered Dirac packet amplitudes -/

@[expose] public section

namespace LeanLorentz

noncomputable section

open BigOperators LeanEinstein.V37Substrate

/-- The cubical Dirac readout on phase-space data for a chart mode. -/
def diracChartSpinor {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) : LeanDirac.CubicalCell4 :=
  let p := (observedMomentum .matter (chart.k i)).2
  LeanDirac.cubicalPhaseReadout chi0 (p 0) (p 1) (p 2) data

/-- The Dirac readout of the position mode and its actual centered difference velocity. -/
def centeredDiracChartSpinor {I : Type*} (chart : PacketChart I .matter) (i : I)
    (position : LeanDirac.UniformCell2) : LeanDirac.CubicalCell4 :=
  diracChartSpinor chart i (position, fun j => centeredWaveSlope chart.dt (-chart.theta i) *
    position j)

/-- The continuum Dirac residual in a chart mode's reference four-momentum. -/
def diracChartResidual {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) : LeanDirac.CubicalCell4 :=
  let mode := observedMomentum .matter (chart.k i)
  LeanDirac.covariantSpinorDiracResidual chi0 mode.1 (mode.2 0) (mode.2 1) (mode.2 2)
    (diracChartSpinor chart i data)

/-- Component-amplitude error derived from the native velocity, the signed frequency
certificate and the cubical readout. -/
def diracChartAmplitudeError {I : Type*} (chart : PacketChart I .matter) (i : I)
    (position : LeanDirac.UniformCell2) : ℝ :=
  (chart.theta i ^ 3 / (6 * |chart.dt|) +
    (|matterFrequencyCorrection chart.dt (chart.k i)| +
      matterFrequencyCorrectionError chart.dt (chart.k i))) *
    (‖position 0‖ + ‖position 1‖) / 19

/-- Native and reference amplitudes are compared on the same position mode.
The exact reference velocity follows from the free Dirac residual. -/
theorem centered_dirac_chart_amplitude_bound {I : Type*} (chart : PacketChart I .matter) (i : I)
    (data : LeanDirac.UniformTwoChannelPhase) (hstep : chart.dt ≤ 1 / 40)
    (hsolve : diracChartResidual chart i data = 0) (j : Fin 4) :
    ‖centeredDiracChartSpinor chart i data.1 j - diracChartSpinor chart i data j‖ ≤
      diracChartAmplitudeError chart i data.1 := by
  let mode := observedMomentum .matter (chart.k i)
  let correction := matterFrequencyCorrection chart.dt (chart.k i)
  have hvel := dirac_reference_velocity mode.1 (mode.2 0) (mode.2 1) (mode.2 2) data hsolve
  have heq : diracChartSpinor chart i data =
      diracChartSpinor chart i (data.1, fun l => -Complex.I * (mode.1 : ℂ) * data.1 l) :=
    congrArg (diracChartSpinor chart i) (Prod.ext rfl hvel)
  have hrate : |chart.theta i / chart.dt - mode.1| ≤
      |correction| + matterFrequencyCorrectionError chart.dt (chart.k i) := by
    rw [show chart.theta i / chart.dt - mode.1 =
      correction + (chart.theta i / chart.dt - mode.1 - correction) by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (matter_chart_frequency_correction chart i hstep))
  rw [heq]
  refine (dirac_centered_component_error chart.dt (chart.theta i) mode.1
    (mode.2 0) (mode.2 1) (mode.2 2) data.1 (chart.lowPhase i).1 j).trans ?_
  unfold diracChartAmplitudeError
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl hrate) (by positivity)) (by norm_num)

/-- Each axial cubical generator is a signed unit-modulus coordinate permutation. -/
theorem standard_gamma_component_error (axis : Fin 3)
    (z w : LeanDirac.CubicalCell4) (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖LeanDirac.standardCubicalGamma axis z j - LeanDirac.standardCubicalGamma axis w j‖ ≤
      error := by
  fin_cases axis <;> fin_cases j
  all_goals
    simp only [LeanDirac.standardCubicalGamma, LeanDirac.cubicalStandardAlphaX,
      LeanDirac.cubicalStandardAlphaY, LeanDirac.cubicalStandardAlphaZ, neg_sub_neg,
      ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue]
  all_goals first | exact h _ | rw [norm_sub_rev]; exact h _

/-- A single coordinate of a boosted error is controlled by the two row coefficients
of the native cubical boost. -/
theorem standard_boost_component_error (axis : Fin 3) (η : ℝ)
    (z w : LeanDirac.CubicalCell4) (error : ℝ) (h : ∀ j, ‖z j - w j‖ ≤ error) (j : Fin 4) :
    ‖LeanDirac.standardCubicalFiniteBoost axis η z j -
      LeanDirac.standardCubicalFiniteBoost axis η w j‖ ≤
      (|Real.cosh (η / 2)| + |Real.sinh (η / 2)|) * error := by
  let c : ℂ := Real.cosh (η / 2)
  let s : ℂ := Real.sinh (η / 2)
  let g := LeanDirac.standardCubicalGamma axis
  change ‖c * z j + s * g z j - (c * w j + s * g w j)‖ ≤ _
  rw [show c * z j + s * g z j - (c * w j + s * g w j) =
    c * (z j - w j) + s * (g z j - g w j) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, add_mul]
  have hg := standard_gamma_component_error axis z w error h j
  exact add_le_add
    (by simpa only [c, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left (h j) (norm_nonneg c))
    (by simpa only [s, Complex.norm_real, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hg (norm_nonneg s))

/-- Prepare the second chart by inverse cubical readout of the boosted reference spinor. -/
def boostedDiracChartData {I : Type*} (a b : PacketChart I .matter) (axis : Fin 3) (η : ℝ)
    (data : I → LeanDirac.UniformTwoChannelPhase) (i : I) : LeanDirac.UniformTwoChannelPhase :=
  let p := (observedMomentum .matter (b.k i)).2
  LeanDirac.cubicalPhaseReadoutInverse chi0 (p 0) (p 1) (p 2)
    (LeanDirac.standardCubicalFiniteBoost axis η (diracChartSpinor a i (data i)))

open LeanDirac hiding chi0

/-- The spinor representation of the same path acting on momenta and events. -/
def FrameStep.spinorStep : FrameStep → CovariantObservableLorentzStep
  | .boost axis η => .boost axis η
  | .rotate axis angle => .rotation axis angle

private def momentumState (mode : FourVector) : CovariantObservableMomentumState :=
  ⟨mode.1, mode.2⟩

private theorem frame_spinor_kinematics (steps : List FrameStep) (mode : FourVector) :
    covariantObservableApplyKinematicWord (steps.map FrameStep.spinorStep) (momentumState mode) =
      momentumState (steps.foldl (fun value step => step.apply value) mode) := by
  induction steps generalizing mode with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.map_cons, covariantObservableApplyKinematicWord, List.foldl_cons]
    cases step with
    | boost axis η =>
      exact ih (nativeContinuumBoost axis η mode)
    | rotate axis angle =>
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
    (covariantObservableApplyLorentzWord (steps.map FrameStep.spinorStep)
      (diracChartSpinor a i (data i)))

/-- Four-component Euclidean size in the first chart's spinor coordinates. -/
def diracSpinorSize (z : CubicalCell4) : ℝ := Real.sqrt (∑ j, ‖z j‖ ^ 2)

/-- Component estimate shared by the single boost and arbitrary frame paths. -/
theorem dirac_frame_component_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → UniformTwoChannelPhase)
    (steps : List FrameStep) (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (j : Fin 4) (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum .matter (a.k i))) :
    let backward := covariantObservableInverseLorentzWord (steps.map FrameStep.spinorStep)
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
  let forward := steps.map FrameStep.spinorStep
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

/-- Interference comparison for one component of the actual centered Dirac spinor.
The second spinor is inverse-boosted into the first chart before comparing components.
The amplitude budget uses the mode positions and centered differences in the two charts. -/
theorem dirac_axial_packet_interference_bound_at_events {I : Type*} [Fintype I]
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
    FrameStep.spinorStep, diracStepErrorFactor, transportedDiracChartData,
    boostedDiracChartData] using h

/-- For events transported by the boost, retain the signed mode-sum bound as well. -/
theorem dirac_axial_packet_interference_bound {I : Type*} [Fintype I]
    (a b : PacketChart I .matter) (data : I → LeanDirac.UniformTwoChannelPhase)
    (axis : Fin 3) (η t t' : ℝ) (x x' : Fin 3 → ℝ) (j : Fin 4)
    (hstepA : a.dt ≤ 1 / 40) (hstepB : b.dt ≤ 1 / 40)
    (hsolve : ∀ i, diracChartResidual a i (data i) = 0)
    (hmode : ∀ i, observedMomentum .matter (b.k i) =
      nativeContinuumBoost axis η (observedMomentum .matter (a.k i)))
    (hevent : observedEvent t' x' = nativeContinuumBoost axis η (observedEvent t x)) :
    let boosted := boostedDiracChartData a b axis η data
    let reference i := diracChartSpinor a i (data i) j
    let nativeA i := centeredDiracChartSpinor a i (data i).1 j
    let nativeB i := LeanDirac.standardCubicalFiniteBoost axis (-η)
      (centeredDiracChartSpinor b i (boosted i).1) j
    let factor := |Real.cosh ((-η) / 2)| + |Real.sinh ((-η) / 2)|
    let correctedGap :=
      ‖correctedMatterPacket a reference t x - correctedMatterPacket b reference t' x'‖
    let signedSum := ∑ i, ‖reference i‖ * |t * matterFrequencyCorrection a.dt (a.k i) -
      t' * matterFrequencyCorrection b.dt (b.k i)|
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, diracChartAmplitudeError a i (data i).1) +
        (∑ i, factor * diracChartAmplitudeError b i (boosted i).1)) +
      (min correctedGap signedSum +
        (correctedMatterPacketRemainder a reference t +
          correctedMatterPacketRemainder b reference t')) := by
  have hle := corrected_matter_interference_le_mode_sum a b
    (fun i => diracChartSpinor a i (data i) j) t t' x x' [.boost axis η]
    (fun i => by simpa only [List.foldl_cons, List.foldl_nil, FrameStep.apply] using hmode i)
    (by simpa only [List.foldl_cons, List.foldl_nil, FrameStep.apply] using hevent)
  simpa only [min_eq_left hle] using
    dirac_axial_packet_interference_bound_at_events a b data axis η t t' x x' j
      hstepA hstepB hsolve hmode

end

end LeanLorentz
