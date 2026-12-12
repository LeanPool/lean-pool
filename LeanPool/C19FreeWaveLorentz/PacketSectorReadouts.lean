/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketFrames
public import LeanPool.C19FreeWaveLorentz.PacketReadout
public import LeanPool.C19FreeWaveLorentz.NativePacketEvolution
public import LeanPool.C19FieldSectors.Stage2.FreeDiracSector

/-! # Same-action field readouts used in the packet comparison -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate

/-- The continuous phase reconstruction agrees with the independently
evolved native history on the integer space and time samples. -/
theorem packet_chart_at_native_samples {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (chart : PacketChart I branch) (a : I → ℂ) (n : ℤ) (x : LeanDirac.InfiniteCubicSite) :
    chartPacket chart a ((n : ℝ) * chart.dt) (fun j => (x j : ℝ)) =
      ∑ i, nativeModeHistory (chart.k i) (chart.theta i) (a i) n x := by
  unfold chartPacket phasePacket nativeModeHistory nativePlane
  apply Finset.sum_congr rfl
  intro i _
  have hdt := chart.dtPositive.ne'
  congr 2
  unfold spatialPacketPhase LeanDirac.latticePhase
  field_simp
  ring

theorem packet_chart_synchronous_update {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (chart : PacketChart I branch) (a : I → ℂ) (n : ℤ) (x : LeanDirac.InfiniteCubicSite) :
    chartPacket chart a (((n + 1 : ℤ) : ℝ) * chart.dt) (fun j => ↑(x j)) =
      2 * chartPacket chart a ((n : ℝ) * chart.dt) (fun j => ↑(x j)) -
      chartPacket chart a (((n - 1 : ℤ) : ℝ) * chart.dt) (fun j => ↑(x j)) -
      (chart.dt ^ 2 : ℝ) * nativeBranchOperator branch
        (fun y => chartPacket chart a ((n : ℝ) * chart.dt) (fun j => ↑(y j))) x := by
  simp_rw [packet_chart_at_native_samples]
  exact native_packet_history_step branch chart.k chart.dt chart.theta a n x chart.phaseLaw

/-- The normalized positive-frequency matter reference has a lossless
position and velocity preparation even after applying the pinned spinor
boost. This is a statement about the free phase space. -/
theorem boosted_dirac_reference_preparation (axis : Fin 3) (rapidity : ℝ)
    (k : FourVector) (spinor : LeanDirac.CubicalCell4)
    (hsolve : LeanDirac.covariantSpinorDiracResidual chi0 k.1
      (k.2 0) (k.2 1) (k.2 2) spinor = 0) :
    let k' := nativeContinuumBoost axis rapidity k
    ∃ data : LeanDirac.UniformTwoChannelPhase,
      LeanDirac.cubicalPhaseReadout chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ) (k'.2 2 : ℂ) data =
        LeanDirac.standardCubicalFiniteBoost axis rapidity spinor ∧
      LeanDirac.covariantSpinorDiracResidual chi0 k'.1 (k'.2 0) (k'.2 1) (k'.2 2)
        (LeanDirac.cubicalPhaseReadout chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ) (k'.2 2 : ℂ) data) = 0 := by
  dsimp only
  let k' := nativeContinuumBoost axis rapidity k
  let s := LeanDirac.standardCubicalFiniteBoost axis rapidity spinor
  have hm : (chi0 : ℂ) ≠ 0 := by norm_num [chi0]
  let data := LeanDirac.cubicalPhaseReadoutInverse chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ) (k'.2 2 : ℂ) s
  have hd := LeanDirac.cubical_phase_readout_right_inverse
    chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ) (k'.2 2 : ℂ) hm s
  refine ⟨data, hd, ?_⟩
  change LeanDirac.covariantSpinorDiracResidual chi0 k'.1 (k'.2 0) (k'.2 1) (k'.2 2)
    (LeanDirac.cubicalPhaseReadout chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ) (k'.2 2 : ℂ) data) = 0
  rw [show LeanDirac.cubicalPhaseReadout chi0 (k'.2 0 : ℂ) (k'.2 1 : ℂ)
    (k'.2 2 : ℂ) data = s from hd]
  exact LeanDirac.covariant_observable_finite_boost_preserves_solutions axis rapidity
    chi0 k.1 (k.2 0) (k.2 1) (k.2 2) spinor hsolve

/-- The positive-rest, zero-current witness already derived from the
same action in C19FieldSectors. -/
theorem pinned_dirac_rest_has_density_and_zero_current :
    LeanDirac.uniformPhaseSpaceDensity chi0 (fun _ => 0)
        LeanEinstein.Stage2.FreeDiracSector.rest = 4 ∧
      ∀ axis, LeanDirac.uniformPhaseSpaceCurrent axis chi0 (fun _ => 0)
        LeanEinstein.Stage2.FreeDiracSector.rest = 0 :=
  ⟨LeanEinstein.Stage2.FreeDiracSector.rest_mode.1,
    LeanEinstein.Stage2.FreeDiracSector.rest_mode.2.1⟩

/-- On the free Dirac solution the inverse readout is constrained by the
native time evolution. An inverse readout alone would not establish this
frequency relation for the prepared velocity. -/
theorem dirac_reference_velocity (energy px py pz : ℝ)
    (data : LeanDirac.UniformTwoChannelPhase)
    (h : LeanDirac.covariantSpinorDiracResidual chi0 energy px py pz
      (LeanDirac.cubicalPhaseReadout chi0 px py pz data) = 0) :
    data.2 = fun i => -Complex.I * (energy : ℂ) * data.1 i := by
  let readout := LeanDirac.cubicalPhaseReadout chi0 (px : ℂ) (py : ℂ) (pz : ℂ)
  let z := readout data
  have hm : (chi0 : ℂ) ≠ 0 := by norm_num [chi0]
  change LeanDirac.covariantSpinorDiracResidual chi0 energy px py pz z = 0 at h
  rw [LeanDirac.covariant_spinor_dirac_residual_is_hamiltonian_residual] at h
  have heigen : LeanDirac.cubicalStandardHamiltonian chi0 px py pz z =
      fun j => (energy : ℂ) * z j := by
    funext j
    have hj := congrFun h j
    fin_cases j
    all_goals
      first
      | exact (sub_eq_zero.mp hj).symm
      | exact (sub_eq_zero.mp (neg_eq_zero.mp hj)).symm
  have heq : LeanDirac.uniformTwoChannelKleinGordonVector chi0 px py pz data =
      LeanDirac.uniformTwoChannelScale (-Complex.I * (energy : ℂ)) data := by
    apply LeanDirac.cubical_phase_readout_injective chi0 px py pz hm
    rw [LeanDirac.cubical_phase_readout_intertwines _ _ _ _ hm,
      LeanDirac.cubical_phase_readout_scale]
    change (fun j => -Complex.I * LeanDirac.cubicalStandardHamiltonian chi0 px py pz z j) =
      fun j => (-Complex.I * (energy : ℂ)) * z j
    rw [heigen]
    funext j
    ring
  exact congrArg Prod.fst heq

/-- Applied to the actual centered native matter velocity, the Dirac
component error separates time alignment from the phase-frequency error. -/
theorem dirac_centered_component_error (dt theta energy px py pz : ℝ)
    (u : LeanDirac.UniformCell2) (hdt : dt ≠ 0) (hθ : 0 ≤ theta) (j : Fin 4) :
    ‖LeanDirac.cubicalPhaseReadout chi0 px py pz
          (u, fun i => centeredWaveSlope dt (-theta) * u i) j -
        LeanDirac.cubicalPhaseReadout chi0 px py pz
          (u, fun i => -Complex.I * (energy : ℂ) * u i) j‖ ≤
      (theta ^ 3 / (6 * |dt|) + |theta / dt - energy|) * (‖u 0‖ + ‖u 1‖) / 19 := by
  have hneg : centeredWaveSlope dt (-theta) = -centeredWaveSlope dt theta := by
    simp only [centeredWaveSlope, neg_neg, ← neg_div, neg_sub]
  have hscalar : ‖centeredWaveSlope dt (-theta) - -Complex.I * (energy : ℂ)‖ ≤
      theta ^ 3 / (6 * |dt|) + |theta / dt - energy| := by
    rw [hneg, show - centeredWaveSlope dt theta - -Complex.I * (energy : ℂ) =
      -(centeredWaveSlope dt theta - Complex.I * (energy : ℂ)) by ring, norm_neg]
    have h := dist_triangle (centeredWaveSlope dt theta) (Complex.I * (theta / dt : ℝ))
      (Complex.I * (energy : ℂ))
    simp only [dist_eq_norm] at h
    have hrot : ‖Complex.I * (theta / dt : ℝ) - Complex.I * (energy : ℂ)‖ =
        |theta / dt - energy| := by
      rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    exact h.trans (add_le_add (centered_wave_slope_error dt theta hdt hθ) hrot.le)
  apply (dirac_readout_velocity_bound chi0 px py pz u _ _ j).trans
  simp only [← sub_mul, norm_mul, ← mul_add]
  norm_num [chi0, Complex.norm_real]
  simp only [neg_mul, sub_neg_eq_add] at hscalar
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hscalar (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)

/-- The staggered electric component is the existing negative forward
temporal difference, extended componentwise to a prepared finite packet. -/
def nativeElectricAmplitude (dt theta : ℝ) (a : ℂ) : ℂ := -forwardWaveSlope dt (-theta) * a

theorem electric_readout_error (dt theta : ℝ) (a : ℂ) (hdt : dt ≠ 0) (hθ : |theta| ≤ 1) :
    ‖nativeElectricAmplitude dt theta a - Complex.I * (theta / dt : ℝ) * a‖ ≤
      (theta ^ 2 / |dt|) * ‖a‖ := by
  have h := forward_wave_slope_error dt (-theta) hdt (by simpa using hθ)
  have he : nativeElectricAmplitude dt theta a - Complex.I * (theta / dt : ℝ) * a =
      -((forwardWaveSlope dt (-theta) - Complex.I * ((-theta) / dt : ℝ)) * a) := by
    simp only [nativeElectricAmplitude, neg_div, Complex.ofReal_neg]
    ring
  rw [he, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using h) (norm_nonneg _)

/-- The outgoing face circulation uses the paired forward differences.
This is the coefficient of one component of the discrete curl. -/
def nativeCurlComponent (firstAngle secondAngle : ℝ) (first second : ℂ) : ℂ :=
  forwardWaveSlope 1 firstAngle * first - forwardWaveSlope 1 secondAngle * second

theorem magnetic_readout_error (firstAngle secondAngle : ℝ) (first second : ℂ)
    (hfirst : |firstAngle| ≤ 1) (hsecond : |secondAngle| ≤ 1) :
    ‖nativeCurlComponent firstAngle secondAngle first second -
      (Complex.I * (firstAngle : ℂ) * first - Complex.I * (secondAngle : ℂ) * second)‖ ≤
      firstAngle ^ 2 * ‖first‖ + secondAngle ^ 2 * ‖second‖ := by
  unfold nativeCurlComponent
  have hfirst' := forward_wave_slope_error 1 firstAngle one_ne_zero hfirst
  have hsecond' := forward_wave_slope_error 1 secondAngle one_ne_zero hsecond
  simp only [div_one, abs_one] at hfirst' hsecond'
  rw [show forwardWaveSlope 1 firstAngle * first - forwardWaveSlope 1 secondAngle * second -
       (Complex.I * (firstAngle : ℂ) * first - Complex.I * (secondAngle : ℂ) * second) =
      (forwardWaveSlope 1 firstAngle - Complex.I * (firstAngle : ℂ)) * first -
        (forwardWaveSlope 1 secondAngle - Complex.I * (secondAngle : ℂ)) * second by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right hfirst' (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hsecond' (norm_nonneg _))

/-- The unit time vector in normalized reference coordinates. -/
def timeDirection : FourVector := (1, 0)

/-- The unit reference vector along Cartesian coordinate `j`. -/
def spatialDirection (j : Fin 3) : FourVector :=
  (0, fun i => if i = j then 1 else 0)

/-- The continuum target tensor has the very electric and circulation
components obtained by differentiating a spatial χ amplitude in time
gauge. The √12 factor arises only from the normalized spatial coordinate. -/
theorem maxwell_field_component_bridge (frequency : ℝ) (k a : Fin 3 → ℝ) (i j : Fin 3) :
    let plane : FourVector := (frequency, fun d => LeanDirac.c19ContinuumSpeed * k d)
    let potential : FourVector := (0, a)
    maxwellPairAmplitude plane potential timeDirection (spatialDirection j) =
      -(frequency * a j) ∧
    maxwellPairAmplitude plane potential (spatialDirection i) (spatialDirection j) =
      LeanDirac.c19ContinuumSpeed * (k i * a j - k j * a i) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [maxwellPairAmplitude, intervalPair, timeDirection, spatialDirection] <;> ring

/-- A common readout component, expressed in the respective comparison
frames, has both the amplitude and phase errors from the native histories. -/
theorem matched_packet_readout_bound {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ)
    (hpair : ∀ i, intervalPair (observedMomentum branch (b.k i)) (observedEvent t' x') =
      intervalPair (observedMomentum branch (a.k i)) (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + chartError a reference t) +
        ((∑ i, ‖nativeB i - reference i‖) + chartError b reference t') := by
  let target (chart : PacketChart I branch) (u : ℝ) (y : Fin 3 → ℝ) :=
    phasePacket reference (fun i => spatialPacketPhase (chart.k i) y)
      (fun i => Real.sqrt (branchContinuumSq branch (chart.k i))) u
  have hb (chart : PacketChart I branch) (n : I → ℂ) (u : ℝ) (y : Fin 3 → ℝ) :
      ‖chartPacket chart n u y - target chart u y‖ ≤
        (∑ i, ‖n i - reference i‖) + chartError chart reference u := by
    apply (packet_component_error n reference _ _ _ u).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (branch_frequency_error branch (chart.k i) chart.dt (chart.theta i) chart.radius
        chart.dtPositive (chart.lowPhase i).1 (chart.lowPhase i).2 chart.radiusNonnegative
        (chart.band i) chart.radiusSmall (chart.phaseLaw i)) (norm_nonneg _)
  apply two_frame_packet_bound _ _ (target a t x) (target b t' x') _ _
    (hb a nativeA t x) (hb b nativeB t' x')
  unfold target phasePacket
  simp_rw [← observed_phase_eq branch, hpair]

theorem boosted_packet_readout_bound {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (axis : Fin 3) (rapidity : ℝ)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      nativeContinuumBoost axis rapidity (observedMomentum branch (a.k i)))
    (hevent : observedEvent t' x' = nativeContinuumBoost axis rapidity (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + chartError a reference t) +
        ((∑ i, ‖nativeB i - reference i‖) + chartError b reference t') :=
  matched_packet_readout_bound a b nativeA nativeB reference t t' x x'
    (fun i => by rw [hmode i, hevent, native_boost_preserves_interval_pair])

theorem rotated_packet_readout_bound {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (axis : Fin 3) (angle : ℝ)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      nativeContinuumRotation axis angle (observedMomentum branch (a.k i)))
    (hevent : observedEvent t' x' = nativeContinuumRotation axis angle (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) + chartError a reference t) +
        ((∑ i, ‖nativeB i - reference i‖) + chartError b reference t') :=
  matched_packet_readout_bound a b nativeA nativeB reference t t' x x'
    (fun i => by rw [hmode i, hevent, native_rotation_preserves_interval_pair])

end
end LeanLorentz
