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

public import LeanPool.C19FreeWaveLorentz.PacketSectorReadouts
public import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # Uniform free-packet comparison on the native momentum band -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate BigOperators
open scoped Topology

theorem branch_frequency_sq_band (branch : PropagatingBranch) (k : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hsmall : 2 * r ≤ 1) (hk : ∀ j, |k j| ≤ r) :
    0 ≤ branchNativeSq branch k ∧ branchNativeSq branch k ≤ 373 := by
  have hr' : r ≤ 1 / 2 := by linarith
  have hcoord (j : Fin 3) : k j ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs (k j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hk j).trans hr') 2
  have hnorm : momentumNormSq k ≤ 3 / 4 := by
    unfold momentumNormSq
    linarith [hcoord 0, hcoord 1, hcoord 2]
  have hpow := pow_le_pow_left₀ hr hr' 4
  have hs := (abs_le.mp (propagating_spatial_error k r hr hk hsmall).2).2
  change LeanDirac.c19TransportSymbol k - 12 * momentumNormSq k ≤ 40 * r ^ 4 at hs
  have hnonneg := LeanDirac.c19_transport_symbol_nonnegative k
  cases branch <;> simp only [branchNativeSq, branchMassSq, chi0] <;> constructor <;> linarith

/-- The chart can be built from its momentum band and step. Its phase
is the nonnegative principal root of the native centered law. -/
def packetChartOnBand {I : Type*} (branch : PropagatingBranch)
    (k : I → LeanDirac.LatticeMomentum) (dt r : ℝ)
    (hdt : 0 < dt) (hstep : dt ≤ 1 / 40)
    (hr : 0 ≤ r) (hsmall : 2 * r ≤ 1) (hk : ∀ i j, |k i j| ≤ r) : PacketChart I branch := by
  let root i := 1 - dt ^ 2 * branchNativeSq branch (k i) / 2
  have hdt2 := pow_le_pow_left₀ hdt.le hstep 2
  have hmax (i : I) : dt ^ 2 * branchNativeSq branch (k i) ≤ 373 / 1600 := by
    calc
      _ ≤ dt ^ 2 * 373 := mul_le_mul_of_nonneg_left
        (branch_frequency_sq_band branch (k i) r hr hsmall (hk i)).2 (sq_nonneg dt)
      _ ≤ _ := by linarith
  have hroot (i : I) : Real.cos 1 ≤ root i ∧ root i ≤ 1 := by
    have hcos := LeanDirac.cosine_phase_error_bound 1 (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hgap : 43 / 48 ≤ 2 * (1 - Real.cos 1) := by
      have h := (abs_le.mp hcos).1
      norm_num at h
      linarith
    have hnonneg := mul_nonneg (sq_nonneg dt)
      (branch_frequency_sq_band branch (k i) r hr hsmall (hk i)).1
    unfold root
    constructor <;> linarith [hmax i]
  refine ⟨k, fun i => Real.arccos (root i), dt, r, hdt, hr, hsmall, hk, ?_, ?_⟩
  · intro i
    refine ⟨Real.arccos_nonneg _, ?_⟩
    simpa only [Real.arccos_cos (by norm_num : (0 : ℝ) ≤ 1) (by linarith [Real.pi_gt_three])] using
      Real.arccos_le_arccos (hroot i).1
  · intro i
    rw [Real.cos_arccos ((Real.neg_one_le_cos _).trans (hroot i).1) (hroot i).2]
    unfold root
    ring

/-- A common per-mode frequency error bound in terms of the time step and momentum radius. -/
def uniformFrequencyBound (dt r : ℝ) : ℝ := Real.sqrt (40 * r ^ 4 + 20300 * dt ^ 2)

theorem uniform_frequency_bound_tendsto_zero :
    Filter.Tendsto (fun p : ℝ × ℝ => uniformFrequencyBound p.1 p.2)
      (𝓝 ((0, 0) : ℝ × ℝ)) (𝓝 0) := by
  have h : Continuous (fun p : ℝ × ℝ => uniformFrequencyBound p.1 p.2) := by
    unfold uniformFrequencyBound
    fun_prop
  simpa [uniformFrequencyBound] using (h.continuousAt (x := ((0, 0) : ℝ × ℝ))).tendsto

/-- On the admitted branch the phase restriction bounds θ by 21 dt.
This makes the time dependence of the chart error explicit. -/
theorem packet_chart_frequency_budget {I : Type*} {branch : PropagatingBranch}
    (chart : PacketChart I branch) (i : I) :
    branchFreqBound chart.dt (chart.theta i) chart.radius ≤
      uniformFrequencyBound chart.dt chart.radius := by
  let θ := chart.theta i
  let dt := chart.dt
  have ht0 : 0 ≤ θ := (chart.lowPhase i).1
  have ht1 : θ ≤ 1 := (chart.lowPhase i).2
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith
  have hfour : θ ^ 4 ≤ θ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hθ2 (sq_nonneg θ)
    nlinarith
  have h := LeanDirac.cosine_phase_error_bound θ (θ / 2) (by positivity)
    (by rw [abs_of_nonneg ht0]; linarith) (by linarith)
  have hθdt : θ ≤ 21 * dt := by
    have hNative := (branch_frequency_sq_band branch (chart.k i) chart.radius
      chart.radiusNonnegative chart.radiusSmall (chart.band i)).2
    have hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch (chart.k i) :=
      chart.phaseLaw i
    rw [hlaw] at h
    have hLower := (abs_le.mp h).1
    have hUpper := mul_le_mul_of_nonneg_left hNative (sq_nonneg dt)
    have hSq : θ ^ 2 ≤ (21 * dt) ^ 2 := by nlinarith [hLower, hUpper, hfour, sq_nonneg dt]
    have hd : 0 < dt := chart.dtPositive
    nlinarith
  have hpow := pow_le_pow_left₀ ht0 hθdt 4
  have hd0 : 0 < dt ^ 2 := sq_pos_of_pos chart.dtPositive
  have hbudget : (5 / 48 : ℝ) * θ ^ 4 / dt ^ 2 ≤ 20300 * dt ^ 2 := by
    apply (div_le_iff₀ hd0).2
    nlinarith [pow_nonneg chart.dtPositive.le 4]
  exact Real.sqrt_le_sqrt (add_le_add le_rfl hbudget)

theorem chart_uniform_budget {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (chart : PacketChart I branch) (a : I → ℂ) (t : ℝ) :
    chartError chart a t ≤ |t| * ((∑ i, ‖a i‖) * uniformFrequencyBound chart.dt chart.radius) := by
  unfold chartError
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (packet_chart_frequency_budget chart i) (norm_nonneg _)

/-- An elementary axial boost or spatial rotation of the continuum reference coordinates. -/
inductive FrameStep where
  | boost (axis : Fin 3) (rapidity : ℝ)
  | rotate (axis : Fin 3) (angle : ℝ)

/-- Apply a reference frame step to the temporal and spatial parts of a four-vector. -/
def FrameStep.apply : FrameStep → FourVector → FourVector
  | .boost axis η => nativeContinuumBoost axis η
  | .rotate axis θ => nativeContinuumRotation axis θ

theorem frame_path_preserves_interval (steps : List FrameStep) (a b : FourVector) :
    intervalPair (steps.foldl (fun v step => step.apply v) a)
      (steps.foldl (fun v step => step.apply v) b) = intervalPair a b := by
  induction steps generalizing a b with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.foldl_cons, ih]
    cases step with
    | boost axis η => exact native_boost_preserves_interval_pair axis η a b
    | rotate axis θ => exact native_rotation_preserves_interval_pair axis θ a b

/-- End charts share the band, and reference momenta and events are
transported together. The component amplitude mismatch remains in the
bound. No intermediate native solution is required for this comparison. -/
theorem free_packet_frame_certificate {I : Type*} [Fintype I] {branch : PropagatingBranch}
    (a b : PacketChart I branch) (nativeA nativeB reference : I → ℂ)
    (t t' : ℝ) (x x' : Fin 3 → ℝ) (steps : List FrameStep)
    (hmode : ∀ i, observedMomentum branch (b.k i) =
      steps.foldl (fun v step => step.apply v) (observedMomentum branch (a.k i)))
    (hevent : observedEvent t' x' =
      steps.foldl (fun v step => step.apply v) (observedEvent t x)) :
    ‖chartPacket a nativeA t x - chartPacket b nativeB t' x'‖ ≤
      ((∑ i, ‖nativeA i - reference i‖) +
        |t| * ((∑ i, ‖reference i‖) * uniformFrequencyBound a.dt a.radius)) +
      ((∑ i, ‖nativeB i - reference i‖) +
        |t'| * ((∑ i, ‖reference i‖) * uniformFrequencyBound b.dt b.radius)) := by
  have hpair (i : I) :
      intervalPair (observedMomentum branch (b.k i)) (observedEvent t' x') =
        intervalPair (observedMomentum branch (a.k i)) (observedEvent t x) := by
    rw [hmode i, hevent, frame_path_preserves_interval]
  exact (matched_packet_readout_bound a b nativeA nativeB reference t t' x x' hpair).trans
    (add_le_add (add_le_add le_rfl (chart_uniform_budget a reference t))
      (add_le_add le_rfl (chart_uniform_budget b reference t')))

/-- The lattice-coordinate axial momentum of a massive rest mode after a reference boost. -/
def axialRestBoostMomentum (η : ℝ) : ℝ :=
  chi0 * Real.sinh η / LeanDirac.c19ContinuumSpeed

theorem axial_rest_boost_on_mass_shell (η : ℝ) :
    nativeContinuumBoost 0 η (observedMomentum .matter (axialMomentum 0)) =
      observedMomentum .matter (axialMomentum (axialRestBoostMomentum η)) := by
  have hc : 0 < LeanDirac.c19ContinuumSpeed := by unfold LeanDirac.c19ContinuumSpeed; positivity
  have hc2 : LeanDirac.c19ContinuumSpeed ^ 2 = 12 := by
    unfold LeanDirac.c19ContinuumSpeed
    exact Real.sq_sqrt (by norm_num)
  have hm : 0 < chi0 := by norm_num [chi0]
  have he0 : Real.sqrt (branchContinuumSq .matter (axialMomentum 0)) = chi0 := by
    simpa [branchContinuumSq, branchMassSq, axialMomentum, momentumNormSq, Matrix.head_cons,
      Matrix.tail_cons] using Real.sqrt_sq hm.le
  have he : Real.sqrt (branchContinuumSq .matter (axialMomentum (axialRestBoostMomentum η))) =
      chi0 * Real.cosh η := by
    apply (Real.sqrt_eq_iff_eq_sq (branch_continuum_nonnegative _ _) (by positivity)).2
    simp [branchContinuumSq, branchMassSq, axialMomentum, momentumNormSq, axialRestBoostMomentum,
      div_pow, hc2]
    linear_combination - (chi0 ^ 2) * Real.cosh_sq_sub_sinh_sq η
  have hC : Real.cosh (η / 2) ^ 2 + Real.sinh (η / 2) ^ 2 = Real.cosh η := by
    rw [← Real.cosh_two_mul, show 2 * (η / 2) = η by ring]
  have hS : 2 * Real.cosh (η / 2) * Real.sinh (η / 2) = Real.sinh η := by
    rw [mul_right_comm, ← Real.sinh_two_mul, show 2 * (η / 2) = η by ring]
  apply Prod.ext
  · simp only [nativeContinuumBoost, observedMomentum, he0, he]
    simp [LeanDirac.covariantObservableFiniteBoostEnergy, axialMomentum, hC, mul_comm]
  · simp only [nativeContinuumBoost, observedMomentum, he0]
    funext j
    fin_cases j <;>
      simp [LeanDirac.covariantObservableFiniteBoostMomentum, axialMomentum, hS,
        axialRestBoostMomentum]
    field_simp

theorem axial_rest_boost_band_iff (η r : ℝ) :
    |axialRestBoostMomentum η| ≤ r ↔
      |Real.sinh η| ≤ LeanDirac.c19ContinuumSpeed * r / chi0 := by
  have hc : 0 < LeanDirac.c19ContinuumSpeed := by unfold LeanDirac.c19ContinuumSpeed; positivity
  have hm : 0 < chi0 := by norm_num [chi0]
  rw [axialRestBoostMomentum, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hm, div_le_iff₀ hc,
    le_div_iff₀ hm]
  rw [mul_comm chi0, mul_comm r]

/-- A matched, nonzero positive-frequency matter mode under an actual
nonzero boost, with independent centered phases for its two charts. -/
theorem nonzero_boosted_matter_charts :
    ∃ (η : ℝ) (a b : PacketChart Unit .matter), η ≠ 0 ∧
      a.k () = axialMomentum 0 ∧ b.k () = axialMomentum (1 / 8) ∧
      observedMomentum .matter (b.k ()) =
        nativeContinuumBoost 0 η (observedMomentum .matter (a.k ())) ∧
      chartPacket a (fun _ => 1) 0 (fun _ => 0) = 1 := by
  let c := LeanDirac.c19ContinuumSpeed
  let η := Real.arsinh (c / (8 * chi0))
  have hc : 0 < c := by unfold c LeanDirac.c19ContinuumSpeed; positivity
  have hm : 0 < chi0 := by norm_num [chi0]
  have hη : η ≠ 0 := by
    intro hz
    have h := Real.sinh_arsinh (c / (8 * chi0))
    change Real.sinh η = _ at h
    rw [hz, Real.sinh_zero] at h
    exact (div_pos hc (by positivity)).ne' h.symm
  have hp : axialRestBoostMomentum η = 1 / 8 := by
    unfold axialRestBoostMomentum η
    rw [Real.sinh_arsinh]
    change chi0 * (c / (8 * chi0)) / c = _
    field_simp
  let a := packetChartOnBand .matter (fun _ : Unit => axialMomentum 0) (1 / 80) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro i j
      fin_cases j <;> norm_num [axialMomentum, Matrix.head_cons, Matrix.tail_cons])
  let b := packetChartOnBand .matter (fun _ : Unit => axialMomentum (1 / 8)) (1 / 80) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro i j
      fin_cases j <;> norm_num [axialMomentum, Matrix.head_cons, Matrix.tail_cons])
  refine ⟨η, a, b, hη, rfl, rfl, ?_, ?_⟩
  · change observedMomentum .matter (axialMomentum (1 / 8)) =
      nativeContinuumBoost 0 η (observedMomentum .matter (axialMomentum 0))
    rw [axial_rest_boost_on_mass_shell, hp]
  · simp [chartPacket, phasePacket, spatialPacketPhase, wavePhase]

end
end LeanLorentz
