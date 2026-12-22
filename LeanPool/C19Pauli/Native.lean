/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Pauli.Weights
public import LeanPool.LatticeDiracDerivation.PositiveFrequencyPacketBridge

/-! Spin weights computed before Fourier synthesis from the two native channels.
The charge comparison is global on the periodic lattice. -/

@[expose] public section

noncomputable section
namespace C19Pauli
open LeanDirac C19Heisenberg
open Complex (I)
open scoped ComplexConjugate

/-- Two-channel block of the spin projection for direction u and sign r. -/
def filter2 (u : Direction) (r : ℝ) (q : UniformCell2) : UniformCell2 :=
  fun j => (1/2 : ℂ) * q j + r * block u q j

theorem filter_scale (u : Direction) (r : ℝ) (c : ℂ) (q : UniformCell2) :
    filter2 u r (fun j => c * q j) = fun j => c * filter2 u r q j := by
  funext j
  fin_cases j <;> simp [filter2, block] <;> ring

theorem projected_blocks (u : Direction) (r : ℝ) (z : CubicalCell4) :
    top (projectSpin u r z) = filter2 u r (top z) ∧
    bot (projectSpin u r z) = filter2 u r (bot z) := by
  obtain ⟨ht, hb⟩ := along_blocks u z
  unfold filter2
  rw [← ht, ← hb]
  exact ⟨rfl, rfl⟩

theorem scaled_two_density (c : ℝ) (q : UniformCell2) :
    uniformCell2Density (fun j => c * q j) = c ^ 2 * uniformCell2Density q := by
  simp [uniformCell2Density, Complex.normSq_ofReal, pow_two]
  ring

theorem block_density (z : CubicalCell4) :
    cubicalCell4Density z = uniformCell2Density (top z) + uniformCell2Density (bot z) := by
  simp [top, bot, cubicalCell4Density, uniformCell2Density, Fin.sum_univ_succ]
  ring

/-- No four-component field is needed on this side of the comparison. -/
def nativeWeight (u : Direction) (r m E x y z : ℝ) (q : UniformCell2) : ℝ :=
  positiveFrequencyScale m E ^ 2 * uniformCell2Density (filter2 u r q) +
  positiveFrequencyRatio m E ^ 2 *
    uniformCell2Density (filter2 u r (positivePauliSpatial x y z q))

theorem mode_weight (u : Direction) (r m E x y z : ℝ) (q : UniformCell2) (he : E ≠ 0) :
    cubicalCell4Density (projectSpin u r (canonicalSpectralReadout m E x y z
      (nativePhaseOfFrequencyAmplitudes E q (fun _ => 0)))) =
      nativeWeight u r m E x y z q := by
  rw [canonical_spectral_readout_positive_phase _ _ _ _ _ he, block_density,
    (projected_blocks _ _ _).1, (projected_blocks _ _ _).2]
  have ht : top (normalizedPositiveFrequencyEmbedding m E x y z q) =
      fun j => (positiveFrequencyScale m E : ℂ) * q j := by funext j; fin_cases j <;> rfl
  have hb : bot (normalizedPositiveFrequencyEmbedding m E x y z q) =
      fun j => (positiveFrequencyRatio m E : ℂ) * positivePauliSpatial x y z q j := by
    funext j
    fin_cases j <;> rfl
  rw [ht, hb, filter_scale, filter_scale, scaled_two_density, scaled_two_density]
  rfl

theorem project_linear (u : Direction) (r : ℝ) (c d : ℂ) (z w : CubicalCell4) :
    projectSpin u r (fun j => c*z j + d*w j) =
      fun j => c*projectSpin u r z j + d*projectSpin u r w j := by
  unfold projectSpin
  rw [along_linear]
  funext j
  ring

theorem project_sum_modes {ι : Type} (s : Finset ι) (z : ι → CubicalCell4)
    (a : ι → ℂ) (u : Direction) (r : ℝ) :
    projectSpin u r (fun j => ∑ i ∈ s, a i * z i j) =
      fun j => ∑ i ∈ s, a i * projectSpin u r (z i) j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using project_linear u r 0 0 (fun _ => 0) (fun _ => 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    simpa only [one_mul, ih] using
      project_linear u r (a i) 1 (z i) (fun j => ∑ k ∈ s, a k * z k j)

variable {L : ℕ} [NeZero L]

theorem project_synthesis (A : PeriodicCubicMomentum L → CubicalCell4)
    (u : Direction) (r : ℝ) :
    (fun x => projectSpin u r (periodicCell4Synthesis L A x)) =
      periodicCell4Synthesis L (fun k => projectSpin u r (A k)) := by
  funext x
  exact project_sum_modes Finset.univ A (fun k => periodicQuantizedAddChar L k x) u r

theorem parseval_power (A : PeriodicCubicMomentum L → CubicalCell4) :
    periodicAveragedDiracDensity (periodicCell4Synthesis L A) = power Finset.univ A := by
  have h := periodic_cell4_synthesis_real_pair L A A
  have hs (z : CubicalCell4) : cubicalCell4RealPair z z = cubicalCell4Density z := by
    simpa only [cubicalCell4Inner, Complex.re_sum, Complex.ofReal_re, cubicalCell4RealPair]
      using congrArg Complex.re (inner_self z)
  simp_rw [hs] at h
  exact h

/-- Positive mass-shell energy at the quantized momentum of this mode. -/
def energy (k : PeriodicCubicMomentum L) := shellEnergy (periodicQuantizedMomentum L k)

variable (q : PeriodicCubicMomentum L → UniformCell2)

/-- Positive-frequency Dirac amplitudes obtained from the two transverse channels. -/
def modes (k : PeriodicCubicMomentum L) := spinor (periodicQuantizedMomentum L k) (q k)

/-- Four-component field synthesized over the periodic lattice. -/
def wave := periodicPositiveSpectralPacket L chi0 energy q

/-- Spatial average of the positive-frequency native phase charge. -/
def charge := periodicAveragedNativePositiveCharge L energy q

/-- Integrated projected weight computed directly from the input Fourier amplitudes. -/
def raw (u : Direction) (r : ℝ) : ℝ := ∑ k,
  nativeWeight u r chi0 (energy k)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 0)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 1)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 2) (q k)

theorem native_power : power Finset.univ (modes q) = charge q := by
  rw [← parseval_power]
  exact periodic_integrated_positive_packet_charge_bridge L chi0 energy q
    (fun k => (shell_pos _).ne') (fun k => add_pos (shell_pos _) (by unfold chi0; norm_num))
    (fun k => shell_square _)

theorem native_filter (u : Direction) (r : ℝ) :
    power Finset.univ (fun k => projectSpin u r (modes q k)) = raw q u r := by
  apply Finset.sum_congr rfl
  intro k _
  exact mode_weight u r chi0 (energy k)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 0)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 1)
    (c19ContinuumSpeed * periodicQuantizedMomentum L k 2) (q k) (shell_pos _).ne'

theorem measured_weight (u : Direction) (r : ℝ) :
    periodicAveragedDiracDensity (fun x => projectSpin u r (wave q x)) = raw q u r := by
  change periodicAveragedDiracDensity
    (fun x => projectSpin u r (periodicCell4Synthesis L (modes q) x)) = _
  rw [project_synthesis, parseval_power, native_filter]

theorem charge_pos (hq : ∃ k, q k ≠ 0) : 0 < charge q := by
  obtain ⟨k, hk⟩ := hq
  rw [charge, periodic_positive_native_packet_charge]
  have hp (i : PeriodicCubicMomentum L) : 0 < energy i := shell_pos _
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hp i).le
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  refine ⟨k, Finset.mem_univ _, mul_pos (hp k) ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩

/-- Spin mean computed before synthesis from the difference of the two weights. -/
def nativeMean (u : Direction) := (raw q u 1 - raw q u (-1)) / (2 * charge q)
/-- Spin variance from the two input weights and their total charge. -/
def nativeVar (u : Direction) := raw q u 1 * raw q u (-1) / charge q ^ 2

theorem native_moments (hq : ∃ k, q k ≠ 0) (u : Direction) (hu : u.dot u = 1) :
    raw q u 1 + raw q u (-1) = charge q ∧
    nativeMean q u = mean Finset.univ (modes q) u ∧
    nativeVar q u = varSpin Finset.univ (modes q) u := by
  have hp := charge_pos q hq
  have hw := spin_weights Finset.univ (modes q) (by rwa [native_power]) u hu
  simp only [fraction, native_filter, native_power] at hw
  obtain ⟨hs, hm, hv⟩ := hw
  rw [← add_div, div_eq_iff hp.ne', one_mul] at hs
  refine ⟨hs, ?_, ?_⟩
  · rw [nativeMean, ← hm]
    ring
  · rw [nativeVar, ← hv]
    ring

theorem axis_unit (a : Axis) : (axisDir a).dot (axisDir a) = 1 := by
  fin_cases a <;> norm_num [Direction.dot, axisDir]

theorem native_variance_sum (hq : ∃ k, q k ≠ 0) :
    1/2 ≤ nativeVar q (axisDir 0) + nativeVar q (axisDir 1) + nativeVar q (axisDir 2) := by
  simp only [(native_moments q hq _ (axis_unit 0)).2.2, (native_moments q hq _ (axis_unit 1)).2.2,
    (native_moments q hq _ (axis_unit 2)).2.2]
  exact total_bound Finset.univ (modes q) (by rw [native_power]; exact charge_pos q hq)

end C19Pauli
