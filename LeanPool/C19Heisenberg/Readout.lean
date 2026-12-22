/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Heisenberg.Packets
public import LeanPool.LatticeDiracDerivation.CanonicalSpectralExactChain

/-! # C19 uncertainty · Readout -/

@[expose] public section

noncomputable section

/- Character test of the existing position–stiffness commutator. -/
namespace C19Heisenberg
open LeanDirac
open Complex (I)

/-- Momentum symbol of a plane wave on the chosen axis. -/
def waveMomentum (k : LatticeMomentum) (a : Axis) : ℝ :=
  (∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.sin (c19PhaseAngle k d)) / 12

private theorem even_part (k : LatticeMomentum) (a : Axis) :
    ∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d) = 0 := by
  let g := fun d : Dir => c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d)
  have odd : ∀ d, g (reverseDir d) = - g d := by
    intro d
    have hp : c19PhaseAngle k (c19Reverse d) = -c19PhaseAngle k d := by
      simp [c19PhaseAngle, c19_reverse_coord, Finset.sum_neg_distrib]
    change g (c19Reverse d) = - g d
    simp [g, hp, c19_reverse_coord, c19_reverse_weight]
  have h := reverseDir.sum_comp g
  simp_rw [odd, Finset.sum_neg_distrib] at h
  change ∑ d, g d = 0
  linarith

theorem momentum_character (k : LatticeMomentum) (a : Axis) (z : ℂ) (x : Site) :
    momentum a (fun y => cubicLatticeCharacter k y * z) x =
      (waveMomentum k a : ℂ) * (cubicLatticeCharacter k x * z) := by
  have hr : response a (fun y => cubicLatticeCharacter k y * z) x =
      (((∑ d : Dir, c19Weight d * (c19Coord a d : ℝ) * Real.cos (c19PhaseAngle k d) : ℝ) : ℂ)
        + I * (12 * (waveMomentum k a : ℂ))) * (cubicLatticeCharacter k x * z) := by
    rw [response_formula]
    unfold waveMomentum
    push_cast
    rw [mul_div_cancel₀ _ (by norm_num : (12:ℂ) ≠ 0), Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [cubic_character_neighbor, c19Character, mul_comm I, Complex.exp_mul_I]
    ring
  rw [momentum, hr, even_part]
  simp only [Complex.ofReal_zero, zero_add]
  linear_combination - (waveMomentum k a : ℂ) * (cubicLatticeCharacter k x * z) * Complex.I_sq

/-- Wave vector supported on a single coordinate axis. -/
def along (a : Axis) (t : ℝ) : LatticeMomentum := fun b => if b = a then t else 0

theorem waveMomentum_along (a : Axis) (t : ℝ) : waveMomentum (along a t) a = Real.sin t := by
  unfold waveMomentum
  rw [div_eq_iff (by norm_num : (12:ℝ) ≠ 0), ← weight_sum a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hr := coord_range a d
  have cases : c19Coord a d = -1 ∨ c19Coord a d = 0 ∨ c19Coord a d = 1 := by omega
  rcases cases with h | h | h <;>
    simp [c19PhaseAngle, along, weight, h] <;> ring

theorem finite_spacing_gap (a : Axis) :
    waveMomentum (along a (Real.pi / 2)) a = 1 ∧
    1 < along a (Real.pi / 2) a := by
  rw [waveMomentum_along, Real.sin_pi_div_two]
  rw [show along a (Real.pi / 2) a = Real.pi / 2 by simp [along]]
  exact ⟨rfl, by
    simpa only [Real.sin_pi_div_two] using Real.sin_lt (show 0 < Real.pi / 2 by positivity)⟩

end C19Heisenberg

/- The same observable measured through the transverse action current.
The flux is a phase-charge flux. Its normalization matters. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

/-- Pointwise, before any frequency decomposition, including interference. -/
theorem local_bond_identity (a : Axis) (f : Field) (x : Site) :
    -1 / 2 * ∑ d : Dir, (c19Coord a d : ℝ) *
      uniformNativeOutwardBondCurrent (c19Weight d) (f x) (f (infiniteC19Neighbor x d)) =
    12 * (star (f x) * momentum a f x).re := by
  rw [momentum, response_formula]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [uniformNativeOutwardBondCurrent, uniformScalarPhasePair, Complex.mul_re,
    Complex.mul_im]
  ring

theorem native_flux (k : LatticeMomentum) (a : Axis) (q : UniformCell2) :
    uniformNativePositiveAxisFlux k a q = 12 * waveMomentum k a * uniformCell2Density q := by
  rw [uniform_native_positive_axis_flux_eq_finite_c19, finiteC19PositiveAxisFlux,
    waveMomentum, mul_div_cancel₀ _ (by norm_num : (12:ℝ) ≠ 0)]

theorem current_error (k : LatticeMomentum) (a : Axis) (q : UniformCell2) :
    finiteC19CurrentRemainder k a q =
      12 * (waveMomentum k a - k a) * uniformCell2Density q := by
  have h := native_flux k a q
  rw [uniform_native_positive_axis_flux_eq_finite_c19,
    finite_c19_flux_is_continuum_plus_remainder] at h
  linarith

/-- The same estimate for all three axes. The unit spin is just a witness
to cancel a common factor in an identity valid for arbitrary amplitudes. -/
theorem momentum_error (k : LatticeMomentum) (a : Axis)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ b, |k b| ≤ r) :
    |waveMomentum k a - k a| ≤ 4 / 3 * r ^ 3 := by
  let q : UniformCell2 := fun j => if j = 0 then 1 else 0
  have hq : uniformCell2Density q = 1 := by
    simp [uniformCell2Density, q]
  have h := finite_c19_current_remainder_bound k a q r hr hk
  rw [current_error, hq, mul_one, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 12)] at h
  linarith

theorem scaled_error (k : LatticeMomentum) (a : Axis) (r : ℝ)
    (hr : 0 ≤ r) (hk : ∀ b, |k b| ≤ r) {t : ℝ} (ht : 0 < t) :
    |waveMomentum (fun b => t * k b) a / t - k a| ≤ 4 / 3 * r ^ 3 * t ^ 2 := by
  have h := momentum_error (fun b => t * k b) a (t * r) (by positivity) (by
    intro b
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hk b) ht.le)
  rw [div_sub' ht.ne', abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h.trans_eq (by ring)

theorem momentum_limit (k : LatticeMomentum) (a : Axis) :
    Tendsto (fun t : ℝ => waveMomentum (fun b => t * k b) a / t)
      (𝓝[>] 0) (𝓝 (k a)) := by
  let r := ‖k‖
  have h : Tendsto (fun t : ℝ => 4 / 3 * r ^ 3 * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hi.pow 2).const_mul (4 / 3 * r ^ 3)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.dist_eq]
  exact scaled_error k a r (norm_nonneg _) (fun b => by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm k b) ht

end C19Heisenberg

/- Momentum carried by the free spectral spinor, using the existing
Dirac density, current, and spatial derivative on the same state. -/
namespace C19Heisenberg
open LeanDirac Filter Topology
open Complex (I)

/-- Positive free energy at the native reference mass. -/
def shellEnergy (k : LatticeMomentum) : ℝ :=
  Real.sqrt (chi0 ^ 2 + (c19ContinuumSpeed * k 0) ^ 2 +
    (c19ContinuumSpeed * k 1) ^ 2 + (c19ContinuumSpeed * k 2) ^ 2)

theorem shell_square (k : LatticeMomentum) :
    shellEnergy k ^ 2 = chi0 ^ 2 + (c19ContinuumSpeed * k 0) ^ 2 +
      (c19ContinuumSpeed * k 1) ^ 2 + (c19ContinuumSpeed * k 2) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem shell_pos (k : LatticeMomentum) : 0 < shellEnergy k := by
  unfold shellEnergy chi0
  positivity

/-- Four-component positive-frequency readout of a polarization. -/
def spinor (k : LatticeMomentum) (q : UniformCell2) : CubicalCell4 :=
  canonicalSpectralMomentumReadout chi0 (shellEnergy k) k
    (nativePhaseOfFrequencyAmplitudes (shellEnergy k) q (fun _ => 0))

theorem spinor_readings (k : LatticeMomentum) (q : UniformCell2) (a : Axis) :
    cubicalCell4Density (spinor k q) = shellEnergy k * uniformCell2Density q ∧
    cubicalDiracCurrent a (spinor k q) = 12 * k a * uniformCell2Density q := by
  have he := (shell_pos k).ne'
  have hp : 0 < shellEnergy k + chi0 := add_pos (shell_pos k) (by unfold chi0; norm_num)
  constructor
  · unfold spinor canonicalSpectralMomentumReadout
    rw [canonical_spectral_readout_positive_phase _ _ _ _ _ he]
    exact normalized_positive_frequency_density _ _ _ _ _ hp (shell_square k) q
  · have h : uniformNativePositiveAxisFlux k a q =
        cubicalDiracCurrent a (spinor k q) + finiteC19CurrentRemainder k a q :=
      (canonical_spectral_positive_phase_has_native_density_current
        chi0 (shellEnergy k) k he hp (shell_square k) a q).2
    rw [native_flux, current_error] at h
    linarith

/-- Recover the spatial wave number from current per charge times E/c². -/
theorem dirac_momentum (k : LatticeMomentum) (q : UniformCell2) (a : Axis)
    (hq : 0 < uniformCell2Density q) :
    shellEnergy k * cubicalDiracCurrent a (spinor k q) /
      (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor k q)) = k a := by
  obtain ⟨hd, hj⟩ := spinor_readings k q a
  rw [hd, hj, c19_continuum_speed_square]
  have := shell_pos k
  field_simp

theorem electron_gap (a : Axis) (q : UniformCell2) (hq : 0 < uniformCell2Density q) :
    let k := along a (Real.pi / 2)
    waveMomentum k a < shellEnergy k * cubicalDiracCurrent a (spinor k q) /
      (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor k q)) := by
  dsimp only
  rw [dirac_momentum _ _ _ hq, (finite_spacing_gap a).1]
  exact (finite_spacing_gap a).2

theorem electron_limit (k : LatticeMomentum) (a : Axis) (q : UniformCell2)
    (hq : 0 < uniformCell2Density q) :
    Tendsto (fun t : ℝ =>
      let p : LatticeMomentum := fun b => t * k b
      (waveMomentum p a - shellEnergy p * cubicalDiracCurrent a (spinor p q) /
        (c19ContinuumSpeed ^ 2 * cubicalCell4Density (spinor p q))) / t)
      (𝓝[>] 0) (𝓝 0) := by
  have h := (momentum_limit k a).sub (tendsto_const_nhds (x := k a))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  dsimp only
  rw [dirac_momentum _ _ _ hq, div_sub' ht'.ne']

/-- Directly compare to the three inputs of cubicalStandardHamiltonian.
The same derived speed converts all three lattice wave numbers. -/
theorem hamiltonian_limit (k : LatticeMomentum) (a : Axis) :
    Tendsto (fun t : ℝ =>
      ((c19ContinuumSpeed * (waveMomentum (fun b => t * k b) a / t) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (if a = 0 then uniformContinuumPx k else
        if a = 1 then uniformContinuumPy k else uniformContinuumPz k)) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    ((momentum_limit k a).const_mul c19ContinuumSpeed)
  fin_cases a <;> exact h

variable {M : Type} [Fintype M]

/-- The comparison uses the actual four components in position space.
No identification of squared amplitudes with probabilities is needed. -/
theorem spectral_error (m : ℝ) (E : M → ℝ) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (a : Axis) (x : Site) (j : Fin 4) :
    momentum a (fun y => finiteSpectralDiracField m E k phase y j) x -
      (-I) * finiteSpectralDiracSpatialDerivative a m E k phase x j =
    ∑ i, ((waveMomentum (k i) a - k i a : ℝ) : ℂ) * cubicLatticeCharacter (k i) x *
      canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j := by
  let z := fun i => canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j
  have hm : momentum a (fun y => finiteSpectralDiracField m E k phase y j) x =
      ∑ i, momentum a (fun y => cubicLatticeCharacter (k i) y * z i) x := by
    simp only [momentum, response_formula, finiteSpectralDiracField, finiteFourierSynthesis,
      Finset.mul_sum, Finset.sum_div, z]
    rw [Finset.sum_comm]
  rw [hm, finiteSpectralDiracSpatialDerivative, finiteFourierSpatialDerivative,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [momentum_character, Complex.ofReal_sub]
  dsimp only [z]
  linear_combination (k i a : ℂ) * cubicLatticeCharacter (k i) x *
    canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j * Complex.I_sq

theorem spectral_bound (m : ℝ) (E : M → ℝ) (k : M → LatticeMomentum)
    (phase : M → UniformTwoChannelPhase) (a : Axis) (x : Site) (j : Fin 4)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ i b, |k i b| ≤ r) :
    ‖momentum a (fun y => finiteSpectralDiracField m E k phase y j) x -
      (-I) * finiteSpectralDiracSpatialDerivative a m E k phase x j‖ ≤
    4 / 3 * r ^ 3 * ∑ i, ‖canonicalSpectralMomentumReadout m (E i) (k i) (phase i) j‖ := by
  rw [spectral_error, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu : ‖cubicLatticeCharacter (k i) x‖ = 1 := by
    rw [cubicLatticeCharacter, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (momentum_error (k i) a r hr (hk i)) (norm_nonneg _)


/-- One field and one native history input. Retain the Dirac derivation's
finite-spacing time remainder as well as the spatial measurement error. -/
theorem same_native_state (k : M → LatticeMomentum) (phase : M → UniformTwoChannelPhase)
    (a : Axis) (x : Site) (j : Fin 4)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ i b, |k i b| ≤ r) :
    let E := fun i => shellEnergy (k i)
    let F := finiteSpectralDiracField chi0 E k phase
    let D := fun b => finiteSpectralDiracSpatialDerivative b chi0 E k phase x
    finiteSpectralNativeTimeDerivative chi0 E k phase x j =
      cubicalDiracTimeDerivative chi0 (F x) D j +
        finiteSpectralMappedC19Remainder chi0 E k phase x j ∧
    ‖momentum a (fun y => F y j) x - (-I) * D a j‖ ≤
      4 / 3 * r ^ 3 * ∑ i, ‖canonicalSpectralMomentumReadout chi0 (E i) (k i) (phase i) j‖ := by
  intro E F D
  constructor
  · exact congrFun (finite_spectral_native_c19_obeys_position_dirac_with_remainder
      chi0 E k phase (fun i => (shell_pos (k i)).ne')
      (fun i => (add_pos (shell_pos (k i)) (show 0 < chi0 by unfold chi0; norm_num)).ne')
      (fun i => shell_square (k i)) x) j
  · exact spectral_bound chi0 E k phase a x j r hr hk

end C19Heisenberg

/- Two constant reference phases suffice to identify the readout. -/
namespace C19Heisenberg
open LeanDirac
open Complex (I)

/-- Directed moment of the transverse phase current with bond counting. -/
def flux (a : Axis) (f : Field) (x : Site) : ℝ :=
  -1 / 2 * ∑ d : Dir, (c19Coord a d : ℝ) *
    uniformNativeOutwardBondCurrent (c19Weight d) (f x) (f (infiniteC19Neighbor x d))

/-- Offset invariance and agreement with the normalized local flux. -/
def represents (a : Axis) (P : Field → Field) : Prop :=
  (∀ (f : Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
  ∀ f x, flux a f x = 12 * (star (f x) * P f x).re

theorem represents_momentum (a : Axis) : represents a (momentum a) := by
  refine ⟨fun f c => ?_, local_bond_identity a⟩
  funext x
  simp only [momentum, response_formula, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, first, zero_mul, mul_zero, add_zero]

theorem unique_momentum (a : Axis) (P : Field → Field) :
    represents a P ↔ P = momentum a := by
  refine ⟨fun hp => ?_, fun h => h.symm ▸ represents_momentum a⟩
  funext f x
  have hm := represents_momentum a
  have get (z : ℂ) : (star z * P f x).re = (star z * momentum a f x).re := by
    have h := (hp.2 (fun y => f y + (z - f x)) x).symm.trans
      (hm.2 (fun y => f y + (z - f x)) x)
    rw [hp.1, hm.1, show f x + (z - f x) = z by ring] at h
    linarith
  exact Complex.ext (by simpa using get 1) (by simpa [Complex.mul_re] using get I)


/-- The current conversion is fixed by a single unit phase ramp at the origin.
The test field need not be a normalizable state. -/
theorem unique_gain (a : Axis) (P : Field → Field) (g : ℝ) :
    ((∀ (f : Field) (c : ℂ), P (fun x => f x + c) = P f) ∧
      P (fun x => 1 + I * (x a : ℂ)) 0 = 1 ∧
      ∀ f x, flux a f x = g * (star (f x) * P f x).re) ↔
    g = 12 ∧ P = momentum a := by
  have hr : momentum a (fun x => 1 + I * (x a : ℂ)) 0 = 1 := by
    rw [momentum, response_affine, ite_eq_left rfl]
    linear_combination -Complex.I_sq
  constructor
  · rintro ⟨h, hu, hf⟩
    have he := (hf (fun x => 1 + I * (x a : ℂ)) 0).symm.trans
      ((represents_momentum a).2 _ _)
    rw [hu, hr] at he
    have hg : g = 12 := by simpa using he
    subst g
    exact ⟨rfl, (unique_momentum a P).mp ⟨h, hf⟩⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨(represents_momentum a).1, hr, (represents_momentum a).2⟩

/-- Without reference invariance the current cannot detect an imaginary diagonal. -/
theorem current_ambiguity (a : Axis) :
    ∃ P : Field → Field, P ≠ momentum a ∧
      ∀ f x, flux a f x = 12 * (star (f x) * P f x).re := by
  refine ⟨fun f x => momentum a f x + I * f x, ?_, ?_⟩
  · intro he
    have h := congrFun (congrFun he (fun _ => 1)) 0
    simp [Complex.I_ne_zero] at h
  · intro f x
    rw [(represents_momentum a).2]
    simp [Complex.mul_re, Complex.mul_im]
    ring

end C19Heisenberg
