/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.RadialResidual
public import LeanPool.C19RydbergBinding.RadialLaunchNorm
public import LeanPool.C19RydbergBinding.RadialTailCutoff
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # Convergence of the two live binding frequencies -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein Filter
open scoped Topology ComplexConjugate BigOperators
noncomputable section

/-- Two prepared matter layers of a full radial packet with zero transverse regulator. -/
def fullRadialLaunch {s : ℝ} (bg : PacketSource s) (k b : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1 / 2) : Packet × Packet :=
  let u := fullRadialSample s k b bg.strength.1 hk (by linarith)
  let z := V2.harmonicPhaseStep (1 / 19) (trialRate k s)
  ((u, 0), ((conj (coreCarrier s) * z) • u, 0))

private theorem radial_trial_rate_band (s k : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (fine : k * s ≤ 1 / 2) : trialRate k s ∈ Set.Icc (324 : ℝ) 363 := by
  have h := pow_le_pow_left₀ (mul_nonneg hk.le hs) fine 2
  unfold trialRate
  exact ⟨by nlinarith only [h], by nlinarith only [sq_nonneg (k * s)]⟩

private theorem radial_trial_carrier_unit (s k : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (fine : k * s ≤ 1 / 2) :
    Complex.normSq (V2.harmonicPhaseStep (1 / 19) (trialRate k s)) = 1 := by
  have band := radial_trial_rate_band s k hs hk fine
  have stable : 0 ≤ V2.centeredPhaseRateSq (1 / 19) (trialRate k s) := by
    apply mul_nonneg (by linarith [band.1])
    norm_num
    linarith [band.2]
  exact (V2.harmonic_phase_step_laws _ _ stable).1

private theorem phase_norm_one (z : ℂ) (h : Complex.normSq z = 1) : ‖z‖ = 1 := by
  rw [Complex.normSq_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h.trans (one_pow 2).symm)

theorem full_radial_launch_phase_bounds {s : ℝ} (bg : PacketSource s) (k : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1 / 2) :
    let z := V2.harmonicPhaseStep (1 / 19) (trialRate k s)
    ‖conj (coreCarrier s) * z‖ = 1 ∧
      ‖conj (coreCarrier s) * z - 1‖ ≤ |trialRate k s - matterRate s 0| := by
  let p := coreCarrier s
  let z := V2.harmonicPhaseStep (1 / 19) (trialRate k s)
  have punit : Complex.normSq p = 1 := (V2.harmonic_phase_step_laws _ _ (bg.phase 0)).1
  have zunit : Complex.normSq z = 1 := radial_trial_carrier_unit s k bg.strength.1.le hk fine
  change ‖conj p * z‖ = 1 ∧ ‖conj p * z - 1‖ ≤ _
  constructor
  · rw [norm_mul, Complex.norm_conj, phase_norm_one p punit, phase_norm_one z zunit, mul_one]
  · have inverse : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, punit, Complex.ofReal_one]
    rw [show conj p * z - 1 = conj p * (z - p) by rw [mul_sub, inverse], norm_mul,
      Complex.norm_conj,
      phase_norm_one p punit, one_mul]
    have h := centered_carrier_sub_normSq (trialRate k s) (matterRate s 0)
      (radial_trial_rate_band s k bg.strength.1.le hk fine) (packet_rate_interval bg 0)
    change Complex.normSq (z - p) ≤ _ at h
    rw [Complex.normSq_eq_norm_sq, ← sq_abs (trialRate k s - matterRate s 0)] at h
    exact le_of_sq_le_sq h (abs_nonneg _)

/-- Both native fields are kept live. The actual radial launches
obey an O(s) energy bound throughout the binding window for all
sufficiently fine members of the chosen source sequence. -/
theorem full_radial_binding_energy (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (fine : ∀ n, k * s n ≤ 1 / 2)
    (W : ℝ) (hW : 0 ≤ W) :
    ∃ U ≥ 0, ∀ᶠ n in atTop, ∀ N : ℕ, (N : ℝ) * (s n) ^ 2 ≤ W →
      let x := fullRadialLaunch (bg n) k b mode.1 (fine n)
      packetEnergy (bg n) N (livePacket (bg n) x.1 x.2 N) (livePacket (bg n) x.1 x.2 (N + 1)) ≤ U
        * s n := by
  let M := Real.sqrt ((1248 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2) / k ^ 3)
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  obtain ⟨D, hD, detune⟩ := radial_trial_uniform_detuning k
  let E := D ^ 2 * M ^ 2 + (1 + D * M) * M / 361
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨ε, hε, U, hU, flow⟩ := native_launch_energy_on_binding_window E W hE hW
  have residual := full_native_scalar_residual_limit s bg mesh k b mode fine (fun _ => 0)
  refine ⟨U, hU, ?_⟩
  filter_upwards [mesh.eventually_lt_const hε,
    residual.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n small spatial N window
  let u := fullRadialSample (s n) k b (bg n).strength.1 mode.1 (by linarith [fine n])
  let q := trialRate k (s n)
  let phase := conj (coreCarrier (s n)) * V2.harmonicPhaseStep (1 / 19) q
  have hs := (bg n).strength.1
  have bound : ‖scalarTrialDefect (bg n) 0 u q‖ ≤ 1 * s n := by
    change ‖scalarTrialDefect (bg n) 0 u q‖ / (s n) ^ 2 < 1 at spatial
    have r := (div_lt_iff₀ (sq_pos_of_pos hs)).1 spatial
    calc
      ‖scalarTrialDefect (bg n) 0 u q‖ ≤ 1 * (s n) ^ 2 := r.le
      _ ≤ 1 * s n := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr (bg n).strength.2)]
  have mass : ‖u‖ ≤ M := Real.le_sqrt_of_sq_le
    (full_radial_sample_uniform_upper (s n) k b hs mode.1 (by linarith [fine n]))
  have ⟨unit, close⟩ := full_radial_launch_phase_bounds (bg n) k mode.1 (fine n)
  have det := detune (s n) (bg n) 0
  have launch := radial_prepared_launch_energy (bg n) u q phase M D 1 hM hD zero_le_one
    unit (close.trans det) mass det bound
  exact flow (s n) ⟨hs, small⟩ (bg n) (u, 0) (phase • u, 0) N window launch

theorem full_radial_trial_bond_bounds {s : ℝ} (bg : PacketSource s) (k b : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1) (n : ℕ) (D M : ℝ) (hD : 0 ≤ D)
    (detune : ∀ i, |trialRate k s - matterRate s i| ≤ D * s)
    (mass : ‖fullRadialSample s k b bg.strength.1 hk fine‖ ≤ M)
    (spatial : ‖scalarTrialDefect bg n (fullRadialSample s k b bg.strength.1 hk fine)
      (trialRate k s)‖ ≤ s ^ 2) :
    let u := fullRadialSample s k b bg.strength.1 hk fine
    ‖trialBondPart bg n u‖ ≤ (1 + D * M) * s ∧ ‖trialBondPart bg n u 0‖ ≤ (1 + D) * s ^ 2 := by
  let u := fullRadialSample s k b bg.strength.1 hk fine
  let e := scalarTrialDefect bg n u (trialRate k s)
  let f : Native.Profile := fun i => ((trialRate k s - matterRate s i : ℝ) : ℂ)
  have hs := bg.strength.1.le
  have hf (i : CubicSite) : Complex.normSq (f i) ≤ (D * s) ^ 2 := by
    rw [show f i = ((trialRate k s - matterRate s i : ℝ) : ℂ) by rfl, Complex.normSq_ofReal,
      ← pow_two, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (detune i) _
  let bounded : BoundedField f := ⟨(D * s) ^ 2, sq_nonneg _, hf⟩
  have row : trialBondPart bg n u = e + multiply f bounded u := by
    ext i
    rw [FunLike.coe_add, Pi.add_apply, multiply_apply]
    exact trial_bond_from_scalar_defect bg n u (trialRate k s) i
  have small : s ^ 2 ≤ s := by nlinarith only [mul_nonneg hs (sub_nonneg.mpr bg.strength.2)]
  change ‖trialBondPart bg n u‖ ≤ _ ∧ ‖trialBondPart bg n u 0‖ ≤ _
  constructor
  · rw [row]
    exact ((norm_add_le _ _).trans (add_le_add (spatial.trans small)
      ((multiply_norm_bound f bounded u (D * s) (mul_nonneg hD hs) hf).trans
        (mul_le_mul_of_nonneg_left mass (mul_nonneg hD hs))))).trans_eq (by ring)
  · rw [trial_bond_from_scalar_defect bg n u (trialRate k s) 0]
    have norm0 : ‖u 0‖ = s * Real.sqrt s := by
      change ‖radialSampleValue s k b 0‖ = _
      have radius : latticeRadius (0 : CubicSite) = 0 := by
        have zeroCoordinates : (fun j : Fin 3 => ((0 : CubicSite) j : ℝ)) = 0 := by
          funext j
          simp
        unfold latticeRadius
        rw [zeroCoordinates]
        simp
      rw [radialSampleValue, radialShape, radius, Complex.norm_real, Real.norm_eq_abs]
      simp [abs_of_nonneg hs]
    have root : Real.sqrt s ≤ 1 := by
      simpa using Real.sqrt_le_sqrt bg.strength.2
    have product : ‖f 0 * u 0‖ ≤ D * s * s := by
      rw [norm_mul, norm0]
      have fNorm : ‖f 0‖ ≤ D * s := by
        change ‖((trialRate k s - matterRate s 0 : ℝ) : ℂ)‖ ≤ D * s
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact detune 0
      exact (mul_le_mul fNorm (mul_le_of_le_one_right hs root)
        (mul_nonneg hs (Real.sqrt_nonneg _)) (mul_nonneg hD hs))
    exact ((norm_add_le _ _).trans (add_le_add
      ((lp.norm_apply_le_norm (by norm_num) e 0).trans spatial) product)).trans_eq (by ring)

private theorem radial_carrier_channel_gap (s k : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (fine : k * s ≤ 1 / 2) :
    1 ≤ ‖V2.harmonicPhaseStep (1 / 19) (trialRate k s) -
      conj (V2.harmonicPhaseStep (1 / 19) (trialRate k s))‖ := by
  let q := trialRate k s
  let z := V2.harmonicPhaseStep (1 / 19) q
  have band : q ∈ Set.Icc (324 : ℝ) 363 := radial_trial_rate_band s k hs hk fine
  have fac : 1 / 2 ≤ 1 - (1 / 19 : ℝ) ^ 2 * q / 4 := by norm_num; linarith [band.2]
  have rate : (19 / 2 : ℝ) ^ 2 ≤ V2.centeredPhaseRateSq (1 / 19) q := by
    unfold V2.centeredPhaseRateSq
    have h := mul_le_mul band.1 fac (by norm_num) (by linarith [band.1] : 0 ≤ q)
    linarith only [h]
  have root := Real.le_sqrt_of_sq_le rate
  have im : 1 / 2 ≤ z.im := by
    change 1 / 2 ≤ (1 / 19 : ℝ) * Real.sqrt (V2.centeredPhaseRateSq (1 / 19) q)
    linarith only [root]
  have h := Complex.abs_im_le_norm (z - conj z)
  rw [Complex.sub_im, Complex.conj_im] at h
  exact (show 1 ≤ |z.im - -z.im| from (show 1 ≤ z.im - -z.im by linarith).trans
    (le_abs_self _)).trans h

/-- Overlap between the full radial trial and the evolving live matter component. -/
def fullRadialOverlap {s : ℝ} (bg : PacketSource s) (k b : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1 / 2) : ℕ → ℂ :=
  let x := fullRadialLaunch bg k b hk fine
  nativeTrialOverlap bg x.1 x.2 x.1.1

/-- Ratio of final and initial demodulated overlaps at the trial carrier. -/
def fullRadialComparison {s : ℝ} (bg : PacketSource s) (k b : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1 / 2) (N : ℕ) : ℂ :=
  let z := V2.harmonicPhaseStep (1 / 19) (trialRate k s)
  let overlap := fullRadialOverlap bg k b hk fine
  BindingReadout.demodulatedChannel z overlap N / BindingReadout.demodulatedChannel z overlap 0

/-- The normalized overlap is computed by evolving both transverse components
with the exact two-field tangent. The tested live χ force vanishes on the
binding scale, including the contribution from the source cube. -/
theorem full_radial_live_overlap_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (fine : ∀ n, k * s n ≤ 1 / 2)
    (N : ℕ → ℕ) (W : ℝ) (hW : 0 ≤ W) (window : ∀ᶠ n in atTop, (N n : ℝ) * (s n) ^ 2 ≤ W) :
    Tendsto (fun n => fullRadialComparison (bg n) k b mode.1 (fine n) (N n)) atTop (𝓝 1) := by
  let u n := fullRadialSample (s n) k b (bg n).strength.1 mode.1 (by linarith [fine n])
  let rate n := trialRate k (s n)
  let z n := V2.harmonicPhaseStep (1 / 19) (rate n)
  let returns n := fullRadialOverlap (bg n) k b mode.1 (fine n)
  let residual n := ‖scalarTrialDefect (bg n) 0 (u n) (rate n)‖ / (s n) ^ 2
  have rlim : Tendsto residual atTop (𝓝 0) :=
    full_native_scalar_residual_limit s bg mesh k b mode fine (fun _ => 0)
  obtain ⟨U, hU, energy⟩ := full_radial_binding_energy s bg mesh k b mode fine W hW
  obtain ⟨δ, hδ, c, hc, massLower⟩ := full_radial_sample_uniform_lower k b mode.1
  obtain ⟨D, hD, detune⟩ := radial_trial_uniform_detuning k
  let M := Real.sqrt ((1248 * Real.exp (1 / 2) * (radialEnvelope k b) ^ 2) / k ^ 3)
  let A := 1 + D * M
  let B := 1 + D
  have hA : 0 ≤ A := by dsimp [A, M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := A * Real.sqrt ((15000 * (3 * 38 ^ 5 / (324 * 19 ^ 8))*
    (∑' i : CubicSite, (1 + latticeRadius i) * c19SliceKernel i ^ 5)) * U) +
    B * Real.sqrt ((15000 * populationEnvelope 0 / 324) * U)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let error n := (residual n * Real.sqrt (15000 * U) + C * Real.sqrt (s n)) / 361
  have rootlim : Tendsto (fun n => Real.sqrt (s n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp mesh
  have elim : Tendsto error atTop (𝓝 0) := by
    simpa [error] using (((rlim.mul_const (Real.sqrt (15000 * U))).add
      (rootlim.const_mul C)).div_const 361)
  change Tendsto (fun n => BindingReadout.demodulatedChannel (z n) (returns n) (N n) /
    BindingReadout.demodulatedChannel (z n) (returns n) 0) atTop (𝓝 1)
  apply BindingReadout.projected_channel_overlap_eventually s error returns z N W c elim hW hc
  filter_upwards [energy, window, mesh.eventually_lt_const (show 0 < δ / 2 by positivity),
    rlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n flow horizon small rsmall
  have hs := (bg n).strength.1
  refine ⟨by dsimp [error, residual]; positivity,
    radial_trial_carrier_unit (s n) k hs.le mode.1 (fine n), ?_, horizon, ?_⟩
  · change c ≤ ‖BindingReadout.demodulatedChannel (z n)
      (nativeTrialOverlap (bg n) (u n, 0) ((conj (coreCarrier (s n)) * z n) • u n, 0) (u n)) 0‖
    rw [native_prepared_channel_norm]
    have gap := radial_carrier_channel_gap (s n) k hs.le mode.1 (fine n)
    have mulGap := mul_le_mul_of_nonneg_right gap (sq_nonneg ‖u n‖)
    rw [one_mul] at mulGap
    exact (massLower (s n) hs (by linarith [fine n]) small.le).trans mulGap
  · intro j hj
    let x := fullRadialLaunch (bg n) k b mode.1 (fine n)
    let now := livePacket (bg n) x.1 x.2 j
    let next := livePacket (bg n) x.1 x.2 (j + 1)
    have within : (j : ℝ) * (s n) ^ 2 ≤ W :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (sq_nonneg _)).trans horizon
    have localEnergy : packetEnergy (bg n) j now next ≤ U * s n := flow j within
    have matchLayer : scalarTrialDefect (bg n) (j + 1) (u n) (rate n) =
        scalarTrialDefect (bg n) 0 (u n) (rate n) := by
      apply lp.ext
      funext i
      dsimp only [u, rate]
      rw [full_radial_scalar_residual_apply, full_radial_scalar_residual_apply]
    have residualEq : ‖scalarTrialDefect (bg n) (j + 1) (u n) (rate n)‖ = (s n) ^ 2 * residual n
      := by
      rw [matchLayer]
      dsimp only [residual]
      field_simp [hs.ne']
    have spatial : ‖scalarTrialDefect (bg n) (j + 1) (u n) (rate n)‖ ≤ (s n) ^ 2 := by
      rw [residualEq]
      exact mul_le_of_le_one_right (sq_nonneg _) rsmall.le
    have mass : ‖u n‖ ≤ M := Real.le_sqrt_of_sq_le
      (full_radial_sample_uniform_upper (s n) k b hs mode.1 (by linarith [fine n]))
    obtain ⟨row, core⟩ := full_radial_trial_bond_bounds (bg n) k b mode.1
      (by linarith [fine n]) (j + 1) D M hD (detune (s n) (bg n)) mass spatial
    have feedback : ‖inner ℂ (packetResponse (bg n) (j + 1) (u n, 0)).2 next.2‖ ≤
        C * (s n) ^ 2 * Real.sqrt (s n) :=
      live_regulator_pairing_on_binding_scale (bg n) j now next (u n) U A B hU hA hB
        localEnergy row core
    change ‖BindingReadout.projectedDefect (z n) (nativeTrialOverlap (bg n) x.1 x.2 (u n)) j‖ ≤ _
    rw [native_trial_overlap_defect_norm]
    have force := (native_binding_force_bound (bg n) j now next (u n) (rate n) U localEnergy).trans
      (add_le_add_right feedback _)
    rw [residualEq] at force
    exact (div_le_div_of_nonneg_right force (show 0 ≤ (361 : ℝ) by norm_num)).trans_eq
      (by dsimp [error]; ring)

/-- Binding-scaled native frequency estimated from the live phase readout. -/
def fullRadialLiveFrequency {s : ℝ} (bg : PacketSource s) (k b : ℝ)
    (hk : 0 < k) (fine : k * s ≤ 1 / 2) (N : ℕ) : ℝ :=
  (BindingReadout.angle 361 - BindingReadout.angle (trialRate k s)) / s ^ 2 -
    Complex.arg (fullRadialComparison bg k b hk fine N) / ((N : ℝ) * s ^ 2)

/-- Both radial modes use this same native live frequency readout. Its limit
is derived mode by mode, with no ratio supplied to the evolution or readout. -/
theorem full_radial_live_frequency_limit (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (k b : ℝ)
    (mode : Radial.Admissible 12 (38 / (4 * Real.pi)) k b) (fine : ∀ n, k * s n ≤ 1 / 2)
    (N : ℕ → ℕ) (W T : ℝ) (hW : 0 ≤ W) (hT : 0 < T)
    (window : ∀ᶠ n in atTop, (N n : ℝ) * (s n) ^ 2 ≤ W)
    (elapsed : Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T)) :
    Tendsto (fun n => fullRadialLiveFrequency (bg n) k b mode.1 (fine n) (N n))
      atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k ^ 2))) := by
  apply BindingReadout.live_binding_limit s (fun n => trialRate k (s n))
    (fun n => fullRadialComparison (bg n) k b mode.1 (fine n) (N n))
    (fun n => (N n : ℝ) * (s n) ^ 2) (12 * k ^ 2) T hT mesh (fun n => (bg n).strength.1)
    _ _
    (full_radial_live_overlap_limit s bg mesh k b mode fine N W hW window) elapsed
  · exact Eventually.of_forall fun n => sub_lt_self _
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos mode.1)) (sq_pos_of_pos (bg n).strength.1))
  · refine tendsto_const_nhds.congr (fun n => ?_)
    unfold trialRate
    field_simp [(bg n).strength.1.ne']
    ring

/-- The two distinct radial launches converge on one common point-source
history and one common binding-time schedule. Both limiting coefficients
are calculated before the test of their ratio. -/
theorem two_full_radial_live_frequencies (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n))
    (mesh : Tendsto s atTop (𝓝 0)) (N : ℕ → ℕ) (W T : ℝ) (hW : 0 ≤ W) (hT : 0 < T)
    (window : ∀ᶠ n in atTop, (N n : ℝ) * (s n) ^ 2 ≤ W)
    (elapsed : Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T)) :
    ∃ k₀ k₁ b : ℝ, ∃ (m₀ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0)
        (m₁ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b)
        (fine₀ : ∀ n, k₀ * s n ≤ 1 / 2) (fine₁ : ∀ n, k₁ * s n ≤ 1 / 2),
      k₁ < k₀ ∧ k₀ = 2 * k₁ ∧
      Tendsto (fun n => fullRadialLiveFrequency (bg n) k₀ 0 m₀.1 (fine₀ n) (N n))
        atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))) ∧
      Tendsto (fun n => fullRadialLiveFrequency (bg n) k₁ b m₁.1 (fine₁ n) (N n))
        atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2))) := by
  obtain ⟨k₀, k₁, b, m₀, m₁, order, _, _, spacing⟩ :=
    Radial.two_bound_reference_modes 12 (38 / (4 * Real.pi)) (by norm_num) (by positivity)
  have scalar := ((Radial.eigenmode_iff 12 (38 / (4 * Real.pi)) k₀ 0).1 m₀.2.1).1
  have g : 38 / (4 * Real.pi) ≤ 12 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.pi_gt_three]
  have cap : k₀ ≤ 1 / 2 := by linarith only [scalar, g]
  have fine₀ (n : ℕ) : k₀ * s n ≤ 1 / 2 :=
    (mul_le_of_le_one_right m₀.1.le (bg n).strength.2).trans cap
  have fine₁ (n : ℕ) : k₁ * s n ≤ 1 / 2 :=
    (mul_le_of_le_one_right m₁.1.le (bg n).strength.2).trans (order.le.trans cap)
  exact ⟨k₀, k₁, b, m₀, m₁, fine₀, fine₁, order, spacing,
    full_radial_live_frequency_limit s bg mesh k₀ 0 m₀ fine₀ N W T hW hT window elapsed,
    full_radial_live_frequency_limit s bg mesh k₁ b m₁ fine₁ N W T hW hT window elapsed⟩

/-- Reading at the last native step within the chosen binding interval
satisfies the refinement schedule used by both frequency limits. -/
theorem radial_binding_schedule (s : ℕ → ℝ) (positive : ∀ n, 0 < s n)
    (mesh : Tendsto s atTop (𝓝 0)) (T : ℝ) (hT : 0 < T) :
    let N := fun n => ⌊T / (s n) ^ 2⌋₊
    (∀ n, (N n : ℝ) * (s n) ^ 2 ≤ T) ∧
      Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T) := by
  let N (n : ℕ) := ⌊T / (s n) ^ 2⌋₊
  have within (n : ℕ) : (N n : ℝ) * (s n) ^ 2 ≤ T := by
    apply (le_div_iff₀ (sq_pos_of_pos (positive n))).1
    exact Nat.floor_le (div_nonneg hT.le (sq_nonneg _))
  refine ⟨within, ?_⟩
  have close (n : ℕ) : T - (s n) ^ 2 ≤ (N n : ℝ) * (s n) ^ 2 := by
    have h := (div_lt_iff₀ (sq_pos_of_pos (positive n))).1 (Nat.lt_floor_add_one (T / (s n) ^ 2))
    change T < ((N n : ℝ) + 1) * (s n) ^ 2 at h
    nlinarith only [h]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub (mesh.pow 2)) tendsto_const_nhds close within

/-- Held-out comparison. The ratio is evaluated after proving the two
individual frequency limits, using only the radial coefficient relation. -/
theorem live_frequency_ratio_check (f₀ f₁ : ℕ → ℝ) (k₀ k₁ : ℝ)
    (hk₁ : 0 < k₁) (spacing : k₀ = 2 * k₁)
    (lower : Tendsto f₀ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))))
    (upper : Tendsto f₁ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2)))) :
    Tendsto (fun n => f₁ n / f₀ n) atTop (𝓝 (1 / 4)) := by
  let a : ℝ := (1 / (361 * Real.sqrt 3)) * 12
  have ha : 0 < a := by dsimp [a]; positivity
  have h₀ : 0 < k₀ := by linarith
  have l₀ : Tendsto f₀ atTop (𝓝 (a * k₀ ^ 2)) := by simpa only [a, mul_assoc] using lower
  have l₁ : Tendsto f₁ atTop (𝓝 (a * k₁ ^ 2)) := by simpa only [a, mul_assoc] using upper
  have limit := l₁.div l₀ (mul_pos ha (sq_pos_of_pos h₀)).ne'
  rw [Radial.reference_binding_ratio a k₀ k₁ ha hk₁ spacing] at limit
  exact limit

/-- The shared source and common schedule exist for every positive
binding-time duration. Both limits and the held-out comparison are for
the same pair of live readouts along this refinement. -/
theorem quiet_point_source_live_binding (T : ℝ) (hT : 0 < T) :
    ∃ (s : ℕ → ℝ) (bg : ∀ n, PacketSource (s n)) (N : ℕ → ℕ) (k₀ k₁ b : ℝ)
      (m₀ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₀ 0)
      (m₁ : Radial.Admissible 12 (38 / (4 * Real.pi)) k₁ b)
      (fine₀ : ∀ n, k₀ * s n ≤ 1 / 2) (fine₁ : ∀ n, k₁ * s n ≤ 1 / 2),
      let f₀ := fun n => fullRadialLiveFrequency (bg n) k₀ 0 m₀.1 (fine₀ n) (N n)
      let f₁ := fun n => fullRadialLiveFrequency (bg n) k₁ b m₁.1 (fine₁ n) (N n)
      Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => (N n : ℝ) * (s n) ^ 2) atTop (𝓝 T) ∧ k₁ < k₀ ∧
      Tendsto f₀ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₀ ^ 2))) ∧
      Tendsto f₁ atTop (𝓝 ((1 / (361 * Real.sqrt 3)) * (12 * k₁ ^ 2))) ∧
      Tendsto (fun n => f₁ n / f₀ n) atTop (𝓝 (1 / 4)) := by
  obtain ⟨ε, hε, history⟩ := packet_source_exists
  let s (n : ℕ) := (ε / 2) * (1 / ((n : ℝ) + 1))
  have positive (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have small (n : ℕ) : s n < ε := by
    have cast : 0 ≤ (n : ℝ) := by positivity
    have unit : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
    exact (mul_le_of_le_one_right (show 0 ≤ ε / 2 by positivity) unit).trans_lt (by linarith)
  let bg (n : ℕ) : PacketSource (s n) := history (s n) ⟨positive n, small n⟩
  have mesh : Tendsto s atTop (𝓝 0) := by
    simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2))
  obtain ⟨window, elapsed⟩ := radial_binding_schedule s positive mesh T hT
  obtain ⟨k₀, k₁, b, m₀, m₁, fine₀, fine₁, distinct, spacing, l₀, l₁⟩ :=
    two_full_radial_live_frequencies s bg mesh _ T T hT.le hT
      (Eventually.of_forall window) elapsed
  exact ⟨s, bg, _, k₀, k₁, b, m₀, m₁, fine₀, fine₁, mesh, elapsed, distinct, l₀, l₁,
    live_frequency_ratio_check _ _ k₀ k₁ m₁.1 spacing l₀ l₁⟩

end
end Rydberg.Quiet
