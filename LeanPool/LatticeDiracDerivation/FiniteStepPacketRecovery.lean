/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from the MIT-licensed gpartin/LeanDiracDerivation at
commit e9790fb49bdc4075f1af374918e24476be59d853.
Historical proof recovery from current action endpoints.
-/

module

public import LeanPool.LatticeDiracDerivation.PositiveFrequencyPacketBridge
public import LeanPool.LatticeDiracDerivation.FiniteFramePairing
public import LeanPool.LatticeDiracDerivation.UniformVacuumVerletDispersion
public import LeanPool.LatticeDiracDerivation.SpectralTails
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
Candidate recovery of DIRAC-019/020 (historical verified source 5cc58423).
Actual current action modal characteristic root replaces the historical
continuum-frequency surrogate. The tangent positive spinor chart is stated
separately from exact native two-layer mode evolution. Abstract finite-group
Fourier facts are scope-preserving algebra, not a claim of native C19
geometry on arbitrary additive groups.
-/
@[expose] public section
namespace LeanDirac
namespace FiniteStepPacketRecovery
open Complex BigOperators
open scoped InnerProductSpace
noncomputable section

theorem finite_addchar_sum_orthogonality
    {G : Type} [AddCommGroup G] [Fintype G]
    (first second : AddChar G ℂ) :
    (∑ site, starRingEnd ℂ (first site) * second site) =
      (Fintype.card G : ℂ) * if first = second then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole first second
  simp [RCLike.wInner_cWeight_eq_expect,
    Fintype.expect_eq_sum_div_card, RCLike.inner_apply] at h
  have hcardNat : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hcardNat
  field_simp [hcard] at h
  simpa [mul_comm] using h

/-- The normalized finite additive-character basis element. -/
def normalizedFiniteFourierBasis
    {G : Type} [AddCommGroup G] [Fintype G]
    (mode : AddChar G ℂ) (site : G) : ℂ :=
  mode site / (Real.sqrt (Fintype.card G) : ℂ)

theorem normalized_finite_fourier_basis_orthonormal
    {G : Type} [AddCommGroup G] [Fintype G]
    (first second : AddChar G ℂ) :
    (∑ site, starRingEnd ℂ (normalizedFiniteFourierBasis first site) *
      normalizedFiniteFourierBasis second site) =
      if first = second then 1 else 0 := by
  rw [show (∑ site,
      starRingEnd ℂ (normalizedFiniteFourierBasis first site) *
        normalizedFiniteFourierBasis second site) =
      (∑ site, starRingEnd ℂ (first site) * second site) /
        ((Real.sqrt (Fintype.card G) : ℂ)^2) by
    unfold normalizedFiniteFourierBasis
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro site _
    simp [pow_two]
    ring]
  rw [finite_addchar_sum_orthogonality]
  rw [show (Real.sqrt (Fintype.card G) : ℂ)^2 =
      (Fintype.card G : ℂ) by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (Fintype.card G : ℝ) by
      positivity)]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)
  field_simp [hcard]

/-! The spatial character and the momentum carried by a positive-frequency
mode must be the same label.  The following construction closes that bridge
rather than silently pairing an arbitrary orthonormal basis vector with an
unrelated momentum. -/

/-- The momentum selected by the phase of the actual additive character along each shift. -/
def characterMomentum
    {G : Type} [AddCommGroup G]
    (axisStep : Fin 3 → G) (mode : AddChar G ℂ) : LatticeMomentum :=
  fun axis => Complex.arg (mode (axisStep axis))

theorem character_value_is_momentum_phase
    {G : Type} [AddCommGroup G] [Finite G]
    (axisStep : Fin 3 → G) (mode : AddChar G ℂ) (axis : Fin 3) :
    mode (axisStep axis) =
      Complex.exp (Complex.I *
        ((characterMomentum axisStep mode axis : ℝ) : ℂ)) := by
  rw [show Complex.I *
      ((characterMomentum axisStep mode axis : ℝ) : ℂ) =
      (Complex.arg (mode (axisStep axis)) : ℂ) * Complex.I by
    simp [characterMomentum]
    ring]
  calc
    mode (axisStep axis) =
        (‖mode (axisStep axis)‖ : ℂ) *
          Complex.exp
            ((Complex.arg (mode (axisStep axis)) : ℂ) * Complex.I) := by
      exact (Complex.norm_mul_exp_arg_mul_I (mode (axisStep axis))).symm
    _ = Complex.exp
          ((Complex.arg (mode (axisStep axis)) : ℂ) * Complex.I) := by
      rw [AddChar.norm_apply]
      simp

theorem normalized_finite_fourier_basis_translation_phase
    {G : Type} [AddCommGroup G] [Fintype G]
    (axisStep : Fin 3 → G) (mode : AddChar G ℂ)
    (site : G) (axis : Fin 3) :
    normalizedFiniteFourierBasis mode (site + axisStep axis) =
      Complex.exp (Complex.I *
          ((characterMomentum axisStep mode axis : ℝ) : ℂ)) *
        normalizedFiniteFourierBasis mode site := by
  unfold normalizedFiniteFourierBasis
  rw [AddChar.map_add_eq_mul]
  rw [character_value_is_momentum_phase axisStep mode axis]
  ring

/-- Real scalar pairing underlying the existing standard spinor real pairing. -/
def scalarRealPair (a b : ℂ) : ℝ := (star a * b).re

/-- A finite orthonormal synthesis frame with its exact inner-product relation. -/
structure FiniteSpatialFrame (Mode Site : Type) [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] where
  /-- The complex amplitude of each spatial basis mode at a site. -/
  basis : Mode → Site → ℂ
  orthonormal : ∀ first second,
    (∑ site, starRingEnd ℂ (basis first site) * basis second site) =
      if first = second then 1 else 0

/-- Synthesis of complex coefficients in a finite spatial frame. -/
def scalarSpatialSynthesis
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → ℂ)
    (site : Site) : ℂ :=
  ∑ mode, frame.basis mode site * amplitude mode

theorem star_scalar_spatial_synthesis
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → ℂ)
    (site : Site) :
    starRingEnd ℂ (scalarSpatialSynthesis frame amplitude site) =
      ∑ mode, starRingEnd ℂ (amplitude mode) *
        starRingEnd ℂ (frame.basis mode site) := by
  unfold scalarSpatialSynthesis
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro mode _
  rw [map_mul]
  ring

/-- Scaling both fields by the square root of the site count converts the
normalized finite pairing of the shared frame API into the raw finite sum. -/
private theorem scaled_pairing_eq_raw {Site : Type} [Fintype Site] [Nonempty Site]
    (u v : Site → ℂ) :
    ⟪((Real.sqrt (Fintype.card Site : ℝ) : ℂ) • u),
      ((Real.sqrt (Fintype.card Site : ℝ) : ℂ) • v)⟫ₙ_[ℂ] =
      ∑ site, starRingEnd ℂ (u site) * v site := by
  let c : ℂ := (Real.sqrt (Fintype.card Site : ℝ) : ℂ)
  have hstar : star c = c := by simp [c]
  have hc : (Fintype.card Site : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card Site ≠ 0)
  have hsq : c ^ 2 = (Fintype.card Site : ℂ) := by
    dsimp [c]
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (Fintype.card Site : ℝ) by positivity)
  change ⟪c • u, c • v⟫ₙ_[ℂ] = _
  rw [RCLike.wInner_smul_left, RCLike.wInner_smul_right,
    RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card]
  simp only [RCLike.inner_apply, smul_eq_mul, hstar]
  rw [← mul_assoc, ← pow_two, hsq]
  field_simp [hc]
  apply Finset.sum_congr rfl
  intro site _
  exact mul_comm _ _

theorem scalar_spatial_synthesis_inner
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (a b : Mode → ℂ) :
    (∑ site, starRingEnd ℂ (scalarSpatialSynthesis frame a site) *
      scalarSpatialSynthesis frame b site) =
    ∑ mode, starRingEnd ℂ (a mode) * b mode := by
  classical
  cases isEmpty_or_nonempty Site with
  | inl he =>
    let := he
    have : IsEmpty Mode := ⟨fun m => by
      have h := frame.orthonormal m m
      simp at h⟩
    simp
  | inr hn =>
    let := hn
    let c : ℂ := (Real.sqrt (Fintype.card Site : ℝ) : ℂ)
    let scaled : Mode → Site → ℂ := fun m => c • frame.basis m
    have ho : ∀ first second, ⟪scaled first, scaled second⟫ₙ_[ℂ] =
        if first = second then 1 else 0 := by
      intro first second
      exact (scaled_pairing_eq_raw (frame.basis first) (frame.basis second)).trans
        (frame.orthonormal first second)
    have hsyn (coeff : Mode → ℂ) : finiteFrameSynthesis scaled coeff =
        c • scalarSpatialSynthesis frame coeff := by
      funext site
      change (∑ m, (c * frame.basis m site) * coeff m) =
        c * ∑ m, frame.basis m site * coeff m
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    have h := finite_frame_synthesis_pairing scaled ho a b
    rw [hsyn a, hsyn b, scaled_pairing_eq_raw] at h
    exact h

theorem scalar_spatial_synthesis_parseval
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (a : Mode → ℂ) :
    (∑ site, Complex.normSq (scalarSpatialSynthesis frame a site)) =
      ∑ mode, Complex.normSq (a mode) := by
  have h := scalar_spatial_synthesis_inner frame a a
  have hre := congrArg Complex.re h
  simpa [Complex.mul_conj, mul_comm] using hre

theorem scalar_spatial_synthesis_real_pair
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (a b : Mode → ℂ) :
    (∑ site, scalarRealPair (scalarSpatialSynthesis frame a site)
      (scalarSpatialSynthesis frame b site)) =
      ∑ mode, scalarRealPair (a mode) (b mode) := by
  have h := scalar_spatial_synthesis_inner frame a b
  have hre := congrArg Complex.re h
  simpa [scalarRealPair] using hre

/-- Componentwise synthesis of four-component coefficients. -/
def cell4SpatialSynthesis
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → CubicalCell4)
    (site : Site) : CubicalCell4 :=
  fun component => scalarSpatialSynthesis frame
    (fun mode => amplitude mode component) site

theorem cell4_spatial_synthesis_real_pair
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (a b : Mode → CubicalCell4) :
    (∑ site, cubicalCell4RealPair (cell4SpatialSynthesis frame a site)
      (cell4SpatialSynthesis frame b site)) =
      ∑ mode, cubicalCell4RealPair (a mode) (b mode) := by
  change (∑ site, ∑ component, scalarRealPair
      (scalarSpatialSynthesis frame (fun mode => a mode component) site)
      (scalarSpatialSynthesis frame (fun mode => b mode component) site)) =
    ∑ mode, ∑ component, scalarRealPair (a mode component) (b mode component)
  calc
    (∑ site, ∑ component,
      scalarRealPair
        (scalarSpatialSynthesis frame (fun mode => a mode component) site)
        (scalarSpatialSynthesis frame (fun mode => b mode component) site)) =
        ∑ component, ∑ site,
          scalarRealPair
            (scalarSpatialSynthesis frame (fun mode => a mode component) site)
            (scalarSpatialSynthesis frame (fun mode => b mode component) site) :=
      Finset.sum_comm
    _ = ∑ component, ∑ mode,
        scalarRealPair (a mode component) (b mode component) := by
      apply Finset.sum_congr rfl
      intro component _
      exact scalar_spatial_synthesis_real_pair frame
        (fun mode => a mode component) (fun mode => b mode component)
    _ = ∑ mode, ∑ component,
        scalarRealPair (a mode component) (b mode component) :=
      Finset.sum_comm

theorem cell4_spatial_synthesis_parseval
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → CubicalCell4) :
    (∑ site, cubicalCell4Density (cell4SpatialSynthesis frame amplitude site)) =
      ∑ mode, cubicalCell4Density (amplitude mode) := by
  simp_rw [← cubical_cell4_real_pair_self]
  exact cell4_spatial_synthesis_real_pair frame amplitude amplitude

theorem standard_c19_velocity_spatial_synthesis
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → CubicalCell4)
    (site : Site) (axis : Fin 3) :
    cubicalVelocityOperator axis
        (cell4SpatialSynthesis frame amplitude site) =
      cell4SpatialSynthesis frame
        (fun mode => cubicalVelocityOperator axis (amplitude mode)) site := by
  funext component
  fin_cases axis <;> fin_cases component <;>
    simp [cell4SpatialSynthesis, scalarSpatialSynthesis,
      cubicalVelocityOperator, cubicalStandardAlphaX,
      cubicalStandardAlphaY, cubicalStandardAlphaZ, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_comm]

theorem cell4_spatial_synthesis_current_parseval
    {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode]
    (frame : FiniteSpatialFrame Mode Site) (amplitude : Mode → CubicalCell4)
    (axis : Fin 3) :
    (∑ site, cubicalDiracCurrent axis
      (cell4SpatialSynthesis frame amplitude site)) =
      ∑ mode, cubicalDiracCurrent axis (amplitude mode) := by
  unfold cubicalDiracCurrent
  simp_rw [standard_c19_velocity_spatial_synthesis]
  exact cell4_spatial_synthesis_real_pair frame amplitude
    (fun mode => cubicalVelocityOperator axis (amplitude mode))

/-- Exact normalized character frame on every finite additive group. -/
def finiteFourierSpatialFrame
    (G : Type) [AddCommGroup G] [Fintype G] : FiniteSpatialFrame (AddChar G ℂ) G := by
  classical
  exact
    { basis := normalizedFiniteFourierBasis
      orthonormal := normalized_finite_fourier_basis_orthonormal }

theorem complex_unit_phase_power_error
    (first second : ℂ) (step : ℕ)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1) :
    ‖first ^ step - second ^ step‖ ≤
      (step : ℝ) * ‖first - second‖ := by
  induction step with
  | zero => simp
  | succ step ih =>
      rw [pow_succ, pow_succ]
      rw [show first ^ step * first - second ^ step * second =
          first ^ step * (first - second) +
            (first ^ step - second ^ step) * second by ring]
      calc
        ‖first ^ step * (first - second) +
            (first ^ step - second ^ step) * second‖ ≤
            ‖first ^ step * (first - second)‖ +
              ‖(first ^ step - second ^ step) * second‖ := norm_add_le _ _
        _ = ‖first - second‖ + ‖first ^ step - second ^ step‖ := by
          simp [norm_pow, hfirst, hsecond]
        _ ≤ ‖first - second‖ +
            (step : ℝ) * ‖first - second‖ := by gcongr
        _ = (Nat.succ step : ℝ) * ‖first - second‖ := by
          push_cast
          ring

/-- Exact continuum branch reference in the current tangent chart. -/
def continuumStepPhase (dt : ℝ) (k : LatticeMomentum) : ℂ :=
  oscillation 1 0 (tangentEnergy k) dt

theorem continuum_step_phase_norm (dt : ℝ) (k : LatticeMomentum) :
    ‖continuumStepPhase dt k‖ = 1 := by
  simpa [continuumStepPhase] using oscillation_norm 1 0 (tangentEnergy k) dt

theorem native_root_eq_oscillation (dt : ℝ) (k : LatticeMomentum) :
    uniformVerletCharacteristicRoot 19 dt k =
      oscillation 1 0 (uniformVerletAngularFrequency 19 dt k) dt := by
  unfold uniformVerletCharacteristicRoot oscillation
  rw [one_mul]
  congr 1
  push_cast
  ring

/-- The exact native angular frequency differs from the tangent frequency by
separate temporal and spatial terms. This keeps the native dispersion error. -/
theorem native_angular_gap (dt : ℝ) (k : LatticeMomentum) (r : ℝ)
    (hr : 0 ≤ r) (hb : ∀ j, |k j| ≤ r) (hs : 2 * r ≤ 1) :
    |uniformVerletAngularFrequency 19 dt k - tangentEnergy k| ≤
      |uniformVerletAngularFrequency 19 dt k - uniformVacuumModalFrequency 19 k| +
        40 * r^4 / 38 := by
  calc
    |uniformVerletAngularFrequency 19 dt k - tangentEnergy k| ≤
      |uniformVerletAngularFrequency 19 dt k - uniformVacuumModalFrequency 19 k| +
        |uniformVacuumModalFrequency 19 k - tangentEnergy k| := by
      exact abs_sub_le (uniformVerletAngularFrequency 19 dt k)
        (uniformVacuumModalFrequency 19 k) (tangentEnergy k)
    _ ≤ _ := add_le_add (le_refl _) (free_phase_gap k r hr hb hs)

/-- One exact native characteristic step compared with the continuum branch. -/
theorem native_root_step_error (dt : ℝ) (k : LatticeMomentum) :
    ‖uniformVerletCharacteristicRoot 19 dt k - continuumStepPhase dt k‖ ≤
      |dt| * |uniformVerletAngularFrequency 19 dt k - tangentEnergy k| := by
  rw [native_root_eq_oscillation, continuumStepPhase]
  simpa using oscillation_error 1 1 0 (uniformVerletAngularFrequency 19 dt k)
    (tangentEnergy k) dt

/-- Every stable actual native characteristic solution satisfies the
committed two-layer recurrence at every tick, with the unchanged action Hessian. -/
theorem native_mode_recurrence (dt : ℝ) (k : LatticeMomentum)
    (hstable : uniformVerletStable 19 dt k) (a : ℂ) (n : ℕ) :
    uniformVerletCharacteristicRoot 19 dt k ^ (n + 2) * a =
      (2 - uniformVerletStabilityParameter 19 dt k : ℝ) *
        (uniformVerletCharacteristicRoot 19 dt k ^ (n + 1) * a) -
      uniformVerletCharacteristicRoot 19 dt k ^ n * a :=
  uniform_verlet_characteristic_solution 19 dt k hstable a n

/-- All finite tick errors, retaining exact temporal dispersion mismatch and
proved spatial long-wave error. The unit-root algebra itself does not require
stability; its interpretation as the native trajectory uses `native_mode_recurrence`. -/
theorem native_phase_finite_step_error (dt : ℝ) (k : LatticeMomentum) (n : ℕ)
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ j, |k j| ≤ r) (hs : 2 * r ≤ 1) :
    ‖uniformVerletCharacteristicRoot 19 dt k ^ n - continuumStepPhase dt k ^ n‖ ≤
      (n : ℝ) * (|dt| *
        (|uniformVerletAngularFrequency 19 dt k - uniformVacuumModalFrequency 19 k| +
          40 * r^4 / 38)) := by
  refine (complex_unit_phase_power_error _ _ n (uniform_verlet_characteristic_root_norm 19 dt k)
    (continuum_step_phase_norm dt k)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact (native_root_step_error dt k).trans
    (mul_le_mul_of_nonneg_left (native_angular_gap dt k r hr hb hs) (abs_nonneg _))

/-- The initial-amplitude mismatch is retained, rather than identifying
finite native and tangent spectral readouts at nonzero lattice momentum. -/
theorem native_mode_component_error (dt : ℝ) (k : LatticeMomentum)
    (n : ℕ) (a b : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ j, |k j| ≤ r) (hs : 2 * r ≤ 1) :
    ‖uniformVerletCharacteristicRoot 19 dt k ^ n * a - continuumStepPhase dt k ^ n * b‖ ≤
      ‖a-b‖ + ‖b‖ * ((n : ℝ) * (|dt| *
        (|uniformVerletAngularFrequency 19 dt k - uniformVacuumModalFrequency 19 k| +
          40 * r^4 / 38))) := by
  let x := uniformVerletCharacteristicRoot 19 dt k ^ n
  let y := continuumStepPhase dt k ^ n
  change ‖x*a-y*b‖ ≤ _
  rw [show x*a-y*b = x*(a-b)+(x-y)*b by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,show ‖x‖ = 1 by
      simp [x,norm_pow,uniform_verlet_characteristic_root_norm],one_mul]
  rw [mul_comm ‖x-y‖ ‖b‖]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (native_phase_finite_step_error dt k n r hr hb hs) (norm_nonneg b))

/-- Coherent finite Fourier synthesis, valid for any explicit finite frame.
Take the actual periodic C19 character basis and momentum labels for native use. -/
def nativeScalarPacket {Mode Site : Type} [Fintype Mode]
    (basis : Mode → Site → ℂ) (k : Mode → LatticeMomentum)
    (a : Mode → ℂ) (dt : ℝ) (n : ℕ) (site : Site) : ℂ :=
  ∑ mode, basis mode site * (uniformVerletCharacteristicRoot 19 dt (k mode)^n * a mode)

/-- Synthesis of tangent continuum scalar modes. -/
def tangentScalarPacket {Mode Site : Type} [Fintype Mode]
    (basis : Mode → Site → ℂ) (k : Mode → LatticeMomentum)
    (b : Mode → ℂ) (dt : ℝ) (n : ℕ) (site : Site) : ℂ :=
  ∑ mode, basis mode site * (continuumStepPhase dt (k mode)^n * b mode)

/-- The retained spatial, temporal and initialization component error envelope. -/
def componentErrorBound (dt : ℝ) (k : LatticeMomentum) (n : ℕ)
    (a b : ℂ) (r : ℝ) : ℝ :=
  ‖a-b‖ + ‖b‖ * ((n : ℝ) * (|dt| *
    (|uniformVerletAngularFrequency 19 dt k - uniformVacuumModalFrequency 19 k| +
      40 * r^4 / 38)))

theorem finite_packet_pointwise_error {Mode Site : Type} [Fintype Mode]
    (basis : Mode → Site → ℂ) (k : Mode → LatticeMomentum)
    (a b : Mode → ℂ) (dt : ℝ) (n : ℕ) (site : Site)
    (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ mode, a mode ≠ 0 ∨ b mode ≠ 0 → ∀ j, |k mode j| ≤ r)
    (hs : 2 * r ≤ 1) :
    ‖nativeScalarPacket basis k a dt n site - tangentScalarPacket basis k b dt n site‖ ≤
      ∑ mode, ‖basis mode site‖ * componentErrorBound dt (k mode) n (a mode) (b mode) r := by
  unfold nativeScalarPacket tangentScalarPacket
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro mode _
  rw [← mul_sub,norm_mul]
  by_cases h : a mode ≠ 0 ∨ b mode ≠ 0
  · exact mul_le_mul_of_nonneg_left
      (native_mode_component_error dt (k mode) n (a mode) (b mode) r hr (hb mode h) hs)
      (norm_nonneg _)
  · push Not at h
    simp [h.1, h.2, componentErrorBound]

/-- The actual cubic character basis satisfies the finite error bound on occupied modes.
Unoccupied labels make no contribution, irrespective of their momentum. -/
theorem periodic_packet_pointwise_error (L : ℕ) [NeZero L]
    (a b : PeriodicCubicMomentum L → ℂ) (dt : ℝ) (n : ℕ) (site : PeriodicCubicSite L)
    (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ mode, a mode ≠ 0 ∨ b mode ≠ 0 →
      ∀ j, |periodicQuantizedMomentum L mode j| ≤ r)
    (hs : 2 * r ≤ 1) :
    ‖nativeScalarPacket (fun mode site => periodicQuantizedAddChar L mode site)
        (periodicQuantizedMomentum L) a dt n site -
      tangentScalarPacket (fun mode site => periodicQuantizedAddChar L mode site)
        (periodicQuantizedMomentum L) b dt n site‖ ≤
      ∑ mode, componentErrorBound dt (periodicQuantizedMomentum L mode) n (a mode) (b mode) r := by
  simpa [AddChar.norm_apply] using
    finite_packet_pointwise_error (fun mode site => periodicQuantizedAddChar L mode site)
      (periodicQuantizedMomentum L) a b dt n site r hr hb hs

/-- A nonzero moving, occupied mode on the genuine 16-cubed torus satisfies
all occupied-mode long-wave hypotheses at radius 1/2. Its existing tangent
group-velocity component is strictly positive. -/
theorem periodic_packet_moving_occupied_mode :
    ∃ (mode : PeriodicCubicMomentum 16) (a b : PeriodicCubicMomentum 16 → ℂ),
      a mode ≠ 0 ∧ b mode ≠ 0 ∧
      0 < c19ContinuumSpeed ^ 2 * periodicQuantizedMomentum 16 mode 0 /
        tangentEnergy (periodicQuantizedMomentum 16 mode) ∧
      ∀ m, a m ≠ 0 ∨ b m ≠ 0 →
        ∀ j, |periodicQuantizedMomentum 16 m j| ≤ (1 / 2 : ℝ) := by
  classical
  let mode : PeriodicCubicMomentum 16 := fun j => if j = 0 then 1 else 0
  let a : PeriodicCubicMomentum 16 → ℂ := fun m => if m = mode then 1 else 0
  have h0 : periodicQuantizedMomentum 16 mode 0 = 2 * Real.pi / 16 := by
    have hv : (mode 0).val = 1 := by decide
    unfold periodicQuantizedMomentum
    rw [hv]
    norm_num
  have h1 : periodicQuantizedMomentum 16 mode 1 = 0 := by
    have hv : (mode 1).val = 0 := by decide
    unfold periodicQuantizedMomentum
    rw [hv]
    norm_num
  have h2 : periodicQuantizedMomentum 16 mode 2 = 0 := by
    have hv : (mode 2).val = 0 := by decide
    unfold periodicQuantizedMomentum
    rw [hv]
    norm_num
  refine ⟨mode, a, a, by simp [a], by simp [a], ?_, ?_⟩
  · rw [h0, c19_continuum_speed_square]
    exact div_pos (by positivity) (by linarith [tangent_lower (periodicQuantizedMomentum 16 mode)])
  · intro m hm j
    have h : m = mode := by
      by_contra hn
      simp [a, hn] at hm
    subst m
    fin_cases j
    · change |periodicQuantizedMomentum 16 mode 0| ≤ 1 / 2
      rw [h0, abs_of_pos (by positivity)]
      linarith [Real.pi_lt_four]
    · change |periodicQuantizedMomentum 16 mode 1| ≤ 1 / 2
      rw [h1]
      norm_num
    · change |periodicQuantizedMomentum 16 mode 2| ≤ 1 / 2
      rw [h2]
      norm_num

/-- The scalar evolution of a two-channel amplitude is independent of the chosen frame. -/
def modeAmplitude (dt : ℝ) (k : LatticeMomentum) (n : ℕ) (q : UniformCell2) : UniformCell2 :=
  fun j => uniformVerletCharacteristicRoot 19 dt k ^ n * q j

theorem mode_amplitude_density (dt : ℝ) (k : LatticeMomentum) (n : ℕ) (q : UniformCell2) :
    uniformCell2Density (modeAmplitude dt k n q) = uniformCell2Density q := by
  have h : Complex.normSq (uniformVerletCharacteristicRoot 19 dt k ^ n) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_pow,uniform_verlet_characteristic_root_norm]
    simp
  simp [uniformCell2Density,modeAmplitude,Complex.normSq_mul,h]

/-- Coherent spinor tangent chart at a committed tick, in a declared orthonormal frame. -/
def framedTangentPacket {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] (frame : FiniteSpatialFrame Mode Site) (k : Mode → LatticeMomentum)
    (q : Mode → UniformCell2) (dt : ℝ) (n : ℕ) (site : Site) : CubicalCell4 :=
  cell4SpatialSynthesis frame (fun mode =>
    normalizedPositiveFrequencyEmbedding 19 (tangentEnergy (k mode))
      (c19ContinuumSpeed*k mode 0) (c19ContinuumSpeed*k mode 1)
      (c19ContinuumSpeed*k mode 2) (modeAmplitude dt (k mode) n (q mode))) site

theorem framed_tangent_density_preserved {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] (frame : FiniteSpatialFrame Mode Site) (k : Mode → LatticeMomentum)
    (q : Mode → UniformCell2) (dt : ℝ) (n : ℕ) :
    (∑ site, cubicalCell4Density (framedTangentPacket frame k q dt n site)) =
      ∑ mode, tangentEnergy (k mode) * uniformCell2Density (q mode) := by
  unfold framedTangentPacket
  rw [cell4_spatial_synthesis_parseval]
  apply Finset.sum_congr rfl
  intro mode _
  have hs : tangentEnergy (k mode) ^ 2 = (19 : ℝ) ^ 2 +
      (c19ContinuumSpeed * k mode 0) ^ 2 + (c19ContinuumSpeed * k mode 1) ^ 2 +
      (c19ContinuumSpeed * k mode 2) ^ 2 := by
    simpa only [chi0] using tangent_square_continuum (k mode)
  rw [normalized_positive_frequency_density 19 _ _ _ _
    (by linarith [tangent_lower (k mode)]) hs, mode_amplitude_density]

theorem framed_tangent_current_preserved {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] (frame : FiniteSpatialFrame Mode Site) (k : Mode → LatticeMomentum)
    (q : Mode → UniformCell2) (dt : ℝ) (n : ℕ) (axis : Fin 3) :
    (∑ site, cubicalDiracCurrent axis (framedTangentPacket frame k q dt n site)) =
      ∑ mode, c19ContinuumSpeed ^ 2 * k mode axis * uniformCell2Density (q mode) := by
  unfold framedTangentPacket
  rw [cell4_spatial_synthesis_current_parseval]
  apply Finset.sum_congr rfl
  intro mode _
  have hs : tangentEnergy (k mode) ^ 2 = (19 : ℝ) ^ 2 +
      (c19ContinuumSpeed * k mode 0) ^ 2 + (c19ContinuumSpeed * k mode 1) ^ 2 +
      (c19ContinuumSpeed * k mode 2) ^ 2 := by
    simpa only [chi0] using tangent_square_continuum (k mode)
  rw [normalized_positive_frequency_current 19 _ _ _ _
    (by linarith [tangent_lower (k mode)]) hs, mode_amplitude_density]
  fin_cases axis <;> simp [pow_two,mul_assoc]

/-- The density-weighted group moment is the same exact current. -/
theorem framed_current_is_velocity_moment {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] (frame : FiniteSpatialFrame Mode Site) (k : Mode → LatticeMomentum)
    (q : Mode → UniformCell2) (dt : ℝ) (n : ℕ) (axis : Fin 3) :
    (∑ site, cubicalDiracCurrent axis (framedTangentPacket frame k q dt n site)) =
      ∑ mode, (c19ContinuumSpeed ^ 2 * k mode axis / tangentEnergy (k mode)) *
        (tangentEnergy (k mode) * uniformCell2Density (q mode)) := by
  rw [framed_tangent_current_preserved]
  apply Finset.sum_congr rfl
  intro mode _
  have he : tangentEnergy (k mode) ≠ 0 := by linarith [tangent_lower (k mode)]
  field_simp [he]

theorem framed_tangent_nonzero_current {Mode Site : Type} [Fintype Mode] [Fintype Site]
    [DecidableEq Mode] (frame : FiniteSpatialFrame Mode Site) (k : Mode → LatticeMomentum)
    (q : Mode → UniformCell2) (dt : ℝ) (n : ℕ) (axis : Fin 3)
    (h : (∑ mode, (c19ContinuumSpeed ^ 2 * k mode axis / tangentEnergy (k mode)) *
      (tangentEnergy (k mode) * uniformCell2Density (q mode))) ≠ 0) :
    (∑ site, cubicalDiracCurrent axis (framedTangentPacket frame k q dt n site)) ≠ 0 := by
  rwa [framed_current_is_velocity_moment]

/-- Specialize to the exact old character-phase matching, not arbitrary momentum labels. -/
theorem character_packet_current_preserved {G : Type} [AddCommGroup G] [Fintype G]
    (axisStep : Fin 3 → G) (q : AddChar G ℂ → UniformCell2) (dt : ℝ) (n : ℕ) (axis : Fin 3) :
    (∑ site, cubicalDiracCurrent axis (framedTangentPacket (finiteFourierSpatialFrame G)
      (characterMomentum axisStep) q dt n site)) =
      ∑ mode, c19ContinuumSpeed ^ 2 * characterMomentum axisStep mode axis *
        uniformCell2Density (q mode) := by
  classical
  exact framed_tangent_current_preserved _ _ _ _ _ _

/-- The same actual native stable phase multiplier acts on both amplitudes. -/
def amplitudesAtTick (L : ℕ) (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) : PeriodicCubicMomentum L → UniformCell2 :=
  fun mode j => uniformVerletCharacteristicRoot 19 dt (periodicQuantizedMomentum L mode)^n *
    q mode j

/-- This is precisely the existing native position synthesis applied to
actual characteristic amplitudes at committed ticks, not a newly chosen profile. -/
theorem periodic_native_scalar_packet_position (L : ℕ) [NeZero L]
    (dt : ℝ) (n : ℕ) (q : PeriodicCubicMomentum L → UniformCell2)
    (site : PeriodicCubicSite L) (component : Fin 2) :
    nativeScalarPacket (fun mode site => periodicQuantizedAddChar L mode site)
      (periodicQuantizedMomentum L) (fun mode => q mode component) dt n site =
      periodicPositiveNativePosition L (amplitudesAtTick L dt n q) site component := rfl

/-- Every component of every stable native mode follows its exact committed recurrence. -/
theorem periodic_amplitudes_follow_recurrence (L : ℕ) (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) (mode : PeriodicCubicMomentum L)
    (hstable : uniformVerletStable 19 dt (periodicQuantizedMomentum L mode))
    (component : Fin 2) :
    amplitudesAtTick L dt (n+2) q mode component =
      (2 - uniformVerletStabilityParameter 19 dt (periodicQuantizedMomentum L mode) : ℝ) *
        amplitudesAtTick L dt (n+1) q mode component - amplitudesAtTick L dt n q mode component :=
  native_mode_recurrence _ _ hstable _ n

theorem amplitude_density_preserved (L : ℕ) (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) (mode : PeriodicCubicMomentum L) :
    uniformCell2Density (amplitudesAtTick L dt n q mode) = uniformCell2Density (q mode) := by
  have h : Complex.normSq (uniformVerletCharacteristicRoot 19 dt
      (periodicQuantizedMomentum L mode)^n) = 1 := by
    rw [Complex.normSq_eq_norm_sq,norm_pow,uniform_verlet_characteristic_root_norm]
    simp
  simp [uniformCell2Density,amplitudesAtTick,Complex.normSq_mul,h]

/-- Positive tangent spinor chart applied to the actual root-evolved native
position coefficients. It is not an assertion of exact finite-spacing Dirac dynamics. -/
def tangentReadoutAtTick (L : ℕ) [NeZero L] (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) : PeriodicCubicSite L → CubicalCell4 :=
  periodicPositiveSpectralPacket L 19 (fun mode => tangentEnergy (periodicQuantizedMomentum L mode))
    (amplitudesAtTick L dt n q)

theorem tangent_readout_density_preserved (L : ℕ) [NeZero L] (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) :
    periodicAveragedDiracDensity (tangentReadoutAtTick L dt n q) =
      ∑ mode, tangentEnergy (periodicQuantizedMomentum L mode) * uniformCell2Density (q mode) := by
  unfold tangentReadoutAtTick
  rw [periodic_positive_spectral_packet_density L 19 _ _
    (fun mode => by linarith [tangent_lower (periodicQuantizedMomentum L mode)])
    (fun mode => by linarith [tangent_lower (periodicQuantizedMomentum L mode)])
    (fun mode => tangent_square_continuum (periodicQuantizedMomentum L mode))]
  simp_rw [amplitude_density_preserved]

/-- Exact spectral current of the tangent readout, at every discrete tick. -/
theorem tangent_readout_current_preserved (L : ℕ) [NeZero L] (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) (axis : Fin 3) :
    periodicAveragedDiracCurrent axis (tangentReadoutAtTick L dt n q) =
      ∑ mode, c19ContinuumSpeed ^ 2 * periodicQuantizedMomentum L mode axis *
        uniformCell2Density (q mode) := by
  unfold tangentReadoutAtTick
  rw [periodic_positive_spectral_packet_current]
  apply Finset.sum_congr rfl
  intro mode _
  let k := periodicQuantizedMomentum L mode
  have he : tangentEnergy k ≠ 0 := by linarith [tangent_lower k]
  have hp : 0 < tangentEnergy k + 19 := by linarith [tangent_lower k]
  change cubicalDiracCurrent axis (canonicalSpectralReadout 19 (tangentEnergy k)
    (c19ContinuumSpeed*k 0) (c19ContinuumSpeed*k 1) (c19ContinuumSpeed*k 2)
    (nativePhaseOfFrequencyAmplitudes (tangentEnergy k) (amplitudesAtTick L dt n q mode)
      (fun _ => 0))) = _
  rw [canonical_spectral_readout_positive_phase _ _ _ _ _ he,
    normalized_positive_frequency_current _ _ _ _ _ hp (tangent_square_continuum k),
    amplitude_density_preserved]
  fin_cases axis <;> simp [k,pow_two,mul_assoc]

theorem tangent_readout_nonzero_current (L : ℕ) [NeZero L] (dt : ℝ) (n : ℕ)
    (q : PeriodicCubicMomentum L → UniformCell2) (axis : Fin 3)
    (h : (∑ mode, c19ContinuumSpeed ^ 2 * periodicQuantizedMomentum L mode axis *
        uniformCell2Density (q mode)) ≠ 0) :
    periodicAveragedDiracCurrent axis (tangentReadoutAtTick L dt n q) ≠ 0 := by
  rwa [tangent_readout_current_preserved]

end
end FiniteStepPacketRecovery
end LeanDirac
