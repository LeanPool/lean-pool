/-
Copyright (c) 2027 Greg D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Greg D. Partin
-/

/-
Adapted from gpartin/LeanMaxwellDerivation at exact revision
498272329e5be68c8b23ad309d47144d58b422a3.
The upstream repository is MIT-licensed; preserve its existing notice.
-/
module

public import LeanPool.C19Maxwell.Maxwell
public import TauCeti.Geometry.Variational.MaxwellSymbol

/-! The independently defined Maxwell polynomial symbol is evaluated on the
actual native axial wave profile. The spatially uniform longitudinal bias is
removed by subtraction; neither a transverse projection of arbitrary data nor
a new gauge degree of freedom in the nonlinear action is asserted. -/

@[expose] public section

namespace LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison
noncomputable section
open Stage1Native Stage1Native.SharedAction Corkscrew
open Matrix MvPolynomial

/-- The spatial potential is the varying part of the exact native face profile;
the constant longitudinal component is a background, not a wave amplitude. -/
def potentialProfile (p : ApprovedLight.Probe) (θ : ℝ) : Fin 3 → ℝ :=
  ![profile p 0 θ, profile p 1 θ, profile p 2 θ - profile p 2 0]

theorem potentialProfile_longitudinal (p : ApprovedLight.Probe) (θ : ℝ) :
    potentialProfile p θ 2 = 0 := by
  simp [potentialProfile, profile, Corkscrew.field]

theorem potentialProfile_deriv (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :
    HasDerivAt (fun x => potentialProfile p x j) (tangent p j θ) θ := by
  fin_cases j
  · simpa [potentialProfile, profile, tangent, Corkscrew.field,
      -Complex.ofReal_cos] using Real.hasDerivAt_cos θ
  · simpa [potentialProfile, profile, tangent, Corkscrew.field,
      -Complex.ofReal_sin] using (Real.hasDerivAt_sin θ).const_mul p.hand
  · simpa [potentialProfile, profile, tangent, Corkscrew.field] using
      hasDerivAt_const θ (0 : ℝ)

/-- The macroscopic phase is obtained from the native centered dispersion slope. -/
def phase (k t z : ℝ) : ℝ := k * z - Real.sqrt 12 * k * t

/-- The transverse potential profile evaluated at the prepared native wave phase. -/
def potential (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 3 → ℝ :=
  potentialProfile p (phase k t z)

theorem potential_time_deriv (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => potential p k s z j) (-electricField p k t z j) t := by
  have hl := ((hasDerivAt_id' t).const_mul (Real.sqrt 12 * k)).const_sub (k * z)
  have hp := (potentialProfile_deriv p j (phase k t z)).comp t hl
  convert hp using 1 <;> simp [potential, phase, electricField, Function.comp_def]
  ring

theorem potential_axial_deriv (p : ApprovedLight.Probe) (k t z : ℝ) (j : Fin 3) :
    HasDerivAt (fun s => potential p k t s j) (k * tangent p j (phase k t z)) z := by
  have hl := ((hasDerivAt_id' z).const_mul k).sub_const (Real.sqrt 12 * k * t)
  have hp := (potentialProfile_deriv p j (phase k t z)).comp z hl
  convert hp using 1 <;> simp [potential, phase, Function.comp_def]
  ring

theorem potential_observations (p : ApprovedLight.Probe) (k t z : ℝ) :
    (∀ j, -deriv (fun s => potential p k s z j) t = electricField p k t z j) ∧
      axialCurl (potential p k t) z = magneticField p k t z := by
  constructor
  · intro j
    rw [(potential_time_deriv p k t z j).deriv, neg_neg]
  · have hd (j : Fin 3) : deriv (fun s => potential p k t s j) z =
        k * tangent p j (phase k t z) := (potential_axial_deriv p k t z j).deriv
    funext j
    fin_cases j <;> simp [axialCurl, magneticField, hd, phase]

/-- Metric diagonal in the native spatial and temporal units. -/
def inverseMetric : Fin 4 → ℝ := ![1, -12, -12, -12]

/-- These coefficients are the derivatives of the actual phase. -/
def covector (k : ℝ) : Fin 4 → ℝ := ![-Real.sqrt 12 * k, 0, 0, k]

theorem phase_covector_time (k t z : ℝ) :
    HasDerivAt (fun s => phase k s z) (covector k 0) t := by
  simpa [phase, covector, neg_mul] using
    ((hasDerivAt_id' t).const_mul (Real.sqrt 12 * k)).const_sub (k * z)

theorem phase_covector_axial (k t z : ℝ) :
    HasDerivAt (fun s => phase k t s) (covector k 3) z := by
  simpa [phase, covector] using
    ((hasDerivAt_id' z).const_mul k).sub_const (Real.sqrt 12 * k * t)

/-- Temporal gauge for the prepared profile; the spatial slots are the actual
native potential, not independent fitted polarization parameters. -/
def nativeAmplitude (p : ApprovedLight.Probe) (k t z : ℝ) : Fin 4 → ℝ :=
  ![0, potential p k t z 0, potential p k t z 1, potential p k t z 2]

theorem nativeAmplitude_longitudinal (p : ApprovedLight.Probe) (k t z : ℝ) :
    nativeAmplitude p k t z 3 = 0 := by
  simp [nativeAmplitude, potential, potentialProfile_longitudinal]

theorem symbol_null (k : ℝ) :
    MvPolynomial.eval (covector k) (TauCeti.waveSymbol inverseMetric) = 0 := by
  have hs : (Real.sqrt 12) ^ 2 = (12 : ℝ) := Real.sq_sqrt (by norm_num)
  have h := congrArg (fun r : ℝ => r * k ^ 2) hs
  simp [TauCeti.waveSymbol_def, inverseMetric, covector, Fin.sum_univ_four]
  nlinarith [h]

theorem symbol_transverse (p : ApprovedLight.Probe) (k t z : ℝ) :
    MvPolynomial.eval (covector k)
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun i => C (nativeAmplitude p k t z i))) = 0 := by
  simp [dotProduct, Fin.sum_univ_four, covector, nativeAmplitude,
    potential, potentialProfile_longitudinal]

/-- Actual imported polynomial matrix, evaluated at the native mode covector. -/
def residual (k : ℝ) (a : Fin 4 → MvPolynomial (Fin 4) ℝ) : Fin 4 → ℝ :=
  fun i => MvPolynomial.eval (covector k) ((TauCeti.maxwellSymbol inverseMetric *ᵥ a) i)

theorem native_symbol_kernel (p : ApprovedLight.Probe) (k t z : ℝ) :
    residual k (fun i => C (nativeAmplitude p k t z i)) = 0 := by
  funext i
  unfold residual
  rw [TauCeti.maxwellSymbol_mulVec]
  change MvPolynomial.eval (covector k)
    (TauCeti.waveSymbol inverseMetric * C (nativeAmplitude p k t z i) -
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun j => C (nativeAmplitude p k t z j))) * TauCeti.raisedCovector inverseMetric i) = 0
  rw [map_sub, map_mul, map_mul, symbol_null, symbol_transverse]
  simp

/-- The imported symbol's gauge kernel acts on this particular evaluated
native representative. This does not introduce an off-shell gauge symmetry
of the underlying nonlinear lattice. -/
theorem native_symbol_gauge_shift (p : ApprovedLight.Probe) (k t z r : ℝ) :
    residual k ((fun i => C (nativeAmplitude p k t z i)) +
      (C r : MvPolynomial (Fin 4) ℝ) • TauCeti.raisedCovector inverseMetric) = 0 := by
  unfold residual
  rw [Matrix.mulVec_add, Matrix.mulVec_smul,
    TauCeti.maxwellSymbol_mulVec_raisedCovector, smul_zero, add_zero]
  exact native_symbol_kernel p k t z

/-- The independent left-symbol identity also annihilates the imported
operator for all polynomial amplitudes, at these native metric coefficients.
It is the comparison operator's identity, not a native local gauge law. -/
theorem comparison_noether_identity :
    (X : Fin 4 → MvPolynomial (Fin 4) ℝ) ᵥ* TauCeti.maxwellSymbol inverseMetric = 0 :=
  TauCeti.X_vecMul_maxwellSymbol inverseMetric

/-- Nonzero potential and independently observed electric field on the same
prepared right-handed mode (unit axial wave number at phase zero). -/
theorem native_symbol_nonzero :
    nativeAmplitude ApprovedLight.Probe.right 1 0 0 1 = 1 ∧
      0 < electricField ApprovedLight.Probe.right 1 0 0 1 := by
  constructor
  · simp [nativeAmplitude, potential, potentialProfile, phase, profile, Corkscrew.field]
  · simp [electricField, tangent, ApprovedLight.Probe.hand, ApprovedLight.Probe.rightHand]

/-- The native history, its face-difference limits, its potential derivatives,
and the independently evaluated symbol refer to one and the same prepared
axial family. There is no assertion of arbitrary interacting covariance. -/
theorem native_history_to_independent_symbol (p : ApprovedLight.Probe) (k t z : ℝ) :
    Stage1.FreelyEvolves h (Corkscrew.history 1 p.hand (Real.sqrt 360) k (phaseAdvance k)) ∧
      (∀ j, MeasuredFields p k t z j) ∧
      (∀ j, -deriv (fun s => potential p k s z j) t = electricField p k t z j) ∧
      axialCurl (potential p k t) z = magneticField p k t z ∧
      residual k (fun i => C (nativeAmplitude p k t z i)) = 0 := by
  exact ⟨propagating_family k p, measured_fields p k t z,
    (potential_observations p k t z).1, (potential_observations p k t z).2,
    native_symbol_kernel p k t z⟩

/-- Use the same native longitudinally uniform profile with an independently
varied temporal rate. This exposes the exact off-dispersion failure rather
than merely asserting that two already-vanishing expressions coincide. -/
def trialPhase (ω k t z : ℝ) : ℝ := k*z - ω*t

/-- The electric field of the independent-frequency axial prepared trial wave. -/
def trialE (p : ApprovedLight.Probe) (ω k t z : ℝ) (j : Fin 3) : ℝ :=
  ω * tangent p j (trialPhase ω k t z)

/-- The magnetic field of the independent-frequency axial prepared trial wave. -/
def trialB (p : ApprovedLight.Probe) (ω k t z : ℝ) : Fin 3 → ℝ :=
  ![-k*tangent p 1 (trialPhase ω k t z),k*tangent p 0 (trialPhase ω k t z),0]

/-- The axial trial wave covector with independently varied frequency and momentum. -/
def trialCovector (ω k : ℝ) : Fin 4 → ℝ := ![-ω,0,0,k]

/-- The four-potential of the axial prepared trial field. -/
def trialAmplitude (p : ApprovedLight.Probe) (ω k t z : ℝ) : Fin 4 → ℝ :=
  ![0,potentialProfile p (trialPhase ω k t z) 0,
      potentialProfile p (trialPhase ω k t z) 1,
      potentialProfile p (trialPhase ω k t z) 2]

private theorem tangent_trial_deriv (p : ApprovedLight.Probe) (j : Fin 3) (θ : ℝ) :
    HasDerivAt (tangent p j) (-potentialProfile p θ j) θ := by
  unfold tangent
  fin_cases j
  · have hn : HasDerivAt (fun x : ℝ => -Real.sin x) (-Real.cos θ) θ := (Real.hasDerivAt_sin θ).neg
    simpa [potentialProfile,profile,Corkscrew.field,-Complex.ofReal_cos] using hn
  · simpa [tangent,potentialProfile,profile,Corkscrew.field,-Complex.ofReal_sin,neg_mul]
      using (Real.hasDerivAt_cos θ).const_mul p.hand
  · simpa [tangent,potentialProfile,profile,Corkscrew.field] using hasDerivAt_const θ (0:ℝ)

private theorem trial_T (p : ApprovedLight.Probe) (ω k t z a : ℝ) (j : Fin 3) :
    deriv (fun s => a*tangent p j (k*z-ω*s)) t =
      a*(potentialProfile p (trialPhase ω k t z) j * ω) := by
  have hu := ((hasDerivAt_id' t).const_mul ω).const_sub (k*z)
  have ht := (((tangent_trial_deriv p j (trialPhase ω k t z)).comp t hu).const_mul a).deriv
  simpa [Function.comp_def, trialPhase, mul_one, neg_mul_neg] using ht

private theorem trial_Z (p : ApprovedLight.Probe) (ω k t z a : ℝ) (j : Fin 3) :
    deriv (fun s => a*tangent p j (k*s-ω*t)) z =
      a*(-potentialProfile p (trialPhase ω k t z) j * k) := by
  have hu := ((hasDerivAt_id' z).const_mul k).sub_const (ω*t)
  have hz := (((tangent_trial_deriv p j (trialPhase ω k t z)).comp z hu).const_mul a).deriv
  simpa [Function.comp_def, trialPhase, mul_one] using hz

/-- The three homogeneous/constraint equations follow directly from the
potential-derived transverse profile without imposing the wave dispersion. -/
theorem trial_constraint_and_bianchi (p : ApprovedLight.Probe) (ω k t z : ℝ) :
    deriv (fun s => trialE p ω k t s 2) z = 0 ∧
    deriv (fun s => trialB p ω k t s 2) z = 0 ∧
    (∀ j, deriv (fun s => trialB p ω k s z j) t =
      -axialCurl (trialE p ω k t) z j) := by
  refine ⟨by simp [trialE,tangent],by simp [trialB],?_⟩
  intro j
  fin_cases j <;> simp [trialE,trialB,trialPhase,axialCurl,trial_T,trial_Z] <;> ring

/-- The fourth differential residual is the exact detuning times the spatial
potential, including its identically-zero longitudinal component. -/
theorem trial_ampere_residual (p : ApprovedLight.Probe) (ω k t z : ℝ) (j : Fin 3) :
    deriv (fun s => trialE p ω k s z j) t - 12 * axialCurl (trialB p ω k t) z j =
      (ω^2 - 12*k^2)*potentialProfile p (trialPhase ω k t z) j := by
  fin_cases j <;> simp [trialE,trialB,trialPhase,axialCurl,trial_T,trial_Z,
    potentialProfile_longitudinal] <;> ring

/-- The evaluated independent Maxwell operator equals exactly the same
polynomial detuning for arbitrary frequency and wavenumber. -/
theorem trial_symbol_residual (p : ApprovedLight.Probe) (ω k t z : ℝ) (i : Fin 4) :
    MvPolynomial.eval (trialCovector ω k)
      ((TauCeti.maxwellSymbol inverseMetric *ᵥ
        (fun j => C (trialAmplitude p ω k t z j))) i) =
      (ω^2 - 12*k^2) * trialAmplitude p ω k t z i := by
  rw [TauCeti.maxwellSymbol_mulVec]
  change MvPolynomial.eval (trialCovector ω k)
    (TauCeti.waveSymbol inverseMetric * C (trialAmplitude p ω k t z i) -
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun j => C (trialAmplitude p ω k t z j))) * TauCeti.raisedCovector inverseMetric i) = _
  rw [map_sub,map_mul,map_mul]
  have hn : MvPolynomial.eval (trialCovector ω k) (TauCeti.waveSymbol inverseMetric) =
      ω^2 - 12*k^2 := by
    simp [TauCeti.waveSymbol_def,inverseMetric,trialCovector,Fin.sum_univ_four]
    ring
  have ht : MvPolynomial.eval (trialCovector ω k)
      ((X : Fin 4 → MvPolynomial (Fin 4) ℝ) ⬝ᵥ
        (fun j => C (trialAmplitude p ω k t z j))) = 0 := by
    simp [dotProduct,Fin.sum_univ_four,trialCovector,trialAmplitude,potentialProfile_longitudinal]
  rw [hn,ht]
  simp

/-- All four axial source-free differential laws on the profile are equivalent
pointwise to the independently evaluated symbol kernel, for arbitrary ω,k.
The native history supplies the on-shell dispersion, not an assumption of the
four laws. This is not a field-space extremum outside the axial profile. -/
theorem trial_symbol_iff_vacuum_laws (p : ApprovedLight.Probe) (ω k t z : ℝ) :
    (∀ i : Fin 4, MvPolynomial.eval (trialCovector ω k)
      ((TauCeti.maxwellSymbol inverseMetric *ᵥ
        (fun j => C (trialAmplitude p ω k t z j))) i) = 0) ↔
    (deriv (fun s => trialE p ω k t s 2) z = 0 ∧
      deriv (fun s => trialB p ω k t s 2) z = 0 ∧
      (∀ j, deriv (fun s => trialB p ω k s z j) t = -axialCurl (trialE p ω k t) z j) ∧
      (∀ j, deriv (fun s => trialE p ω k s z j) t = 12 * axialCurl (trialB p ω k t) z j)) := by
  obtain ⟨he,hb,hf⟩ := trial_constraint_and_bianchi p ω k t z
  constructor
  · intro hs
    refine ⟨he,hb,hf,?_⟩
    intro j
    have hi (i : Fin 4) := hs i
    fin_cases j
    · have hh := hi 1
      rw [trial_symbol_residual] at hh
      change (ω^2 - 12*k^2)*potentialProfile p (trialPhase ω k t z) 0 = 0 at hh
      have ha := trial_ampere_residual p ω k t z 0
      rw [hh] at ha
      exact sub_eq_zero.mp ha
    · have hh := hi 2
      rw [trial_symbol_residual] at hh
      change (ω^2 - 12*k^2)*potentialProfile p (trialPhase ω k t z) 1 = 0 at hh
      have ha := trial_ampere_residual p ω k t z 1
      rw [hh] at ha
      exact sub_eq_zero.mp ha
    · have ha := trial_ampere_residual p ω k t z 2
      rw [potentialProfile_longitudinal, mul_zero] at ha
      exact sub_eq_zero.mp ha
  · rintro ⟨_,_,_,ha⟩ i
    rw [trial_symbol_residual]
    fin_cases i
    · simp [trialAmplitude]
    · have h := trial_ampere_residual p ω k t z 0
      rw [ha 0,sub_self] at h
      simpa [trialAmplitude] using h.symm
    · have h := trial_ampere_residual p ω k t z 1
      rw [ha 1,sub_self] at h
      simpa [trialAmplitude] using h.symm
    · simp [trialAmplitude,potentialProfile_longitudinal]

/-- Off-shell witness: the same profile with k=0, ω=1 has nonzero imported
residual at phase zero; the equivalence is not vacuous. -/
theorem trial_offshell_nonzero :
    MvPolynomial.eval (trialCovector 1 0)
      ((TauCeti.maxwellSymbol inverseMetric *ᵥ
        (fun j => C (trialAmplitude ApprovedLight.Probe.right 1 0 0 0 j))) 1) = 1 := by
  rw [trial_symbol_residual]
  norm_num [trialAmplitude,trialPhase,potentialProfile,profile,Corkscrew.field]


/-- The four differential laws for the actual native prepared history now also
follow via the independent symbol calculation, rather than invoking the old
native continuum Maxwell theorem. -/
theorem native_symbol_implies_four_laws (p : ApprovedLight.Probe) (k t z : ℝ) :
    ContinuumMaxwell p k t z := by
  apply (trial_symbol_iff_vacuum_laws p (Real.sqrt 12*k) k t z).mp
  intro i
  have h := congrFun (native_symbol_kernel p k t z) i
  simpa [residual, covector, trialCovector, nativeAmplitude, trialAmplitude,
    potential, phase, trialPhase, neg_mul] using h

end
end LeanEinstein.Stage2.CorkscrewMaxwell.TauCetiComparison
