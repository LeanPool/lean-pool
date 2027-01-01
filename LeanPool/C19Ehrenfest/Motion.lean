/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Ehrenfest.Phase

/-! # Same-packet exact lattice motion -/

@[expose] public section

namespace Ehrenfest

noncomputable section

open Stage1Native.SharedAction MeasureTheory
open scoped ComplexConjugate

/-- Integrated spectral weight. Parseval equates this to native intensity. -/
def weight (F : Spectrum) : ℝ := ∫ x : Torus, Complex.normSq (F x)

/-- Mean of an integrable spectral observable on the normalized packet. -/
def mean (F : Spectrum) (g : Torus → ℝ) : ℝ :=
  (∫ x : Torus, Complex.normSq (F x) * g x) / weight F

/-- Center formed with the actual position on the infinite lattice. -/
def center (a : Fin 3) (f : ScalarField) : ℝ := firstMoment a f / mass f

/-- Calibrated momentum readout from the actual bond phase current. -/
def meanMomentum (a : Fin 3) (f : ScalarField) : ℝ := totalMomentum a f / mass f

theorem packet_mass_fixed (dt : ℝ) (hs : StableStep dt) (F : Spectrum) (n : ℕ) :
    mass (packetAt dt F n) = weight F := by
  unfold packetAt weight
  rw [synthesis_mass]
  simp_rw [spectrum_mass_fixed dt F hs]

/-- The momentum readout is invariant at every integer layer of the native
centered update. -/
theorem lattice_momentum_conserved (dt : ℝ) (hs : StableStep dt) (F : Spectrum)
    (a : Fin 3) (n : ℕ) :
    meanMomentum a (packetAt dt F n) = mean F (momentumSymbol a) := by
  rw [meanMomentum, packet_mass_fixed dt hs F, packetAt, synthesis_momentum]
  simp_rw [spectrum_mass_fixed dt F hs]
  rfl

private theorem conj_mul_eq_normSq (z : ℂ) : conj z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

theorem position_density_increment (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (S : AxisSmooth a F) (n : ℕ) (x : Torus) :
    (conj (spectrumAt dt F n x) * positionSpectrum (spectrumAtSmooth dt hs S n) x).re =
      (conj (F x) * positionSpectrum S x).re +
        (n : ℝ) * dt * (Complex.normSq (F x) * velocity dt a x) := by
  let Q := timeRoot dt (energySq x) ^ n
  have hQ : conj Q * Q = 1 := by
    rw [conj_mul_eq_normSq]
    simp [Q, map_pow, (timeRoot_laws dt (energySq x) (rate_nonneg dt hs x)).1]
  have hp : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h :
      conj (Q * F x) * ((Complex.I / (2 * Real.pi : ℝ)) *
        (Q * (S.slope x - Complex.I * ((2 * Real.pi * dt * n * velocity dt a x : ℝ) : ℂ) * F x))) =
      conj (F x) * ((Complex.I / (2 * Real.pi : ℝ)) * S.slope x) +
        ((n : ℝ) * dt * (Complex.normSq (F x) * velocity dt a x) : ℝ) := by
    rw [map_mul]
    rw [show conj Q * conj (F x) * ((Complex.I / (2 * Real.pi : ℝ)) *
        (Q * (S.slope x - Complex.I * ((2 * Real.pi * dt * n * velocity dt a x : ℝ) : ℂ) * F x))) =
      (conj Q * Q) * (conj (F x) * ((Complex.I / (2 * Real.pi : ℝ)) *
        (S.slope x -
          Complex.I * ((2 * Real.pi * dt * n * velocity dt a x : ℝ) : ℂ) * F x))) by ring,
      hQ, one_mul]
    have hn := conj_mul_eq_normSq (F x)
    push_cast
    field_simp
    linear_combination
      (-(2 * (Real.pi : ℂ) * (dt : ℂ) * n * (velocity dt a x : ℂ)) *
        conj (F x) * F x) * Complex.I_sq +
      (2 * (Real.pi : ℂ) * (dt : ℂ) * n * (velocity dt a x : ℂ)) * hn
  have hre := congrArg Complex.re h
  simpa [spectrumAt, positionSpectrum, spectrumAtSmooth, propagatedSlope, Q, smul_eq_mul] using hre

/-- The exact unnormalized first moment is affine on native time steps. -/
theorem lattice_first_moment (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (S : AxisSmooth a F) (n : ℕ) :
    firstMoment a (packetAt dt F n) =
      firstMoment a (synthesis F) + (n : ℝ) * dt *
        (∫ x : Torus, Complex.normSq (F x) * velocity dt a x) := by
  have hleft :
      Integrable (fun x : Torus => (conj (F x) * positionSpectrum S x).re) :=
    continuous_integrable (Complex.continuous_re.comp ((Complex.continuous_conj.comp
      F.continuous).mul (positionSpectrum S).continuous))
  have hright : Integrable (fun x : Torus => Complex.normSq (F x) * velocity dt a x) :=
    continuous_integrable ((Complex.continuous_normSq.comp F.continuous).mul
      (continuous_velocity dt hs a))
  unfold packetAt
  rw [synthesis_firstMoment (spectrumAtSmooth dt hs S n), synthesis_firstMoment S]
  simp_rw [position_density_increment dt hs S n]
  rw [integral_add hleft (hright.const_mul _), integral_const_mul]

/-- Exact lattice Ehrenfest law on integer layers for the free transverse
positive-frequency branch. The velocity is derived from the characteristic
root, and the center and momentum use literal sites and bonds. -/
theorem lattice_motion (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (S : AxisSmooth a F) (n : ℕ) :
    center a (packetAt dt F n) =
      center a (packetAt dt F 0) + (n : ℝ) * dt * mean F (velocity dt a) := by
  have hz : packetAt dt F 0 = synthesis F := by
    apply congrArg synthesis
    ext x
    simp [spectrumAt]
  unfold center
  rw [packet_mass_fixed dt hs F n, packet_mass_fixed dt hs F 0,
    lattice_first_moment dt hs S n, hz, add_div]
  simp only [mean, mul_div_assoc]

/-- The centroid has no acceleration on any free layer in its domain. -/
theorem free_second_difference (dt : ℝ) (hs : StableStep dt) {a : Fin 3}
    {F : Spectrum} (S : AxisSmooth a F) (n : ℕ) :
    center a (packetAt dt F (n + 2)) - 2 * center a (packetAt dt F (n + 1)) +
      center a (packetAt dt F n) = 0 := by
  rw [lattice_motion dt hs S (n + 2), lattice_motion dt hs S (n + 1),
    lattice_motion dt hs S n]
  push_cast
  ring

/-- A genuine nonzero spectral packet pays positive quadratic onsite energy
in the exact action tangent. This contribution is present even when the
constant background has zero potential and no pre-existing matter. -/
def onsiteEnergy (f : ScalarField) : ℝ :=
  (LeanEinstein.V37Substrate.chi0 ^ 2 / 2) * mass f

theorem packet_onsite_energy_positive (dt : ℝ) (hs : StableStep dt) (F : Spectrum)
    (hF : 0 < weight F) (n : ℕ) :
    0 < onsiteEnergy (packetAt dt F n) := by
  rw [onsiteEnergy, packet_mass_fixed dt hs F n]
  exact mul_pos (by norm_num [LeanEinstein.V37Substrate.chi0]) hF

end

end Ehrenfest
