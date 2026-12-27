/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanTunnelingDerivation. -/
module

public import LeanPool.C19Tunneling.Background
public import LeanPool.C19Tunneling.SpatialUniqueness

/-! # An exact populated homogeneous lead for the spatial obstruction -/

@[expose] public section
namespace Tunneling

noncomputable section

open LeanEinstein.Stage1.InfiniteDynamics
open scoped ComplexConjugate

/-- A quarter-turn spatial wave with constant modulus A. -/
def outgoingWave (A : ℝ) : Profile := fun i => (A : ℂ) * Complex.I ^ i

theorem outgoing_successor (A : ℝ) (i : ℤ) :
    outgoingWave A (i + 1) = Complex.I * outgoingWave A i := by
  unfold outgoingWave
  rw [zpow_add₀ Complex.I_ne_zero, zpow_one]
  ring

theorem outgoing_predecessor (A : ℝ) (i : ℤ) :
    outgoingWave A (i - 1) = -Complex.I * outgoingWave A i := by
  have h := outgoing_successor A (i - 1)
  rw [show i - 1 + 1=i by omega] at h
  linear_combination Complex.I * h + outgoingWave A (i - 1) * Complex.I_mul_I

theorem outgoing_amplitude (A : ℝ) (i : ℤ) : Complex.normSq (outgoingWave A i) = A ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [outgoingWave, norm_zpow, sq_abs]

theorem outgoing_weighted_difference (A R : ℝ) (i : ℤ) :
    lineLap (weighted (outgoingWave A) (fun _ => (R : ℂ))) i =
      24 * (R : ℂ) * outgoingWave A i := by
  simp only [lineLap, weighted, outgoing_successor, outgoing_predecessor]
  ring

/-- R and A are balanced by the same action, including the area contribution
to the regulator force. The quarter-turn is a spatial phase only. -/
theorem outgoing_profile (R A : ℝ)
    (balance : wellSlope (R ^ 2) + (1 + 24 / 361) * A ^ 2 = 0) :
    HarmonicProfile ((1 + 24 / 361) * R ^ 2 + A ^ 2) (outgoingWave A) (fun _ => R) := by
  intro i
  have hb := congrArg (fun x : ℝ => (x : ℂ)) balance
  push_cast at hb
  constructor
  · simp only [matterGrad, Complex.normSq_ofReal, outgoing_amplitude, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.conj_ofReal, outgoing_weighted_difference]
    ring
  · simp only [regulatorGrad, Complex.normSq_ofReal, outgoing_amplitude, Complex.ofReal_add,
      Complex.ofReal_pow, outgoing_weighted_difference]
    rw [show R * R = R ^ 2 by ring]
    have hn := Complex.mul_conj (outgoingWave A i)
    rw [outgoing_amplitude, Complex.ofReal_pow] at hn
    unfold lineLap
    linear_combination (R : ℂ) * hb + (24 / 361) * (R : ℂ) * hn

/-- Matter density selected by the homogeneous reciprocal chi balance at radius 18. -/
def leadDensity : ℝ := -wellSlope (18 ^ 2) / (1 + 24 / 361)

/-- The nonnegative square root of the exact homogeneous lead density. -/
def leadAmplitude : ℝ := Real.sqrt leadDensity

/-- Centered squared frequency of the populated lead. -/
def leadRate : ℝ := (1 + 24 / 361) * 18 ^ 2 + leadDensity

theorem lead_exists :
    0 < leadDensity ∧ HarmonicProfile leadRate (outgoingWave leadAmplitude) (fun _ => 18) := by
  have h : 0 < leadDensity := by norm_num [leadDensity, wellSlope]
  refine ⟨h, ?_⟩
  have hs := Real.sq_sqrt h.le
  convert outgoing_profile 18 leadAmplitude ?_ using 1
  · unfold leadRate leadAmplitude
    rw [hs]
  · unfold leadAmplitude
    rw [hs]
    unfold leadDensity
    field_simp
    ring

/-- The lead has nonzero material density and nonzero native phase flow. -/
theorem lead_density_and_phase (i : ℤ) :
    Complex.normSq (outgoingWave leadAmplitude i) = leadDensity ∧
    (conj (outgoingWave leadAmplitude i) * outgoingWave leadAmplitude (i + 1)).im =
      leadDensity := by
  have hs := Real.sq_sqrt lead_exists.1.le
  have hn : Complex.normSq (outgoingWave leadAmplitude i) = leadDensity := by
    rw [outgoing_amplitude]
    exact hs
  refine ⟨hn, ?_⟩
  rw [outgoing_successor, show conj (outgoingWave leadAmplitude i) *
    (Complex.I * outgoingWave leadAmplitude i) =
      Complex.I * (outgoingWave leadAmplitude i * conj (outgoingWave leadAmplitude i)) by ring,
    Complex.mul_conj, hn]
  simp [Complex.mul_im]

theorem harmonic_scale {z : ℂ} (hz : Complex.normSq z = 1) {p a : Profile} {freqSq : ℝ}
    (h : HarmonicProfile freqSq p a) : HarmonicProfile freqSq (scale z p) a := by
  intro i
  rw [unit_matter_phase hz, unit_regulator_phase hz, (h i).1, (h i).2]
  unfold scale
  constructor
  · ring
  · rfl

/-- The populated homogeneous lead rotated by one unit temporal phase per layer. -/
def populatedHistory (z : ℂ) (n : ℕ) : Field :=
  planarState (scale (z ^ n) (outgoingWave leadAmplitude)) (fun _ => 18)

theorem populated_history_step {h : ℝ} (hh : h ≠ 0) {z : ℂ} (hz : Complex.normSq z = 1)
    (rate : z + conj z = 2 - (h : ℂ) ^ 2 * (leadRate : ℂ)) (n : ℕ) :
    next h (populatedHistory z n) (populatedHistory z (n + 1)) = populatedHistory z (n + 2) := by
  have unitNow : Complex.normSq (z ^ (n + 1)) = 1 := by simp [hz]
  let p := outgoingWave leadAmplitude
  have stepExact := (harmonic_step_iff hh rate (scale (z ^ (n + 1)) p) (fun _ => 18)).mpr
    (harmonic_scale unitNow lead_exists.2)
  have hu : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj, hz, Complex.ofReal_one]
  have previous : scale (conj z) (scale (z ^ (n + 1)) p) = scale (z ^ n) p := by
    funext i
    simp only [scale, pow_succ]
    rw [show conj z * (z ^ n * z * p i) = (conj z * z) * (z ^ n * p i) by ring, hu, one_mul]
  have following : scale z (scale (z ^ (n + 1)) p) = scale (z ^ (n + 2)) p := by
    funext i
    simp only [scale, pow_succ]
    ring
  rw [previous, following] at stepExact
  exact stepExact

theorem sharp_lead_obstruction (p a : Profile) (i : ℤ)
    (actual : HarmonicProfile leadRate p a) (nonzero : ∀ j, a j ≠ 0)
    (here : SamePlane p a (outgoingWave leadAmplitude) (fun _ => 18) i)
    (next : SamePlane p a (outgoingWave leadAmplitude) (fun _ => 18) (i + 1)) :
    ∀ j : ℤ, a j = 18 :=
  no_exact_lead_splice actual lead_exists.2 nonzero i here next

end

end Tunneling
