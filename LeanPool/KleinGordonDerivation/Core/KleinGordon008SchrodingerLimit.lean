/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon007Certificate

/-! # Positive-frequency low-momentum envelope limit -/

@[expose] public section

namespace KleinGordonFormal

noncomputable section
open Filter
open scoped Topology

/-!
The Schrödinger limit is taken from the positive-frequency Klein--Gordon
branch already derived from the Paper 45 v40.5 action.  No independent mass
shell is assumed here.
-/

/-- Squared spatial kinetic contribution of a continuum wave vector. -/
def modeKineticSq (k : WaveVector) : ℝ := speedSq * waveNormSq k

/-- Positive-frequency energy after subtracting the rest frequency. -/
def restEnvelopeEnergy (q : ℝ) : ℝ :=
  Real.sqrt (square chi0 + q) - chi0

/-- Leading low-momentum Schrödinger energy as a function of kinetic square. -/
def schrodingerEnergyFromQ (q : ℝ) : ℝ := q / (2 * chi0)

/-- Exact remainder after separating the Schrödinger energy term. -/
def schrodingerRemainderFromQ (q : ℝ) : ℝ :=
  -(q ^ 2) /
    (2 * chi0 * (Real.sqrt (square chi0 + q) + chi0) ^ 2)

theorem chi0_pos : 0 < chi0 := by norm_num [chi0]

theorem mode_kinetic_nonnegative (k : WaveVector) : 0 ≤ modeKineticSq k := by
  rw [modeKineticSq, c19_speed_squared, waveNormSq]
  positivity

theorem rest_envelope_rationalized (q : ℝ) (hq : 0 ≤ q) :
    restEnvelopeEnergy q = q / (Real.sqrt (square chi0 + q) + chi0) := by
  have harg : 0 ≤ square chi0 + q := by
    unfold square
    exact add_nonneg (mul_self_nonneg chi0) hq
  have hsquare : (Real.sqrt (square chi0 + q)) ^ 2 = square chi0 + q :=
    Real.sq_sqrt harg
  have hdenom : Real.sqrt (square chi0 + q) + chi0 ≠ 0 := by
    have hsqrt := Real.sqrt_nonneg (square chi0 + q)
    nlinarith [chi0_pos]
  unfold restEnvelopeEnergy
  field_simp [hdenom]
  unfold square at hsquare ⊢
  nlinarith

theorem rest_envelope_exact_schrodinger_split (q : ℝ) (hq : 0 ≤ q) :
    restEnvelopeEnergy q =
      schrodingerEnergyFromQ q + schrodingerRemainderFromQ q := by
  rw [rest_envelope_rationalized q hq]
  unfold schrodingerEnergyFromQ schrodingerRemainderFromQ
  have hdenom : Real.sqrt (square chi0 + q) + chi0 ≠ 0 := by
    have hsqrt := Real.sqrt_nonneg (square chi0 + q)
    nlinarith [chi0_pos]
  have hsquare : (Real.sqrt (square chi0 + q)) ^ 2 = square chi0 + q := by
    exact Real.sq_sqrt (by
      unfold square
      exact add_nonneg (mul_self_nonneg chi0) hq)
  field_simp [hdenom, ne_of_gt chi0_pos]
  unfold square at hsquare ⊢
  nlinarith

theorem schrodinger_remainder_bound_from_action (q : ℝ) (hq : 0 ≤ q) :
    |schrodingerRemainderFromQ q| ≤ q ^ 2 / (8 * chi0 ^ 3) := by
  unfold schrodingerRemainderFromQ
  have hroot : chi0 ≤ Real.sqrt (square chi0 + q) := by
    have harg : 0 ≤ square chi0 + q := by
      unfold square
      exact add_nonneg (mul_self_nonneg chi0) hq
    have hsquare := Real.sq_sqrt harg
    have hsqrt := Real.sqrt_nonneg (square chi0 + q)
    unfold square at harg hsquare hsqrt ⊢
    nlinarith [chi0_pos]
  have hplus : 0 < Real.sqrt (square chi0 + q) + chi0 := by
    nlinarith [chi0_pos]
  have hleft : 0 < 2 * chi0 * (Real.sqrt (square chi0 + q) + chi0) ^ 2 := by
    exact mul_pos (mul_pos (by norm_num) chi0_pos) (pow_pos hplus 2)
  have hright : 0 < 8 * chi0 ^ 3 :=
    mul_pos (by norm_num) (pow_pos chi0_pos 3)
  have hsum : 2 * chi0 ≤ Real.sqrt (square chi0 + q) + chi0 := by
    linarith
  have hsq : (2 * chi0) ^ 2 ≤
      (Real.sqrt (square chi0 + q) + chi0) ^ 2 := by
    nlinarith [sq_nonneg ((Real.sqrt (square chi0 + q) + chi0) - 2 * chi0)]
  have hdenomOrder : 8 * chi0 ^ 3 ≤
      2 * chi0 * (Real.sqrt (square chi0 + q) + chi0) ^ 2 := by
    calc
      8 * chi0 ^ 3 = 2 * chi0 * (2 * chi0) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (by norm_num) chi0_pos.le)
  rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg q), abs_of_pos hleft]
  apply (div_le_div_iff₀ hleft hright).2
  exact mul_le_mul_of_nonneg_left hdenomOrder (sq_nonneg q)

/-- Positive-frequency branch of the v40.5 Klein--Gordon dispersion. -/
def v405PositiveFrequency (k : WaveVector) : ℝ := continuumFrequency true k

/-- Positive-frequency branch after removing the native rest frequency. -/
def v405RestEnvelopeFrequency (k : WaveVector) : ℝ :=
  v405PositiveFrequency k - chi0

theorem v405_positive_frequency_from_action (k : WaveVector) :
    v405PositiveFrequency k = Real.sqrt (square chi0 + modeKineticSq k) := by
  simp [v405PositiveFrequency, continuumFrequency,
    (sampled_energy_limit k).limUnder_eq, limitingEnergySq, modeKineticSq]

theorem v405_rest_envelope_exact (k : WaveVector) :
    v405RestEnvelopeFrequency k =
      schrodingerEnergyFromQ (modeKineticSq k) +
        schrodingerRemainderFromQ (modeKineticSq k) := by
  rw [v405RestEnvelopeFrequency, v405_positive_frequency_from_action]
  exact rest_envelope_exact_schrodinger_split _ (mode_kinetic_nonnegative k)

theorem v405_rest_envelope_error (k : WaveVector) :
    |v405RestEnvelopeFrequency k - schrodingerEnergyFromQ (modeKineticSq k)| ≤
      modeKineticSq k ^ 2 / (8 * chi0 ^ 3) := by
  rw [v405_rest_envelope_exact]
  simp only [add_sub_cancel_left]
  exact schrodinger_remainder_bound_from_action _ (mode_kinetic_nonnegative k)

theorem waveNormSq_scale (h : ℝ) (k : WaveVector) :
    waveNormSq (scaleWave h k) = h ^ 2 * waveNormSq k := by
  unfold waveNormSq scaleWave
  ring

theorem modeKineticSq_scale (h : ℝ) (k : WaveVector) :
    modeKineticSq (scaleWave h k) = h ^ 2 * modeKineticSq k := by
  rw [modeKineticSq, waveNormSq_scale, modeKineticSq]
  ring

/-- Rest-removed frequency in the slow-time low-momentum scaling. -/
def scaledEnvelopeFrequency (h : ℝ) (k : WaveVector) : ℝ :=
  v405RestEnvelopeFrequency (scaleWave h k) / h ^ 2

/-- Fourier symbol of the limiting free Schrödinger operator. -/
def schrodingerSymbol (k : WaveVector) : ℝ :=
  modeKineticSq k / (2 * chi0)

theorem scaled_envelope_error (h : ℝ) (k : WaveVector) (hh : h ≠ 0) :
    |scaledEnvelopeFrequency h k - schrodingerSymbol k| ≤
      h ^ 2 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3) := by
  have hbase := v405_rest_envelope_error (scaleWave h k)
  have hp : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [modeKineticSq_scale] at hbase
  unfold schrodingerEnergyFromQ at hbase
  unfold scaledEnvelopeFrequency schrodingerSymbol
  rw [show v405RestEnvelopeFrequency (scaleWave h k) / h ^ 2 -
      modeKineticSq k / (2 * chi0) =
      (v405RestEnvelopeFrequency (scaleWave h k) -
        (h ^ 2 * modeKineticSq k) / (2 * chi0)) / h ^ 2 by
        field_simp [hh, ne_of_gt chi0_pos],
    abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  calc
    |v405RestEnvelopeFrequency (scaleWave h k) -
        h ^ 2 * modeKineticSq k / (2 * chi0)|
        ≤ (h ^ 2 * modeKineticSq k) ^ 2 / (8 * chi0 ^ 3) := hbase
    _ = h ^ 4 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3) := by ring
    _ = (h ^ 2 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3)) * h ^ 2 := by ring

theorem scaled_envelope_tends_to_schrodinger (k : WaveVector) :
    Tendsto (fun h => scaledEnvelopeFrequency h k) (𝓝[≠] 0)
      (𝓝 (schrodingerSymbol k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    simpa [Real.norm_eq_abs] using scaled_envelope_error h k hh
  · have hc : Continuous (fun h : ℝ =>
        h ^ 2 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3)) := by fun_prop
    have ht : Tendsto (fun h : ℝ =>
        h ^ 2 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3)) (𝓝 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun h : ℝ =>
          h ^ 2 * modeKineticSq k ^ 2 / (8 * chi0 ^ 3)) 0 := hc.continuousAt
      simpa [chi0] using hc0.tendsto
    exact ht.mono_left inf_le_left

theorem schrodinger_coefficient_native : speedSq / (2 * chi0) = 6 / 19 := by
  norm_num [c19_speed_squared, chi0]

end
end KleinGordonFormal
