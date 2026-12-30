/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153PhysicalCurvature
/-! # The actual Fourier experiment at the moving witnessing frequency -/

@[expose] public section

noncomputable section
open scoped lp NNReal Topology
open Filter

namespace C153.SharpWitness

open IntegerSmoothing FastSmoothing SlowParity FastDefect

/-- Imaginary logarithm of the witnessing frequency kₙ = sqrt(2/(V n)).
It is always purely imaginary, including the harmless value at n = 0. -/
def witnessX (s : ℝ≥0) (n : ℕ) : ℂ :=
  (Real.sqrt (2 / varianceRate s / (n : ℝ)) : ℂ) * Complex.I

/-- The actual unit-circle Fourier point used in the lower bound. -/
def witnessZ (s : ℝ≥0) (n : ℕ) : ℂ := Complex.exp (witnessX s n)

@[simp] theorem witnessZ_norm (s : ℝ≥0) (n : ℕ) : ‖witnessZ s n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem witnessX_nhdsNE {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (witnessX s) atTop (𝓝[≠] 0) := by
  have h₀ : Tendsto (fun n : ℕ ↦ 2 / varianceRate s / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp h₀)
  rw [Real.sqrt_zero] at hsqrt
  have hc := (Complex.continuous_ofReal.continuousAt.tendsto.comp hsqrt).mul_const Complex.I
  rw [Complex.ofReal_zero, zero_mul] at hc
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < 2 / varianceRate s / (n : ℝ) := by positivity [varianceRate_pos hs]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne') Complex.I_ne_zero

theorem witnessZ_limit (s : ℝ≥0) (hs : 0 < s) :
    Tendsto (witnessZ s) atTop (𝓝 1) := by
  unfold witnessZ
  have h := (witnessX_nhdsNE hs).mono_right nhdsWithin_le_nhds |>.cexp
  simpa only [Complex.exp_zero] using h

theorem witnessX_scale {s : ℝ≥0} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    (n : ℂ) * witnessX s n ^ 2 = -(2 / (varianceRate s : ℂ)) := by
  have h := varianceRate_pos hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : 0 ≤ 2 / varianceRate s / (n : ℝ) := by positivity
  unfold witnessX
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hr]
  push_cast
  have hc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hc]

private theorem scaled_coefficient {s : ℝ≥0} (hs : 0 < s) {g : ℂ → ℂ} {c : ℂ}
    (hg : Tendsto (fun x : ℂ ↦ g x / x ^ 2) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * g (witnessX s n)) atTop
      (𝓝 (-(2 / (varianceRate s : ℂ)) * c)) := by
  have he := (hg.comp (witnessX_nhdsNE hs)).const_mul (-(2 / (varianceRate s : ℂ)))
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : 0 < n := by omega
  have hn'' : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hx : witnessX s n ≠ 0 := by
    unfold witnessX
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2
      (by positivity [varianceRate_pos hs])).ne') Complex.I_ne_zero
  rw [← witnessX_scale hs hn']
  dsimp only [Function.comp_apply]
  field_simp [hx]

/-- The phase-centered principal exponent gives −1 at the chosen scale. -/
theorem witness_dominant_exponent {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) *
      (jointLead s (witnessZ s n) - (drift s : ℂ) * witnessX s n)) atTop (𝓝 (-1)) := by
  have h := scaled_coefficient hs (jointLead_centered_jet s)
  have hv : (varianceRate s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (varianceRate_pos hs).ne'
  have he : -(2 / (varianceRate s : ℂ)) * ((varianceRate s : ℂ) / 2) = -1 := by field_simp
  rw [he] at h
  exact h

theorem witnessZ_square_scale {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * (witnessZ s n - 1) ^ 2) atTop
      (𝓝 (-(2 / (varianceRate s : ℂ)))) := by
  have h : Tendsto (fun x : ℂ ↦ (Complex.exp x - 1) ^ 2 / x ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    simpa only [div_pow, one_pow] using exp_div_linear_jet.pow 2
  simpa only [mul_one, witnessZ] using scaled_coefficient hs h

private theorem moving_exp_decay {g : ℂ → ℂ} (hg : ContinuousAt g 1)
    (hp : 0 < (g 1).re) {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ Complex.exp (-(n : ℂ) * g (witnessZ s n))) atTop (𝓝 0) := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (hg.tendsto.comp (witnessZ_limit s hs))
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_neg (neg_neg_of_pos hp) hr.neg
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (Real.tendsto_exp_atBot.comp hh).congr (by
    intro n
    simp [Complex.norm_exp, Complex.mul_re, Function.comp_def])

private theorem physical_timeN_correction {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ 1 + (witnessZ s n - 1) ^ 2 *
      physicalCorrection s (n : ℝ≥0) (witnessZ s n)) atTop (𝓝 1) := by
  have hz := witnessZ_limit s hs
  have hslow : ContinuousAt slowGap 1 := continuousAt_const.mul slowRoot_continuousAt_one
  have hfast : ContinuousAt (fastGap s) 1 := continuousAt_const.mul (fastRoot_continuousAt_one _)
  have ha : 0 < attemptRate s := by unfold attemptRate; positivity
  have hs₁ := moving_exp_decay hslow (by simp [slowGap, Real.pi_pos]) hs
  have hf₁ := moving_exp_decay hfast (by simpa [fastGap] using ha) hs
  have hs₂ := (slowCoeff₂_continuousAt_one.tendsto.comp hz).mul
    (tendsto_const_nhds (x := (1 : ℂ)) |>.sub hs₁)
  have hf₂ := ((fastCoeff₂_continuousAt_one (familyP s)).tendsto.comp hz).mul
    (tendsto_const_nhds (x := (1 : ℂ)) |>.sub hf₁)
  have hq := (hz.sub_const (1 : ℂ)).pow 2
  rw [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hq
  have h := tendsto_const_nhds (x := (1 : ℂ)) |>.add
    (hq.mul ((hs₂.add hf₂).add ((hq.mul hs₂).mul hf₂)))
  simpa only [physicalCorrection, slowCorrection, fastCorrection, sub_zero, mul_one,
    zero_mul, add_zero, NNReal.coe_natCast, Complex.ofReal_natCast, Function.comp_apply] using h

private theorem independent_timeN_correction {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ (1 + (witnessZ s n - 1) ^ 2 *
      physicalCorrection s 1 (witnessZ s n)) ^ n) atTop
      (𝓝 (Complex.exp (-(varianceDefect s : ℂ) / (varianceRate s : ℂ)))) := by
  have hc := (physicalCorrection_continuousAt_one s 1).tendsto.comp (witnessZ_limit s hs)
  rw [physicalCorrection_one] at hc
  have h := (witnessZ_square_scale hs).mul hc
  have he : -(2 / (varianceRate s : ℂ)) * ((varianceDefect s : ℂ) / 2) =
      -(varianceDefect s : ℂ) / (varianceRate s : ℂ) := by ring
  rw [he] at h
  apply Complex.tendsto_one_add_pow_exp_of_tendsto
  exact h.congr (by intro n; simp only [Function.comp_apply]; ring)

private theorem witness_domain {s : ℝ≥0} (hs : 0 < s) :
    ∀ᶠ n in atTop, slowRoot (witnessZ s n) ≠ 0 ∧ slowRoot (witnessZ s n) + 1 ≠ 0 ∧
      fastRoot (familyP s) (witnessZ s n) ≠ 0 ∧
      fastNumerator (familyP s) (witnessZ s n) + fastRoot (familyP s) (witnessZ s n) ≠ 0 :=
  (witnessZ_limit s hs).eventually (spectral_domain_eventually (familyP s))

theorem fourier_convPower {z : ℂ} (hz : ‖z‖ = 1) (f : Mass) (n : ℕ) :
    massFourier z hz (convPower f n) = massFourier z hz f ^ n := by
  induction n with
  | zero => simp [convPower]
  | succ n ih => rw [convPower, fourier_conv hz, ih, pow_succ]

/-- The unit phase cancelling the first-order drift at the moving witness. -/
def witnessPhase (s : ℝ≥0) (n : ℕ) : ℂ :=
  Complex.exp (-(n : ℂ) * (drift s : ℂ) * witnessX s n)

@[simp] theorem witnessPhase_norm (s : ℝ≥0) (n : ℕ) : ‖witnessPhase s n‖ = 1 := by
  simp [witnessPhase, witnessX, Complex.norm_exp, Complex.mul_re]

/-- The true trajectory at integer time n, with only a unit phase removed. -/
def trueWitness (s : ℝ≥0) (n : ℕ) : ℂ :=
  massFourier (witnessZ s n) (witnessZ_norm s n) (jointLaw s (n : ℝ≥0)) * witnessPhase s n

/-- The genuinely independent n-fold physical one-step law, at the same
moving argument and with the same unit phase removed. -/
def repeatedWitness (s : ℝ≥0) (n : ℕ) : ℂ :=
  massFourier (witnessZ s n) (witnessZ_norm s n) (convPower (jointLaw s 1) n) * witnessPhase s n

/-- Actual centered dynamic endpoint tends to exp(−1) at fixed s. -/
theorem trueWitness_limit {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (trueWitness s) atTop (𝓝 (Complex.exp (-1))) := by
  have h := (witness_dominant_exponent hs).cexp.mul (physical_timeN_correction hs)
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [witness_domain hs] with n hn
  rcases hn with ⟨ha, hb, hc, hd⟩
  rw [trueWitness, jointLaw_physical_normalized hs (n : ℝ≥0) (witnessZ_norm s n) ha hb hc hd,
    witnessPhase]
  simp only [NNReal.coe_natCast, Complex.ofReal_natCast]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

/-- The corresponding genuine independent-repeat endpoint tends to
exp(−1−δ/V), without any assumed central-limit theorem for this network. -/
theorem repeatedWitness_limit {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (repeatedWitness s) atTop
      (𝓝 (Complex.exp (-1 - (varianceDefect s : ℂ) / (varianceRate s : ℂ)))) := by
  have h := (witness_dominant_exponent hs).cexp.mul (independent_timeN_correction hs)
  rw [← Complex.exp_add, neg_div, ← sub_eq_add_neg] at h
  apply h.congr'
  filter_upwards [witness_domain hs] with n hn
  rcases hn with ⟨ha, hb, hc, hd⟩
  have hE : Complex.exp ((n : ℂ) * (jointLead s (witnessZ s n) -
      (drift s : ℂ) * witnessX s n)) =
      Complex.exp (jointLead s (witnessZ s n)) ^ n * witnessPhase s n := by
    rw [← Complex.exp_natCast_mul, witnessPhase, ← Complex.exp_add]
    congr 1
    ring
  rw [repeatedWitness, fourier_convPower, jointLaw_physical_normalized hs 1 (witnessZ_norm s n)
    ha hb hc hd, hE]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul, mul_pow]
  ring

end C153.SharpWitness
