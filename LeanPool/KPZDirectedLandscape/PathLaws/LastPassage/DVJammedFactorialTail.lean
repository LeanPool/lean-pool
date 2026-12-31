/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryIntervalFactorialTransport
public import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # DV jammed factorial tail -/

@[expose] public section

open MeasureTheory Set

namespace PathLaws.DL

/-- The Markov step in Dauvergne–Virág Proposition 5.9, equation (51),
for a finite interval configuration. -/
theorem configuration_jammed_tail_le_factorial_moment
    {a b δ : ℝ} (μ : Measure (IntervalConfiguration a b))
    [IsProbabilityMeasure μ] (m : ℕ) (_hm : 6 ≤ m)
    (hI : Integrable (fun s : IntervalConfiguration a b =>
      (((coordinateJammed s.2.val δ / 3).choose (m / 6) * (m / 6).factorial : ℕ) : ℝ)) μ) :
    μ.real {s | m ≤ 2 * coordinateJammed s.2.val δ} ≤
      (∫ s, (((coordinateJammed s.2.val δ / 3).choose (m / 6) *
        (m / 6).factorial : ℕ) : ℝ) ∂μ) / ((m / 6).factorial : ℝ) := by
  -- The half-block event forces the binomial coefficient to be positive.
  have hsub : {s : IntervalConfiguration a b | m ≤ 2 * coordinateJammed s.2.val δ} ⊆
      {s | ((m / 6).factorial : ℝ) ≤
        (((coordinateJammed s.2.val δ / 3).choose (m / 6) * (m / 6).factorial : ℕ) : ℝ)} := by
    intro s hs
    have hn : m / 6 ≤ coordinateJammed s.2.val δ / 3 := by
      change m ≤ 2 * coordinateJammed s.2.val δ at hs
      omega
    have hp : 0 < (coordinateJammed s.2.val δ / 3).choose (m / 6) := Nat.choose_pos hn
    exact_mod_cast (Nat.le_mul_of_pos_left (m / 6).factorial hp)
  -- Apply Markov to the nonnegative integrable factorial moment.
  have hp : (0 : ℝ) < ((m / 6).factorial : ℝ) := by positivity
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun s : IntervalConfiguration a b =>
      (((coordinateJammed s.2.val δ / 3).choose (m / 6) * (m / 6).factorial : ℕ) : ℝ))
    (ae_of_all _ fun _ => by positivity) hI ((m / 6).factorial : ℝ)
  have hmeasure := measureReal_mono (μ := μ) hsub (by finiteness)
  apply (le_div_iff₀ hp).2
  nlinarith only [hmeasure, hmark, hp]


/-- The factorial cancellation in Dauvergne–Virág Proposition 5.9, (52),
using the factorial-moment bound of `close_gap_factorial_moment`. -/
theorem configuration_jammed_tail {a c b δ : ℝ} {K K₁ K₂ K₁₂ : ℝ → ℝ → ℝ}
    (μ : Measure (IntervalConfiguration a c)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 6 ≤ m) (hac : a ≤ c) (hb : 0 < b) (hδ : 0 < δ)
    (hcorr : HasDeterminantalFactorialCorrelation μ K)
    (hK : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K u v| ≤ b)
    (h₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K t v) (K₁ u v) (Icc a c) u)
    (h₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K u t) (K₂ u v) (Icc a c) v)
    (h₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun t => K₁ u t) (K₁₂ u v) (Icc a c) v)
    (hb₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁ u v| ≤ b ^ 2)
    (hb₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₂ u v| ≤ b ^ 2)
    (hb₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁₂ u v| ≤ b ^ 3) :
    μ.real {s | m ≤ 2 * coordinateJammed s.2.val δ} ≤
      (2 * Real.exp 1 * b^4 * δ^3 * (c - a)) ^ (m / 6) := by
  let n := m / 6
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  -- Stirling's square-root factor is at least one for n ≥ 1.
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_gt_three]
  have hstirling : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    calc
      _ ≤ Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n := by
        nlinarith [pow_nonneg (div_nonneg hnpos.le (Real.exp_pos 1).le) n]
      _ ≤ _ := Stirling.le_factorial_stirling n
  -- Cancel n^n against Stirling's lower bound.
  let A : ℝ := 2 * b^4 * δ^3 * (c - a)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hcancel : (2 * (n : ℝ) * b^4 * δ^3 * (c - a)) ^ n /
      (n.factorial : ℝ) ≤ (2 * Real.exp 1 * b^4 * δ^3 * (c - a)) ^ n := by
    apply (div_le_iff₀ hfac).2
    have hp : 0 ≤ (A * Real.exp 1) ^ n := by positivity
    have hh := mul_le_mul_of_nonneg_left hstirling hp
    have heq : (2 * (n : ℝ) * b^4 * δ^3 * (c - a)) ^ n =
        (A * Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n := by
      rw [← mul_pow]
      congr 1
      dsimp [A]
      field_simp
    rw [heq]
    convert hh using 1; dsimp [A]; ring_nf
  -- Apply the accepted moment theorem directly, including its integrability certificate.
  have hmoment := close_gap_factorial_moment μ n hac hb hδ hcorr hK h₁ h₂ h₁₂ hb₁ hb₂ hb₁₂
  calc
    _ ≤ (∫ s, (((coordinateJammed s.2.val δ / 3).choose n * n.factorial : ℕ) : ℝ) ∂μ) /
        (n.factorial : ℝ) := configuration_jammed_tail_le_factorial_moment μ m hm hmoment.1
    _ ≤ (2 * (n : ℝ) * b^4 * δ^3 * (c - a)) ^ n / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hmoment.2 hfac.le
    _ ≤ _ := hcancel


/-- Equation (52) of Dauvergne–Virág Proposition 5.9 for the actual interval
configuration law of `PathLaws.LastPassage.intervalConfiguration`. The
correlation law and kernel estimates remain explicit inputs. -/
theorem airy_interval_jammed_tail {t a c b δ : ℝ} {K K₁ K₂ K₁₂ : ℝ → ℝ → ℝ}
    (μ : Measure (PathLaws.LastPassage.AiryIntervalSource t)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : 6 ≤ m) (hac : a ≤ c) (hb : 0 < b) (hδ : 0 < δ)
    (hcorr : HasDeterminantalFactorialCorrelation
      (μ.map (PathLaws.LastPassage.intervalConfiguration t a c hac)) K)
    (hK : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K u v| ≤ b)
    (h₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun x => K x v) (K₁ u v) (Icc a c) u)
    (h₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun x => K u x) (K₂ u v) (Icc a c) v)
    (h₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c,
      HasDerivWithinAt (fun x => K₁ u x) (K₁₂ u v) (Icc a c) v)
    (hb₁ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁ u v| ≤ b ^ 2)
    (hb₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₂ u v| ≤ b ^ 2)
    (hb₁₂ : ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |K₁₂ u v| ≤ b ^ 3) :
    (μ.map (PathLaws.LastPassage.intervalConfiguration t a c hac)).real
      {s | m ≤ 2 * coordinateJammed s.2.val δ} ≤
        (2 * Real.exp 1 * b^4 * δ^3 * (c - a)) ^ (m / 6) := by
  exact configuration_jammed_tail _ m hm hac hb hδ hcorr hK h₁ h₂ h₁₂ hb₁ hb₂ hb₁₂

end PathLaws.DL
