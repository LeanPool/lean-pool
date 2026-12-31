/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryActualRayFactorialMoments
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVAiryKernelWindowBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CloseGapFactorialMoment
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! # DV airy interval jammed exponential -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PathLaws.DL

/-- The deterministic jammed-count estimate in Dauvergne–Virág Proposition 5.7,
equation (46). -/
theorem jammed_count_power_le_choose (m n : ℕ) :
    m ^ n ≤ 4 ^ n * ((m / 3).choose n * n.factorial) + (12 * n) ^ n := by
  by_cases hsmall : m ≤ 12 * n
  · have hpow : m ^ n ≤ (12 * n) ^ n := Nat.pow_le_pow_left hsmall n
    exact le_trans hpow (Nat.le_add_left _ _)
  · have hlarge : 12 * n < m := by omega
    let q := m / 3
    have hfactor (i : ℕ) (hi : i ∈ Finset.range n) :
        m ≤ 4 * (q - i) := by
      dsimp [q]
      have hi' : i < n := Finset.mem_range.mp hi
      omega
    have hprod : (∏ _i ∈ Finset.range n, m) ≤
        ∏ i ∈ Finset.range n, (4 * (q - i)) :=
      Finset.prod_le_prod (fun i hi => hfactor i hi)
    have hleft : (∏ _i ∈ Finset.range n, m) = m ^ n := by simp
    have hright : (∏ i ∈ Finset.range n, (4 * (q - i))) =
        4 ^ n * q.descFactorial n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Nat.descFactorial_eq_prod_range]
    have hpow : m ^ n ≤ 4 ^ n * q.descFactorial n := by
      calc
        m ^ n = ∏ _i ∈ Finset.range n, m := hleft.symm
        _ ≤ ∏ i ∈ Finset.range n, (4 * (q - i)) := hprod
        _ = 4 ^ n * q.descFactorial n := hright
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hpow
    calc
      m ^ n ≤ 4 ^ n * ((m / 3).choose n * n.factorial) := by
        simpa only [q, Nat.mul_comm] using hpow
      _ ≤ _ := Nat.le_add_right _ _

/-- Corollary 5.6 of Dauvergne–Virág for the actual detrended clock, including
integrability of the factorial moment. The clock law is identified by
`detrended_ordered_clock_interval_factorial_correlation`. -/
theorem actual_airy_interval_jammed_factorial_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a L δ : ℝ) (ha : 1 ≤ a) (hL : 0 < L) (hδ : 0 < δ)
      (P : ProbabilityMeasure (ℕ → ℝ))
      (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
      (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s)) [IsProbabilityMeasure μ]
      (hμ : μ.map (fun Z j => Z.val j s) = (P : Measure (ℕ → ℝ))) (n : ℕ),
      let hac : -a ≤ -a + L := by linarith
      let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
      Integrable (fun z => (((coordinateJammed z.snd.val δ / 3).choose n * n.factorial : ℕ) : ℝ)) ν
        ∧
      (∫ z, (((coordinateJammed z.snd.val δ / 3).choose n * n.factorial : ℕ) : ℝ) ∂ν) ≤
        (C * n * a ^ 2 * δ ^ 3 * L) ^ n := by
  obtain ⟨B, hB, hwindow⟩ := PathLaws.physical_airy_kernel_window_bounds
  refine ⟨2 * B ^ 4, by positivity, ?_⟩
  intro s a L δ ha hL hδ P hP μ _ hμ n
  dsimp only
  have hac : -a ≤ -a + L := by linarith
  have hb : 0 < B * Real.sqrt a := mul_pos hB (Real.sqrt_pos.2 (by linarith))
  obtain ⟨hK, h₁, h₂, h₁₂, hb₁, hb₂, hb₁₂⟩ := hwindow a L ha hL.le
  have hc := detrended_ordered_clock_interval_factorial_correlation s (-a) (-a + L) hac P hP μ hμ
  have hm := close_gap_factorial_moment
    (μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac))
    n hac hb hδ hc hK h₁ h₂ h₁₂ hb₁ hb₂ hb₁₂
  have hs : (Real.sqrt a) ^ 4 = a ^ 2 := by
    rw [show (Real.sqrt a) ^ 4 = ((Real.sqrt a) ^ 2) ^ 2 by ring, Real.sq_sqrt (by linarith)]
  have heq : 2 * (n : ℝ) * (B * Real.sqrt a) ^ 4 * δ ^ 3 * (-a + L - -a) =
      (2 * B ^ 4) * n * a ^ 2 * δ ^ 3 * L := by
    rw [mul_pow, hs]
    ring
  simpa only [heq] using hm

/-- Dauvergne–Virág equations (46) and Corollary 5.6 give the ordinary
jammed-count moment for the actual interval configuration law, together with
integrability. -/
theorem actual_airy_interval_jammed_power_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a L δ : ℝ) (ha : 1 ≤ a) (hL : 0 < L) (hδ : 0 < δ)
      (P : ProbabilityMeasure (ℕ → ℝ))
      (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
      (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s)) [IsProbabilityMeasure μ]
      (hμ : μ.map (fun Z j => Z.val j s) = (P : Measure (ℕ → ℝ))) (n : ℕ),
      let hac : -a ≤ -a + L := by linarith
      let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
      Integrable (fun z => ((coordinateJammed z.snd.val δ : ℕ) : ℝ) ^ n) ν ∧
      (∫ z, ((coordinateJammed z.snd.val δ : ℕ) : ℝ) ^ n ∂ν) ≤
        (4 * C * n * a ^ 2 * δ ^ 3 * L) ^ n + (12 * n : ℝ) ^ n := by
  obtain ⟨C, hC, hfact⟩ := actual_airy_interval_jammed_factorial_moment
  refine ⟨C, hC, ?_⟩
  intro s a L δ ha hL hδ P hP μ _ hμ n
  dsimp only
  let hac : -a ≤ -a + L := by linarith
  let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
  have hfact := hfact s a L δ ha hL hδ P hP μ hμ n
  have hprob : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  let J : IntervalConfiguration (-a) (-a + L) → ℕ :=
    fun z => coordinateJammed z.2.val δ
  let F : IntervalConfiguration (-a) (-a + L) → ℝ :=
    fun z => (((J z / 3).choose n * n.factorial : ℕ) : ℝ)
  let _ : IsProbabilityMeasure ν := hprob
  have hF : Integrable F ν := hfact.1
  have hconst : Integrable (fun _ : IntervalConfiguration (-a) (-a + L) =>
      (12 * n : ℝ) ^ n) ν := integrable_const _
  have hmajor : Integrable (fun z => (4 : ℝ) ^ n * F z + (12 * n : ℝ) ^ n) ν :=
    (hF.const_mul _).add hconst
  have hle (z : IntervalConfiguration (-a) (-a + L)) :
      (J z : ℝ) ^ n ≤ (4 : ℝ) ^ n * F z + (12 * n : ℝ) ^ n := by
    dsimp [F, J]
    exact_mod_cast (jammed_count_power_le_choose (coordinateJammed z.2.val δ) n)
  have hmeas : AEStronglyMeasurable (fun z => (J z : ℝ) ^ n) ν := by
    exact (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_configurationJammed δ)).pow_const n).aestronglyMeasurable
  have hordinary : Integrable (fun z => (J z : ℝ) ^ n) ν := by
    apply hmajor.mono' hmeas
    filter_upwards with z
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (J z : ℝ) ^ n)]
    exact hle z
  have hbound := hfact.2
  refine ⟨hordinary, ?_⟩
  have hint := MeasureTheory.integral_mono_ae hordinary hmajor (ae_of_all _ hle)
  have hint' : (∫ z, (J z : ℝ) ^ n ∂ν) ≤
      (4 : ℝ) ^ n * (∫ z, F z ∂ν) + (12 * n : ℝ) ^ n := by
    simpa only [integral_add (hF.const_mul _) hconst, integral_const_mul,
      integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] using hint
  have hscale : 4 ^ n * (C * n * a ^ 2 * δ ^ 3 * L) ^ n =
      (4 * C * n * a ^ 2 * δ ^ 3 * L) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  calc
    (∫ z, ((coordinateJammed z.snd.val δ : ℕ) : ℝ) ^ n ∂ν)
        ≤ 4 ^ n * (∫ z,
          (((coordinateJammed z.snd.val δ / 3).choose n * n.factorial : ℕ) : ℝ) ∂ν) +
            (12 * n : ℝ) ^ n := by
          exact hint'
    _ ≤ 4 ^ n * (C * n * a ^ 2 * δ ^ 3 * L) ^ n + (12 * n : ℝ) ^ n := by
          exact add_le_add (mul_le_mul_of_nonneg_left hbound (by positivity)) le_rfl
    _ = (4 * C * n * a ^ 2 * δ ^ 3 * L) ^ n + (12 * n : ℝ) ^ n := by rw [hscale]

/-- Factorial cancellation in the exponential-series estimate of Dauvergne–Virág
Proposition 5.7. -/
theorem jammed_exponential_coefficient_le (A b : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (n : ℕ) (hn : 1 ≤ n) :
    b ^ n * (A * n) ^ n / (n.factorial : ℝ) ≤ (A * b * Real.exp 1) ^ n := by
  -- Bound the degree-n exponential-series term at x = n.
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ hf).2
  have hseries := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [show (n : ℝ) = (n : ℕ) * 1 by simp, Real.exp_natCast_mul]
  have hmul := mul_le_mul_of_nonneg_left hseries (pow_nonneg (mul_nonneg hA hb) n)
  rw [hexp] at hmul
  have heq : (A * b) ^ n * (Real.exp 1) ^ n = (A * b * Real.exp 1) ^ n := by
    rw [← mul_pow]
  rw [heq] at hmul
  have hmul' := mul_le_mul_of_nonneg_right hmul hf.le
  have hcore : (A * b) ^ n * (n : ℝ) ^ n ≤
      (A * b * Real.exp 1) ^ n * (n.factorial : ℝ) := by
    simpa [div_eq_mul_inv, mul_assoc, hf.ne'] using hmul'
  calc
    b ^ n * (A * n) ^ n = (A * b) ^ n * (n : ℝ) ^ n := by
      rw [mul_pow]
      ring
    _ ≤ (A * b * Real.exp 1) ^ n * (n.factorial : ℝ) := hcore
    _ = (A * b * Real.exp 1) ^ n * (n.factorial : ℝ) := rfl

/-- The two geometric ratios in the exponential estimate of Dauvergne–Virág
Proposition 5.7 are at most one quarter. -/
theorem jammed_exponential_ratios (C S : ℝ) (hC : 0 < C) (hS : 0 ≤ S) :
    let d := 1 / (4 * Real.exp 1 * (12 + 4 * C))
    let b := d / (1 + S)
    0 < b ∧ 4 * C * S * b * Real.exp 1 ≤ 1 / 4 ∧
      12 * b * Real.exp 1 ≤ 1 / 4 := by
  dsimp only
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hden : 0 < 4 * Real.exp 1 * (12 + 4 * C) := by positivity
  have hs : 0 < 1 + S := by positivity
  refine ⟨by positivity, ?_, ?_⟩
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ 4 * C by positivity) hS,
      mul_nonneg (show 0 ≤ 12 + 4 * C by positivity) hS]
  · field_simp
    nlinarith [mul_nonneg (show 0 ≤ 12 + 4 * C by positivity) hS]

/-- The positive-order coefficients in the exponential estimate of
Dauvergne–Virág Proposition 5.7 are bounded by two geometric terms. -/
theorem jammed_exponential_coefficients_geometric (C S : ℝ) (hC : 0 < C)
    (hS : 0 ≤ S) (n : ℕ) (hn : 1 ≤ n) :
    let d := 1 / (4 * Real.exp 1 * (12 + 4 * C))
    let b := d / (1 + S)
    b ^ n * ((4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) /
      (n.factorial : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ n := by
  dsimp only
  let b : ℝ := (1 / (4 * Real.exp 1 * (12 + 4 * C))) / (1 + S)
  have hrat := jammed_exponential_ratios C S hC hS
  change 0 < b ∧ 4 * C * S * b * Real.exp 1 ≤ 1 / 4 ∧
    12 * b * Real.exp 1 ≤ 1 / 4 at hrat
  have h₁ := jammed_exponential_coefficient_le (4 * C * S) b (by positivity)
    hrat.1.le n hn
  have h₂ := jammed_exponential_coefficient_le 12 b (by norm_num)
    hrat.1.le n hn
  have hp₁ : (4 * C * S * b * Real.exp 1) ^ n ≤ (1 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hrat.2.1 n
  have hp₂ : (12 * b * Real.exp 1) ^ n ≤ (1 / 4 : ℝ) ^ n :=
    pow_le_pow_left₀ (by positivity) hrat.2.2 n
  change b ^ n * ((4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) /
    (n.factorial : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ n
  rw [mul_add, add_div]
  linarith only [h₁, h₂, hp₁, hp₂]

/-- The nonnegative exponential series for the interval jammed count, used in
Dauvergne–Virág Proposition 5.7. -/
theorem interval_jammed_exponential_lintegral_series {a c δ : ℝ}
    (μ : Measure (IntervalConfiguration a c)) (b : ℝ) (hb : 0 ≤ b) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (b * (coordinateJammed z.2.val δ : ℝ))) ∂μ) =
      ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal
        ((b * (coordinateJammed z.2.val δ : ℝ)) ^ n / (n.factorial : ℝ)) ∂μ := by
  let X : IntervalConfiguration a c → ℝ := fun z => (coordinateJammed z.2.val δ : ℝ)
  have hX : Measurable X :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (measurable_configurationJammed δ)
  have hs (z : IntervalConfiguration a c) :
      Summable (fun n : ℕ => (b * X z) ^ n / (n.factorial : ℝ)) :=
    (NormedSpace.expSeries_div_hasSum_exp (b * X z)).summable
  have he (z : IntervalConfiguration a c) : ENNReal.ofReal (Real.exp (b * X z)) =
      ∑' n : ℕ, ENNReal.ofReal ((b * X z) ^ n / (n.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have hX0 : 0 ≤ X z := by dsimp [X]; positivity
      positivity) (hs z)]
    congr 1
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (b * X z)).tsum_eq.symm
  change (∫⁻ z, ENNReal.ofReal (Real.exp (b * X z)) ∂μ) =
    ∑' n : ℕ, ∫⁻ z, ENNReal.ofReal ((b * X z) ^ n / (n.factorial : ℝ)) ∂μ
  simp_rw [he]
  apply lintegral_tsum
  intro n
  exact (((measurable_const.mul hX).pow_const n).div_const _).ennreal_ofReal.aemeasurable


-- Combine the ordinary moment bound with the coefficient estimate.
private theorem jammed_series_term_bound {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (X : α → ℝ) (C S : ℝ) (hC : 0 < C) (hS : 0 ≤ S)
    (hX : ∀ z, 0 ≤ X z) (n : ℕ) (hn : 1 ≤ n)
    (hi : Integrable (fun z => X z ^ n) ν)
    (hm : (∫ z, X z ^ n ∂ν) ≤ (4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) :
    let b := (1 / (4 * Real.exp 1 * (12 + 4 * C))) / (1 + S)
    (∫⁻ z, ENNReal.ofReal ((b * X z) ^ n / (n.factorial : ℝ)) ∂ν) ≤
      (2 : ENNReal) * (1 / 4) ^ n := by
  dsimp only
  let b : ℝ := (1 / (4 * Real.exp 1 * (12 + 4 * C))) / (1 + S)
  have hb : 0 ≤ b := (jammed_exponential_ratios C S hC hS).1.le
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hi' : Integrable (fun z => (b ^ n / (n.factorial : ℝ)) * X z ^ n) ν :=
    hi.const_mul _
  have heq : (∫⁻ z, ENNReal.ofReal ((b * X z) ^ n / (n.factorial : ℝ)) ∂ν) =
      ENNReal.ofReal ((b ^ n / (n.factorial : ℝ)) * (∫ z, X z ^ n ∂ν)) := by
    have ht (z : α) : (b * X z) ^ n / (n.factorial : ℝ) =
        (b ^ n / (n.factorial : ℝ)) * X z ^ n := by rw [mul_pow]; ring
    simp_rw [ht]
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ (fun z => mul_nonneg (div_nonneg
      (pow_nonneg hb n) hf.le) (pow_nonneg (hX z) n))),
      integral_const_mul]
  rw [heq]
  have hscale := mul_le_mul_of_nonneg_left hm (show 0 ≤ b ^ n / (n.factorial : ℝ) by positivity)
  have hcoef := jammed_exponential_coefficients_geometric C S hC hS n hn
  dsimp only at hcoef
  change b ^ n * ((4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) /
    (n.factorial : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ n at hcoef
  have hreal : (b ^ n / (n.factorial : ℝ)) * (∫ z, X z ^ n ∂ν) ≤
      2 * (1 / 4 : ℝ) ^ n := by
    calc
      _ ≤ (b ^ n / (n.factorial : ℝ)) *
          ((4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) := hscale
      _ = b ^ n * ((4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) /
          (n.factorial : ℝ) := by ring
      _ ≤ _ := hcoef
  convert ENNReal.ofReal_le_ofReal hreal using 1; norm_num [ENNReal.ofReal_mul, ENNReal.ofReal_pow,
    ENNReal.ofReal_div_of_pos]


/-- The exponential moment bound in Dauvergne–Virág Proposition 5.7, including
integrability. The degree-zero series term contributes one, and the positive
degree terms contribute at most one more. -/
theorem jammed_exponential_integral_bound {a c δ : ℝ}
    (ν : Measure (IntervalConfiguration a c)) [IsProbabilityMeasure ν]
    (C S : ℝ) (hC : 0 < C) (hS : 0 ≤ S)
    (hm : ∀ n : ℕ, Integrable (fun z => (coordinateJammed z.2.val δ : ℝ) ^ n) ν ∧
      (∫ z, (coordinateJammed z.2.val δ : ℝ) ^ n ∂ν) ≤
        (4 * C * S * n) ^ n + (12 * n : ℝ) ^ n) :
    let b := (1 / (4 * Real.exp 1 * (12 + 4 * C))) / (1 + S)
    Integrable (fun z => Real.exp (b * (coordinateJammed z.2.val δ : ℝ))) ν ∧
      (∫ z, Real.exp (b * (coordinateJammed z.2.val δ : ℝ)) ∂ν) ≤ 2 := by
  dsimp only
  let b : ℝ := (1 / (4 * Real.exp 1 * (12 + 4 * C))) / (1 + S)
  let X : IntervalConfiguration a c → ℝ := fun z => (coordinateJammed z.2.val δ : ℝ)
  let term : ℕ → ENNReal := fun n => ∫⁻ z, ENNReal.ofReal ((b * X z) ^ n / (n.factorial : ℝ)) ∂ν
  have hb : 0 ≤ b := (jammed_exponential_ratios C S hC hS).1.le
  have hterm (n : ℕ) : term (n + 1) ≤ (2 : ENNReal) * (1 / 4) ^ (n + 1) := by
    apply jammed_series_term_bound ν X C S hC hS (fun z => by dsimp [X]; positivity)
      (n + 1) (by omega) (hm (n + 1)).1 (hm (n + 1)).2
  have hzero : term 0 = 1 := by simp [term]
  have hseries : (∑' n, term n) ≤ 2 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, hzero]
    calc
      _ ≤ 1 + ∑' n : ℕ, (2 : ENNReal) * (1 / 4) ^ (n + 1) :=
        add_le_add_right (tsum_le_tsum hterm) _
      _ = 1 + 2 * ((1 / 4 : ENNReal) * (1 - 1 / 4)⁻¹) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      _ ≤ 2 := by
        have hh : (1 - 1 / 4 : ENNReal) = (3 / 4 : ENNReal) := by
          have h : (1 - 1 / 4 : NNReal) = 3 / 4 := by
            apply NNReal.eq
            have hquarter : (1 / 4 : NNReal) ≤ 1 := by
              change ((1 / 4 : NNReal) : ℝ) ≤ 1
              norm_num
            rw [NNReal.coe_sub hquarter]
            norm_num
          have h := congrArg (fun x : NNReal => (x : ENNReal)) h
          simpa only [ENNReal.coe_sub, ENNReal.coe_div (show (4 : NNReal) ≠ 0 by norm_num),
            ENNReal.coe_one, ENNReal.coe_ofNat] using h
        rw [hh]
        have h : (1 + 2 * ((1 / 4 : NNReal) * (3 / 4)⁻¹)) ≤ 2 := by
          change ((1 + 2 * ((1 / 4 : NNReal) * (3 / 4)⁻¹) : NNReal) : ℝ) ≤ (2 : ℝ)
          norm_num
        have h := ENNReal.coe_le_coe.mpr h
        simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_inv (show (3 / 4 : NNReal) ≠ 0 by
          norm_num), ENNReal.coe_div (show (4 : NNReal) ≠ 0 by norm_num), ENNReal.coe_one,
          ENNReal.coe_ofNat] using h
  have hlintegral : (∫⁻ z, ENNReal.ofReal (Real.exp (b * X z)) ∂ν) ≤ 2 := by
    rw [interval_jammed_exponential_lintegral_series ν b hb]
    exact hseries
  have hmeas : Measurable (fun z => Real.exp (b * X z)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
        (measurable_configurationJammed δ)))
  have hint : Integrable (fun z => Real.exp (b * X z)) ν := by
    refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal ?_).2 ?_⟩
    · exact ae_of_all _ (fun z => (Real.exp_pos _).le)
    · exact lt_of_le_of_lt hlintegral (by simp)
  have hconvert := ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ (fun z => (Real.exp_pos _).le))
  have hreal : ENNReal.ofReal (∫ z, Real.exp (b * X z) ∂ν) ≤ 2 := by
    rw [hconvert]
    exact hlintegral
  have hbound : (∫ z, Real.exp (b * X z) ∂ν) ≤ 2 := by
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (by simpa using hreal)
  exact ⟨by simpa only [X], by simpa only [X] using hbound⟩


/-- The exponential upper tail for the jammed count in Dauvergne–Virág
Proposition 5.7, for the actual detrended Airy interval configuration. -/
theorem actual_airy_interval_jammed_tail :
    ∃ d : ℝ, 0 < d ∧ ∀ (s a L δ T : ℝ) (ha : 1 ≤ a) (hL : 0 < L) (hδ : 0 < δ)
      (hT : 0 < T) (P : ProbabilityMeasure (ℕ → ℝ))
      (hP : ∀ (r N : ℕ) (rank : Fin 1 → Fin r → ℕ) (hN : ∀ i j, rank i j < N + 1),
        Tendsto (orderedRectangleLaw (fun _ : Fin 1 => s) rank hN) atTop
          (𝓝 (P.map (fun z (k : Fin (1 * r)) =>
            z (rank (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) - s ^ 2))))
      (μ : Measure (PathLaws.LastPassage.AiryIntervalSource s)) [IsProbabilityMeasure μ]
      (hμ : μ.map (fun Z j => Z.val j s) = (P : Measure (ℕ → ℝ))),
      let hac : -a ≤ -a + L := by linarith
      let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
      ν {z | T < (coordinateJammed z.2.val δ : ℝ)} ≤
        ENNReal.ofReal (2 * Real.exp (-d * T / (1 + a ^ 2 * δ ^ 3 * L))) := by
  obtain ⟨C, hC, hm⟩ := actual_airy_interval_jammed_power_moment
  let d : ℝ := 1 / (4 * Real.exp 1 * (12 + 4 * C))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, ?_⟩
  intro s a L δ T ha hL hδ hT P hP μ _ hμ
  dsimp only
  let hac : -a ≤ -a + L := by linarith
  let ν := μ.map (PathLaws.LastPassage.intervalConfiguration s (-a) (-a + L) hac)
  let _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let S : ℝ := a ^ 2 * δ ^ 3 * L
  let b : ℝ := d / (1 + S)
  let X : IntervalConfiguration (-a) (-a + L) → ℝ :=
    fun z => (coordinateJammed z.2.val δ : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  -- The ordinary moments have the coefficient form used in the geometric sum.
  have hmoment (n : ℕ) : Integrable (fun z => X z ^ n) ν ∧
      (∫ z, X z ^ n ∂ν) ≤ (4 * C * S * n) ^ n + (12 * n : ℝ) ^ n := by
    have h := hm s a L δ ha hL hδ P hP μ hμ n
    have heq : 4 * C * n * a ^ 2 * δ ^ 3 * L = 4 * C * S * n := by dsimp [S]; ring
    simpa only [heq] using h
  have hexp := jammed_exponential_integral_bound ν C S hC hS hmoment
  change Integrable (fun z => Real.exp (b * X z)) ν ∧
    (∫ z, Real.exp (b * X z) ∂ν) ≤ 2 at hexp
  obtain ⟨hint, hexpbound⟩ := hexp
  have hlintegral : (∫⁻ z, ENNReal.ofReal (Real.exp (b * X z)) ∂ν) ≤ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fun z => (Real.exp_pos _).le))]
    simpa using ENNReal.ofReal_le_ofReal hexpbound
  -- Apply Markov to the exponential and contain the strict count event.
  have hmark := meas_ge_le_lintegral_div (μ := ν)
    hint.aemeasurable.ennreal_ofReal (ε := ENNReal.ofReal (Real.exp (b * T)))
    (by simp [Real.exp_pos]) (by simp)
  have hsubset : {z | T < X z} ⊆
      {z | ENNReal.ofReal (Real.exp (b * T)) ≤ ENNReal.ofReal (Real.exp (b * X z))} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le hb.le))
  calc
    ν {z | T < X z} ≤ ν {z | ENNReal.ofReal (Real.exp (b * T)) ≤
        ENNReal.ofReal (Real.exp (b * X z))} := measure_mono hsubset
    _ ≤ (∫⁻ z, ENNReal.ofReal (Real.exp (b * X z)) ∂ν) /
        ENNReal.ofReal (Real.exp (b * T)) := hmark
    _ ≤ 2 / ENNReal.ofReal (Real.exp (b * T)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-d * T / (1 + S))) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      congr 1
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      dsimp [b]
      ring

end PathLaws.DL
