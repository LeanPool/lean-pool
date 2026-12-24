/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Brownian.ChamberBound

import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Equispaced chamber survival with polynomial drift dependence

The Gaussian envelope moment `E (∑ |G i|)^k` for independent unit-variance Gaussians with means
bounded by `R` is `O((1 + R)^k)`. Together with
`rowLaw_equispaced_survival_le_lintegral` this gives the Karlin–McGregor bound
`P(survival) ≤ K ε^k (1 + R)^k` of [DZ, Lemma 4.3] (with `k = n (n - 1) / 2`). -/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace KPZIdentification.DZ.Brownian

private theorem chamberSurvival_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ k ≤ (2 * b) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) k
      _ = 2 ^ k * b ^ k := mul_pow 2 b k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        have := pow_nonneg ha k
        have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
        nlinarith
  · calc (a + b) ^ k ≤ (2 * a) ^ k := pow_le_pow_left₀ (add_nonneg ha hb) (by linarith) k
      _ = 2 ^ k * a ^ k := mul_pow 2 a k
      _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
        have := pow_nonneg hb k
        have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
        nlinarith

private theorem chamberSurvival_envelope_lt_top (n k : ℕ) :
    ∫⁻ z, ENNReal.ofReal ((∑ i, |z i|) ^ k)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) < ∞ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp
  have hL : MemLp (fun z : Fin n → ℝ => ∑ i, |z i|) (k : ℝ≥0∞)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    apply memLp_finsetSum
    intro i _
    have h := (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
    exact h.norm
  have hI := (hL.integrable_norm_pow hk.ne').lintegral_lt_top
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) hI
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (z i))]

/-- Polynomial moment envelope for independent unit-variance Gaussians with bounded means. -/
theorem lintegral_gaussian_envelope_le (n k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (m : Fin n → ℝ) (R : ℝ), 0 ≤ R → (∀ i, |m i| ≤ R) →
      ∫⁻ y, ENNReal.ofReal ((∑ i, |y i|) ^ k)
        ∂(Measure.pi fun i => gaussianReal (m i) 1) ≤ ENNReal.ofReal (M * (1 + R) ^ k) := by
  classical
  let μ0 : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => gaussianReal 0 1
  let A : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal ((∑ i, |z i|) ^ k) ∂μ0
  have hA : A ≠ ∞ := (chamberSurvival_envelope_lt_top n k).ne
  refine ⟨2 ^ k * (A.toReal + (n : ℝ) ^ k), by positivity, ?_⟩
  intro m R hR hm
  have hshift : (Measure.pi fun i => gaussianReal (m i) 1) =
      μ0.map (fun z i => z i + m i) := by
    rw [Measure.pi_map_pi (fun i => (measurable_add_const (m i)).aemeasurable)]
    congr 1
    funext i
    rw [gaussianReal_map_add_const, zero_add]
  have hmeas : Measurable (fun z : Fin n → ℝ => fun i => z i + m i) := by fun_prop
  have hint : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal ((∑ i, |y i|) ^ k)) := by
    fun_prop
  rw [hshift, lintegral_map hint hmeas]
  have hpt (z : Fin n → ℝ) : ENNReal.ofReal ((∑ i, |z i + m i|) ^ k) ≤
      ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal ((∑ i, |z i|) ^ k) +
        ENNReal.ofReal (((n : ℝ) * R) ^ k)) := by
    have hS0 : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun i _ => abs_nonneg (z i)
    have hsum : ∑ i, |z i + m i| ≤ ∑ i, |z i| + (n : ℝ) * R := by
      calc ∑ i, |z i + m i| ≤ ∑ i, (|z i| + R) :=
            Finset.sum_le_sum fun i _ => (abs_add_le _ _).trans (by linarith [hm i])
        _ = ∑ i, |z i| + (n : ℝ) * R := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have h1 : (∑ i, |z i + m i|) ^ k ≤ (∑ i, |z i| + (n : ℝ) * R) ^ k :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => abs_nonneg _) hsum k
    have h2 := chamberSurvival_add_pow_le hS0 (mul_nonneg (Nat.cast_nonneg n) hR) k
    rw [← ENNReal.ofReal_add (pow_nonneg hS0 k) (pow_nonneg (by positivity) k),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (h1.trans h2)
  calc ∫⁻ z, ENNReal.ofReal ((∑ i, |z i + m i|) ^ k) ∂μ0
      ≤ ∫⁻ z, ENNReal.ofReal (2 ^ k) * (ENNReal.ofReal ((∑ i, |z i|) ^ k) +
          ENNReal.ofReal (((n : ℝ) * R) ^ k)) ∂μ0 := lintegral_mono hpt
    _ = ENNReal.ofReal (2 ^ k) * (A + ENNReal.ofReal (((n : ℝ) * R) ^ k)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _
          measurable_const, lintegral_const, measure_univ, mul_one]
    _ = ENNReal.ofReal (2 ^ k * (A.toReal + ((n : ℝ) * R) ^ k)) := by
        rw [← ENNReal.ofReal_toReal hA, ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ k * (A.toReal + (n : ℝ) ^ k) * (1 + R) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        have h1R : 1 ≤ (1 + R) ^ k := one_le_pow₀ (by linarith)
        have hRk : R ^ k ≤ (1 + R) ^ k := pow_le_pow_left₀ hR (by linarith) k
        have hAt : 0 ≤ A.toReal := ENNReal.toReal_nonneg
        have hn : 0 ≤ (n : ℝ) ^ k := by positivity
        rw [mul_pow, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hRk hn, mul_le_mul_of_nonneg_left h1R hAt]

/-- **Equispaced Karlin–McGregor survival bound.** Independent standard Wiener rows started at
`ε i` with drifts `ξ i` stay strictly ordered on `[0, 1]` with probability at most
`K ε^k (1 + R)^k`, where `k = chamberDegree n` and `|ξ i + ε i| ≤ R`. -/
theorem rowLaw_equispaced_survival_le (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ε R : ℝ) (ξ : Fin n → ℝ), 0 < ε → 0 ≤ R →
      (∀ i, |ξ i + ε * ((i : ℕ) : ℝ)| ≤ R) →
      (PathLaws.DL.brownianRowLaw n : Measure (Fin n → C(ℝ≥0, ℝ)))
        {w | ∀ t : ℝ≥0, t ≤ 1 →
          StrictMono (fun i : Fin n => ε * ((i : ℕ) : ℝ) + w i t + ξ i * (t : ℝ))} ≤
      ENNReal.ofReal (K * ε ^ chamberDegree n * (1 + R) ^ chamberDegree n) := by
  obtain ⟨M, hM, hmom⟩ := lintegral_gaussian_envelope_le n (chamberDegree n)
  refine ⟨2 ^ chamberDegree n * M, by positivity, ?_⟩
  intro ε R ξ hε hR hξ
  have hint : Measurable (fun y : Fin n → ℝ =>
      ENNReal.ofReal ((∑ i, |y i|) ^ chamberDegree n)) := by fun_prop
  refine (rowLaw_equispaced_survival_le_lintegral n hε ξ).trans ?_
  calc ∫⁻ y, ENNReal.ofReal ((ε * (2 * ∑ i, |y i|)) ^ chamberDegree n)
        ∂(Measure.pi fun i : Fin n => gaussianReal (ξ i + ε * ((i : ℕ) : ℝ)) 1)
      = ∫⁻ y, ENNReal.ofReal ((2 * ε) ^ chamberDegree n) *
          ENNReal.ofReal ((∑ i, |y i|) ^ chamberDegree n)
        ∂(Measure.pi fun i : Fin n => gaussianReal (ξ i + ε * ((i : ℕ) : ℝ)) 1) := by
        apply lintegral_congr
        intro y
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        congr 2
        ring
    _ = ENNReal.ofReal ((2 * ε) ^ chamberDegree n) *
          ∫⁻ y, ENNReal.ofReal ((∑ i, |y i|) ^ chamberDegree n)
        ∂(Measure.pi fun i : Fin n => gaussianReal (ξ i + ε * ((i : ℕ) : ℝ)) 1) :=
        lintegral_const_mul _ hint
    _ ≤ ENNReal.ofReal ((2 * ε) ^ chamberDegree n) *
          ENNReal.ofReal (M * (1 + R) ^ chamberDegree n) :=
        mul_le_mul_right (hmom _ R hR hξ) _
    _ = ENNReal.ofReal (2 ^ chamberDegree n * M * ε ^ chamberDegree n *
          (1 + R) ^ chamberDegree n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow]
        ring

end KPZIdentification.DZ.Brownian
