/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-!
The exact scalar moment kernel of native DRE43 Lemma 43.2.
This file does not yet construct the matrix spectral/compression decomposition.
-/

@[expose] public section

open scoped BigOperators

namespace C149.DRE43TraceScalar

/-- Scalar coefficient in the sharp DRE43 trace bound, zero up to `K = 2`. -/
noncomputable def chi (K : ℝ) : ℝ :=
  if K ≤ 2 then 0 else (Real.sqrt K - Real.sqrt 2) ^ 2 / (K - 1)

lemma chi_nonneg {K : ℝ} (_hK : 1 ≤ K) : 0 ≤ chi K := by
  unfold chi
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sq_nonneg _) (by linarith)

/-- The convex chord bound used in the native proof, normalized to lower endpoint one. -/
lemma chord_bound {K μ t : ℝ} (hK : 1 < K) (hμ : μ ≤ K)
    (ht : 1 ≤ t) (htK : t ≤ K) :
    max (μ - 2 * t) 0 ≤ (K - t) / (K - 1) * max (μ - 2) 0 := by
  have hden : 0 < K - 1 := by linarith
  by_cases hμ2 : μ ≤ 2
  · rw [max_eq_right (by linarith : μ - 2 * t ≤ 0),
      max_eq_right (by linarith : μ - 2 ≤ 0)]
    simp
  · have hμ2' : 0 ≤ μ - 2 := by linarith
    rw [max_eq_left hμ2']
    by_cases hμt : μ ≤ 2 * t
    · rw [max_eq_right (by linarith : μ - 2 * t ≤ 0)]
      exact mul_nonneg (div_nonneg (by linarith) hden.le) hμ2'
    · rw [max_eq_left (by linarith : 0 ≤ μ - 2 * t)]
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hden).mpr
      have hprod : 0 ≤ (t - 1) * (2 * K - μ) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- A square certificate replaces differentiation in maximizing the chord coefficient. -/
lemma sharp_chord_ratio {K μ : ℝ} (_hK : 1 < K) (hμ0 : 0 ≤ μ) (hμK : μ ≤ K) :
    (K - μ) / (K - 1) * max (μ - 2) 0 ≤ chi K * μ := by
  by_cases hK2 : K ≤ 2
  · rw [chi, ite_eq_left hK2, max_eq_right (by linarith : μ - 2 ≤ 0)]
    simp
  · rw [chi, ite_eq_right hK2]
    by_cases hμ2 : μ ≤ 2
    · rw [max_eq_right (by linarith : μ - 2 ≤ 0)]
      simp only [mul_zero]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) hμ0
    · rw [max_eq_left (by linarith : 0 ≤ μ - 2)]
      have hden : 0 < K - 1 := by linarith
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply (div_le_div_iff_of_pos_right hden).mpr
      have hsK : (Real.sqrt K)^2 = K := Real.sq_sqrt (by linarith)
      have hs2 : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      have hs := sq_nonneg (μ - Real.sqrt K * Real.sqrt 2)
      nlinarith [sq_nonneg (Real.sqrt K - Real.sqrt 2)]

/-- Exact weighted positive-part estimate for any finite probability distribution. -/
theorem weighted_positive_part {ι : Type*} [Fintype ι] (w t : ι → ℝ) (K : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hK : 1 ≤ K) (ht : ∀ i, 1 ≤ t i) (htK : ∀ i, t i ≤ K) :
    let μ := ∑ i, w i * t i;
    ∑ i, w i * max (μ - 2 * t i) 0 ≤ chi K * μ := by
  dsimp only
  let μ := ∑ i, w i * t i
  have hμlo : 1 ≤ μ := by
    calc
      1 = ∑ i, w i * 1 := by simp [hsum]
      _ ≤ μ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hw i)
  have hμhi : μ ≤ K := by
    calc
      μ ≤ ∑ i, w i * K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htK i) (hw i)
      _ = K := by rw [← Finset.sum_mul, hsum, one_mul]
  change (∑ i, w i * max (μ - 2 * t i) 0) ≤ chi K * μ
  by_cases hKeq : K = 1
  · subst K
    have hμ : μ = 1 := le_antisymm hμhi hμlo
    rw [hμ]
    have hz : ∑ i, w i * max (1 - 2 * t i) 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [max_eq_right (by linarith [ht i] : 1 - 2 * t i ≤ 0), mul_zero]
    rw [hz]
    exact mul_nonneg (chi_nonneg (by norm_num)) (by norm_num)
  · have hK' : 1 < K := lt_of_le_of_ne hK (Ne.symm hKeq)
    calc
      (∑ i, w i * max (μ - 2 * t i) 0) ≤
          ∑ i, w i * ((K - t i) / (K - 1) * max (μ - 2) 0) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (chord_bound hK' hμhi (ht i) (htK i)) (hw i)
      _ = (K - μ) / (K - 1) * max (μ - 2) 0 := by
        calc
          _ = (∑ i, w i * (K - t i)) / (K - 1) * max (μ - 2) 0 := by
            rw [Finset.sum_div, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
      _ ≤ chi K * μ := sharp_chord_ratio hK' (by linarith) hμhi

/-- The native proof's j-th compression summand, at arbitrary finite support. -/
theorem weighted_loss_normalized {ι : Type*} [Fintype ι]
    (w t d : ι → ℝ) (K d0 : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hK : 1 ≤ K) (ht : ∀ i, 1 ≤ t i) (htK : ∀ i, t i ≤ K)
    (hd0 : 0 ≤ d0) (hd : ∀ i, 0 ≤ d i) (hdd : ∀ i, d i ≤ d0) :
    let μ := ∑ i, w i * t i;
    -(chi K * d0 * μ) ≤ 2 * (∑ i, w i * (t i * d i)) - μ * (∑ i, w i * d i) := by
  let μ := ∑ i, w i * t i
  change -(chi K * d0 * μ) ≤ 2 * (∑ i, w i * (t i * d i)) - μ * (∑ i, w i * d i)
  have hterm (i : ι) : -d0 * max (μ - 2 * t i) 0 ≤ (2 * t i - μ) * d i := by
    by_cases h : μ ≤ 2 * t i
    · rw [max_eq_right (by linarith : μ - 2 * t i ≤ 0), mul_zero]
      exact mul_nonneg (by linarith) (hd i)
    · rw [max_eq_left (by linarith : 0 ≤ μ - 2 * t i)]
      have hp := mul_le_mul_of_nonneg_left (hdd i) (by linarith : 0 ≤ μ - 2 * t i)
      nlinarith
  have hsumterm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hterm i) (hw i)
  have hpos := weighted_positive_part w t K hw hsum hK ht htK
  dsimp only at hpos
  change (∑ i, w i * max (μ - 2 * t i) 0) ≤ chi K * μ at hpos
  have hscaled := mul_le_mul_of_nonneg_left hpos hd0
  have hleft : (∑ i, w i * (-d0 * max (μ - 2 * t i) 0)) =
      -d0 * ∑ i, w i * max (μ - 2 * t i) 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hright : (∑ i, w i * ((2 * t i - μ) * d i)) =
      2 * (∑ i, w i * (t i * d i)) - μ * (∑ i, w i * d i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hleft, hright] at hsumterm
  nlinarith

/-- The exact unnormalized scalar summand, retaining every endpoint m > 0. -/
theorem weighted_loss {ι : Type*} [Fintype ι]
    (w t d : ι → ℝ) (m M d0 : ℝ)
    (hm : 0 < m) (hmM : m ≤ M)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (ht : ∀ i, m ≤ t i) (htM : ∀ i, t i ≤ M)
    (hd0 : 0 ≤ d0) (hd : ∀ i, 0 ≤ d i) (hdd : ∀ i, d i ≤ d0) :
    let μ := ∑ i, w i * t i;
    -(chi (M / m) * d0 * μ) ≤
      2 * (∑ i, w i * (t i * d i)) - μ * (∑ i, w i * d i) := by
  let μ := ∑ i, w i * t i
  have hK : 1 ≤ M / m := (le_div_iff₀ hm).mpr (by simpa using hmM)
  have hnorm := weighted_loss_normalized w (fun i => t i / m) d (M / m) d0 hw hsum hK
    (fun i => (le_div_iff₀ hm).mpr (by simpa using ht i))
    (fun i => (div_le_div_iff_of_pos_right hm).mpr (htM i)) hd0 hd hdd
  dsimp only at hnorm
  have hmean : (∑ i, w i * (t i / m)) = μ / m := by
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rfl
  have hprod : (∑ i, w i * (t i / m * d i)) = (∑ i, w i * (t i * d i)) / m := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hmean, hprod] at hnorm
  have hdiv : -(chi (M / m) * d0 * μ) / m ≤
      (2 * (∑ i, w i * (t i * d i)) - μ * (∑ i, w i * d i)) / m := by
    convert hnorm using 1 <;> ring
  exact (div_le_div_iff_of_pos_right hm).mp hdiv


end C149.DRE43TraceScalar
