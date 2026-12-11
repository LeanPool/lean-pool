/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixCoeffLimit
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Eq16 Bernoulli Prefix No Gap -/

public section
noncomputable section
open Polynomial Filter
open scoped Topology

namespace C181Broader

private theorem eq16_prefix_survival_step (p : ℕ → ℝ) (n k : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    (eq16BernoulliPrefix p n).coeff k * (1 - p n) ≤
      (eq16BernoulliPrefix p (n + 1)).coeff k := by
  let P := eq16BernoulliPrefix p n
  let b := p n
  have nn := (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1
  have hP : eq16BernoulliPrefix p (n + 1) = (C (1 - b) + C b * X) * P := by
    simp only [eq16BernoulliPrefix, Finset.prod_range_succ_comm, P, b]
  change P.coeff k * (1-b) ≤ _
  rw [hP]
  cases k with
  | zero =>
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]
    rw [mul_comm (P.coeff 0)]
  | succ k =>
    simp only [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]
    rw [mul_comm (P.coeff (k + 1))]
    exact le_add_of_nonneg_right (mul_nonneg (hp₀ n) (nn k))

private theorem eq16_prefix_survival_product (p : ℕ → ℝ) (N m k : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    (eq16BernoulliPrefix p N).coeff k * (∏ i ∈ Finset.range m, (1 - p (i + N))) ≤
      (eq16BernoulliPrefix p (m + N)).coeff k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, show m.succ + N = (m + N) + 1 by omega]
    exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hp₁ (m + N)))).trans
      (eq16_prefix_survival_step p (m + N) k hp₀ hp₁)

private theorem eq16_prefix_survival_sum (p : ℕ → ℝ) (N m : ℕ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) :
    1 - ∑ i ∈ Finset.range m, p (i + N) ≤ ∏ i ∈ Finset.range m, (1 - p (i + N)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have p0 : 0 ≤ p (m + N) := hp₀ _
    have s0 : 0 ≤ ∑ i ∈ Finset.range m, p (i + N) := Finset.sum_nonneg (fun i _ => hp₀ (i + N))
    calc
      _ ≤ (1 - ∑ i ∈ Finset.range m, p (i + N)) * (1 - p (m + N)) := by
        nlinarith only [mul_nonneg p0 s0]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hp₁ (m + N)))

/-- The actual spectral coefficients retain interval support in the limit,
including at deterministic modes. This logical property is stronger than
the adjacent log-concavity inequalities alone. -/
theorem eq16_bernoulli_prefix_limit_noGap (p q : ℕ → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (hp : Summable p)
    (hq : ∀ k, Tendsto (fun n : ℕ => (eq16BernoulliPrefix p n).coeff k) atTop (𝓝 (q k)))
    {i k j : ℕ} (hi : i ≤ k) (hj : k ≤ j) (hqi : 0 < q i) (hqj : 0 < q j) :
    0 < q k := by
  have he : ∀ᶠ N : ℕ in atTop,
      ((∑' m, p (m + N)) < (1 : ℝ) / 2) ∧
      0 < (eq16BernoulliPrefix p N).coeff i ∧ 0 < (eq16BernoulliPrefix p N).coeff j := by
    have hT := tendsto_sum_nat_add p
    exact (hT.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).and
      (((hq i).eventually_const_lt hqi).and ((hq j).eventually_const_lt hqj))
  obtain ⟨N, hTail, hNi, hNj⟩ := he.exists
  obtain ⟨l, u, _, hs⟩ := (eq16_bernoulli_prefix_structure p N hp₀ hp₁).2.1
  have hPos : 0 < (eq16BernoulliPrefix p N).coeff k :=
    (hs k).2 ⟨((hs i).1 hNi).1.trans hi, hj.trans ((hs j).1 hNj).2⟩
  have hsTail : Summable (fun m => p (m + N)) := (summable_nat_add_iff N).2 hp
  have hb (m : ℕ) :
      (eq16BernoulliPrefix p N).coeff k * (1 - ∑' r, p (r + N)) ≤
        (eq16BernoulliPrefix p (m + N)).coeff k := by
    have hFin := hsTail.sum_le_tsum (Finset.range m) (fun r _ => hp₀ (r + N))
    have h₁ := (sub_le_sub_left hFin 1).trans (eq16_prefix_survival_sum p N m hp₀ hp₁)
    exact (mul_le_mul_of_nonneg_left h₁ hPos.le).trans
      (eq16_prefix_survival_product p N m k hp₀ hp₁)
  have hL := (hq k).comp (tendsto_add_atTop_nat N)
  exact (mul_pos hPos (by linarith only [hTail])).trans_le (ge_of_tendsto' hL hb)

end C181Broader
