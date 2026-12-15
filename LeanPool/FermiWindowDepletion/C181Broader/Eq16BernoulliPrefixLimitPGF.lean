/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixCoeffLimit
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Eq16 Bernoulli Prefix Limit PGF -/

public section
noncomputable section
open Set Filter Polynomial MeasureTheory
open scoped Topology

namespace C181Broader

private theorem eq16_prefix_eval_series (P : Polynomial ℝ) (z : ℝ) :
    P.eval z = ∑' k : ℕ, P.coeff k * z^k := by
  rw [Polynomial.eval_eq_sum_range]
  symm
  apply tsum_eq_sum
  intro k hk
  have hkk : P.natDegree + 1 ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hkk), zero_mul]

/-- After a zero-padded genuine natural enumeration of native eigenmodes,
the coefficient limit has the same PGF inside the unit disk as the observed
count, whose product is supplied by the exact native Eq. (16). This is not
yet the injection/enumeration or uniqueness of coefficient recovery. -/
theorem eq16_bernoulli_prefix_limit_pgf_natural (p q : ℕ → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hq₀ : ∀ k, 0 ≤ q k ∧ q k ≤ 1)
    (hq : ∀ k, Tendsto (fun n : ℕ => (eq16BernoulliPrefix p n).coeff k) atTop (𝓝 (q k)))
    (ρ : Measure ℕ) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1)
    (hInt : Integrable (fun k : ℕ => z^k) ρ)
    (hProd : HasProd (fun i => (1 - p i) + z * p i) (∫ k : ℕ, z^k ∂ρ)) :
    (∑' k : ℕ, q k * z^k) = ∑' k : ℕ, ρ.real {k} * z^k := by
  let F (n k : ℕ) := (eq16BernoulliPrefix p n).coeff k * z^k
  let g (k : ℕ) := q k * z^k
  have hMeas (f : ℕ → ℝ) : AEStronglyMeasurable f Measure.count :=
    (Measurable.of_discrete (f := f)).aestronglyMeasurable
  have hBound (n k : ℕ) : ‖F n k‖ ≤ z^k := by
    have hnn := (eq16_bernoulli_prefix_structure p n hp₀ hp₁).1 k
    dsimp [F]
    rw [abs_of_nonneg (mul_nonneg hnn (pow_nonneg hz₀ _))]
    exact mul_le_of_le_one_left (pow_nonneg hz₀ _) (eq16_bernoulli_prefix_coeff_le_one p n k hp₀
      hp₁)
  have hBound' (k : ℕ) : ‖g k‖ ≤ z^k := by
    dsimp [g]
    rw [abs_of_nonneg (mul_nonneg (hq₀ k).1 (pow_nonneg hz₀ _))]
    exact mul_le_of_le_one_left (pow_nonneg hz₀ _) (hq₀ k).2
  have hGeo : Integrable (fun k : ℕ => z^k) Measure.count := by
    apply integrable_count_iff.mpr
    have hn : (fun k : ℕ => ‖z^k‖) = (fun k : ℕ => z^k) :=
      funext fun k => Real.norm_of_nonneg (pow_nonneg hz₀ k)
    rw [hn]
    exact summable_geometric_of_lt_one hz₀ hz₁
  have hFn (n : ℕ) : Integrable (F n) Measure.count :=
    hGeo.mono' (hMeas _) (Eventually.of_forall (hBound n))
  have hg : Integrable g Measure.count :=
    hGeo.mono' (hMeas _) (Eventually.of_forall hBound')
  have hDC := tendsto_integral_of_dominated_convergence (μ := (Measure.count : Measure ℕ))
    (F := F) (f := g) (fun k => z^k) (fun _ => hMeas _) hGeo
    (fun n => Eventually.of_forall (hBound n))
    (Eventually.of_forall fun k => (hq k).mul_const (z^k))
  have he (n : ℕ) : (∫ k, F n k ∂Measure.count) = (eq16BernoulliPrefix p n).eval z := by
    rw [integral_countable (hFn n), eq16_prefix_eval_series]
    simp only [count_real_singleton, one_smul, F]
  have he' : (∫ k, g k ∂Measure.count) = ∑' k : ℕ, q k * z^k := by
    rw [integral_countable hg]
    simp only [count_real_singleton, one_smul, g]
  simp_rw [he, he'] at hDC
  have hpoly (n : ℕ) : (eq16BernoulliPrefix p n).eval z =
      ∏ i ∈ Finset.range n, ((1 - p i) + z * p i) := by
    rw [eq16BernoulliPrefix, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [eval_add, eval_C, eval_mul, eval_X, mul_comm (p i) z]
  have ht := hProd.tendsto_prod_nat
  simp_rw [← hpoly] at ht
  exact (tendsto_nhds_unique hDC ht).trans (by
    simpa only [smul_eq_mul] using integral_countable hInt)

end C181Broader
