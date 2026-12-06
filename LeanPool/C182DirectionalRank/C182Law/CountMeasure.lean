/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.C182Law.FiniteTrials
public import LeanPool.C182DirectionalRank.U22V.CountVoidInversion
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Construction on actual count space, not a formal PGF: normalize occupied
finite spectral subsets and push their cardinalities onto ℕ. -/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory U22V
open scoped Topology
namespace C182Law
variable {I : Type*} [Countable I]
/-- Partition sum of the product weights over all finite subsets of modes. -/
def Z (q : I → ℝ) := ∑' s, monoWt q s
/-- Weight of the finite mode subset `s`, divided by the partition sum. -/
def modeMass (q : I → ℝ) (s : Finset I) := monoWt q s / Z q
/-- Measure on counts obtained by assigning each finite mode subset's mass to its cardinality. -/
def countLaw (q : I → ℝ) : Measure ℕ :=
  Measure.sum fun s : Finset I => (ENNReal.ofReal (modeMass q s)) • Measure.dirac s.card
omit [Countable I] in
theorem mode_nonneg (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (s : Finset I) : 0 ≤ modeMass q s :=
  div_nonneg (Finset.prod_nonneg fun i _ => hn i) (tsum_nonneg fun _t => Finset.prod_nonneg fun i
      _ => hn i)
omit [Countable I] in
theorem mode_sum (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) : HasSum (modeMass q) 1 := by
  change HasSum (fun s => monoWt q s / (∑' t, monoWt q t)) 1
  simpa only [modeMass,Z, div_self (partition_pos q hn hs).ne'] using (wt_summable q hn
      hs).hasSum.div_const (Z q)
omit [Countable I] in
theorem countLaw_prob (q : I → ℝ) (hn : ∀ i,
    0 ≤ q i) (hs : Summable q) : IsProbabilityMeasure (countLaw q) := by
  constructor
  simp only [countLaw,Measure.sum_apply _ MeasurableSet.univ,smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mode_nonneg q hn) (mode_sum q hn hs).summable,
    (mode_sum q hn hs).tsum_eq,ENNReal.ofReal_one]
theorem countLaw_integral (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (f : ℕ → ℝ) :
    (∫ n, f n ∂countLaw q) = (∑' s : Finset I, f s.card * monoWt q s) / Z q := by
  rw [countLaw,integral_sum_dirac (fun _=> ENNReal.ofReal_ne_top)]
  rw [←tsum_div_const];congr 1 with s
  rw [ENNReal.toReal_ofReal (mode_nonneg q hn s),smul_eq_mul,modeMass];ring
theorem countLaw_choose (q : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q) (k : ℕ) :
    Integrable (fun n : ℕ => (n.choose k:ℝ)) (countLaw q) := by
  apply integrable_sum_dirac (fun _=> ENNReal.ofReal_ne_top)
  apply ((wt_choose q hn hs k).div_const (Z q)).congr;intro s
  rw [ENNReal.toReal_ofReal (mode_nonneg q hn s),Real.norm_natCast,modeMass];ring
theorem law_moment_limit (q x : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hx : ∀ i, (1 + q i) * x i = q i) (k : ℕ) :
    Tendsto (fun s : Finset I => ((factorialPoly x s).coeff k).re) atTop (𝓝 (countMoment (countLaw
        q) k)) := by
  have h := (wt_choose q hn hs k).hasSum.comp tendsto_finset_powerset_atTop_atTop
  have m := h.div (wt_partition q hn hs) (partition_pos q hn hs).ne'
  change Tendsto (fun s : Finset I => (∑ t ∈ s.powerset, (t.card.choose k:ℝ)*monoWt q t) /
    (∏ i ∈ s, (1+q i))) atTop _ at m
  have eq (s : Finset I) : (∑ t ∈ s.powerset, (t.card.choose k:ℝ)*monoWt q t) /
      (∏ i ∈ s,(1+q i)) = ((factorialPoly x s).coeff k).re := by
    rw [finite_trial_moment q x hx]
    have hprod : 0 < ∏ i ∈ s, (1 + q i) := Finset.prod_pos (fun i _ => by linarith [hn i])
    field_simp [hprod.ne']
  simpa only [eq,countMoment,countLaw_integral q hn,Z] using m
theorem law_pgf (q x : I → ℝ) (hn : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hx : ∀ i, (1 + q i) * x i = q i) (z : ℝ) :
    HasProd (fun i => 1+(z-1)*x i) (∫ n : ℕ, z^n ∂countLaw q) := by
  have wz := wt_exponential q hn hs z
  have h : HasProd (fun i => 1+z*q i) (∑' s : Finset I, z^s.card*monoWt q s) := by
    apply hasProd_one_add_of_hasSum_prod
    change HasSum (monoWt (fun i => z*q i)) _
    convert wz.hasSum using 1; funext s; exact wt_scale q z s
  have l := Filter.Tendsto.div h (wt_partition q hn hs) (partition_pos q hn hs).ne'
  have eq (s : Finset I) : (∏ i ∈ s,(1+z*q i))/(∏ i ∈ s,(1+q i)) = ∏ i ∈ s,(1+(z-1)*x i) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl;intro i _
    apply (div_eq_iff (by linarith [hn i])).mpr
    linear_combination (1-z)*(hx i)
  change Tendsto (fun s : Finset I => (∏ i ∈ s, (1+z*q i))/(∏ i ∈ s,(1+q i))) atTop _ at l
  simpa only [HasProd,SummationFilter.unconditional_filter,eq,countLaw_integral q hn,Z] using l
end C182Law
