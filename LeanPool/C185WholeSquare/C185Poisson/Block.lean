/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-! The occupancy law, including an unreported category for ordinary blocks. -/

@[expose] public section
noncomputable section
open Finset
namespace C185Poisson
variable {ι : Type*} [Fintype ι]

/-- The total number of reported rare labels in a histogram. -/
def total (k : ι → ℕ) := ∑ i, k i
/-- The sum of the single-trial probabilities of the reported labels. -/
def q (p : ι → ℝ) := ∑ i, p i

/-- The multinomial mass of histogram `k` in `n` trials, with unreported mass `1 - q p`. -/
def occ (n : ℕ) (p : ι → ℝ) (k : ι → ℕ) : ℝ :=
  (n.choose (total k) : ℝ) * (Nat.multinomial univ k : ℝ) *
    (∏ i, p i ^ k i) * (1 - q p) ^ (n - total k)

theorem occ_nonneg {n : ℕ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : q p ≤ 1) (k : ι → ℕ) :
    0 ≤ occ n p k := by
  unfold occ
  have : 0 ≤ 1 - q p := sub_nonneg.mpr hq
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (prod_nonneg fun i _ => pow_nonneg (hp i) _))
    (pow_nonneg this _)

theorem occ_hasSum (n : ℕ) (p : ι → ℝ) : HasSum (occ n p) 1 := by
  classical
  let v (j : ℕ) := piAntidiag (univ : Finset ι) j
  have hd : (range (n+1) : Set ℕ).PairwiseDisjoint v := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun k hk hl => hij <| by simpa [v] using
      (((mem_piAntidiag.mp hk).1).symm.trans (mem_piAntidiag.mp hl).1)
  have hz : ∀ k ∉ (range (n+1)).biUnion v, occ n p k = 0 := by
    intro k hk
    have hgt : n < total k := by
      by_contra! h
      exact hk <| mem_biUnion.mpr ⟨total k, mem_range.mpr (by omega), by simp [v,total]⟩
    simp [occ, Nat.choose_eq_zero_of_lt hgt]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) hz using 1
  rw [sum_biUnion hd]
  calc
    1 = (q p + (1-q p)) ^ n := by simp
    _ = ∑ j ∈ range (n+1), (q p)^j * (1-q p)^(n-j) * (n.choose j : ℝ) :=
      add_pow _ _ _
    _ = _ := by
      apply sum_congr rfl; intro j hj
      rw [q, sum_pow_eq_sum_piAntidiag, sum_mul, sum_mul]
      apply sum_congr rfl; intro k hk
      have hjk : total k = j := (mem_piAntidiag.mp hk).1
      simp only [occ, hjk]
      unfold q
      ring

open MeasureTheory ProbabilityTheory
open scoped NNReal
/-- The singleton mass of count vector `k` under independent Poisson laws with rates `r`. -/
def pois (r : ι → ℝ≥0) (k : ι → ℕ) := (Measure.pi (fun i => poissonMeasure (r i))).real {k}

theorem pois_formula (r : ι → ℝ≥0) (k : ι → ℕ) :
    pois r k = Real.exp (-(∑ i, (r i : ℝ))) * (∏ i, (r i : ℝ)^k i) /
      ∏ i, ((k i).factorial : ℝ) := by
  simp only [pois, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    poissonMeasure_singleton]
  simp only [ENNReal.toReal_ofReal
    (by positivity : 0 ≤ Real.exp _ * (_ : ℝ≥0) ^ _ / (Nat.factorial _ : ℝ))]
  rw [prod_div_distrib, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]

theorem pois_hasSum (r : ι → ℝ≥0) : HasSum (pois r) 1 := by
  classical
  let μ := Measure.pi fun i => poissonMeasure (r i)
  have hsum : ∑' k, μ ({k} : Set (ι → ℕ)) = 1 := by
    simpa using (Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ)
  have h := ENNReal.hasSum_toReal (f := fun k => μ ({k} : Set (ι → ℕ))) (by simp [hsum])
  rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hsum, ENNReal.toReal_one] at h
  exact h

end C185Poisson
