/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.NormNum

/-! For a finite local particle count, ordinary factorial correlations determine the actual
hole event under a quantitative tail condition. The only probability object needed is the
pushforward of the process under the count map, a probability measure on ℕ. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace U22V

/-- The order-`k` binomial moment of the count measure. -/
def countMoment (ρ : Measure ℕ) (k : ℕ) : ℝ := ∫ n : ℕ, (n.choose k : ℝ) ∂ρ

private def countPartial (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ)

private lemma countPartial_bound (m n : ℕ) :
    |countPartial m n - (if n = 0 then 1 else 0)| ≤ (n.choose m : ℝ) := by
  cases n with
  | zero =>
    have one : countPartial m 0 = 1 := by
      unfold countPartial
      rw [Finset.sum_eq_single (0 : ℕ)]
      · simp
      · intro b _ hb
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
      · simp
    simp [one]
  | succ n =>
    have alt : countPartial m (n+1) = (-1 : ℝ) ^ m * (n.choose m : ℝ) := by
      unfold countPartial
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
    simpa [alt, abs_mul] using (show (n.choose m : ℝ) ≤ ((n+1).choose m : ℝ) from
      by exact_mod_cast Nat.choose_le_succ n m)

/-- Finite inclusion–exclusion approximates the probability of zero particles; the error
is at most the indicated binomial moment. No infinite exchange or Fredholm law is assumed. -/
theorem countVoid_partial_error (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hI : ∀ k, Integrable (fun n : ℕ => (n.choose k : ℝ)) ρ) (m : ℕ) :
    |(∑ k ∈ Finset.range (m+1), (-1 : ℝ)^k * countMoment ρ k) - ρ.real {0}| ≤
      countMoment ρ m := by
  let hole : ℕ → ℝ := ({0} : Set ℕ).indicator (1 : ℕ → ℝ)
  have hhole : Integrable hole ρ := (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  have hole_eq : ∫ n, hole n ∂ρ = ρ.real {0} := integral_indicator_one (measurableSet_singleton 0)
  have ints (k : ℕ) : Integrable (fun n : ℕ => (-1 : ℝ)^k * (n.choose k : ℝ)) ρ :=
    (hI k).const_mul _
  have partI : Integrable (countPartial m) ρ :=
    integrable_finsetSum _ (fun k _ => ints k)
  have part_eq : (∫ n, countPartial m n ∂ρ) =
      ∑ k ∈ Finset.range (m+1), (-1 : ℝ)^k * countMoment ρ k := by
    unfold countPartial countMoment
    rw [integral_finsetSum _ (fun k _ => ints k)]
    simp_rw [integral_const_mul]
  rw [← part_eq, ← hole_eq, ← integral_sub partI hhole]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono (partI.sub hhole).abs (hI m)
  intro n
  by_cases hn : n = 0 <;> simpa [hole, hn] using countPartial_bound m n

/-- The Fredholm partial sums converge to the actual count-zero mass as soon as the
binomial moment at order m goes to zero. -/
theorem countVoid_tendsto (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hI : ∀ k, Integrable (fun n : ℕ => (n.choose k : ℝ)) ρ)
    (hdecay : Tendsto (countMoment ρ) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ k ∈ Finset.range (m+1), (-1 : ℝ)^k * countMoment ρ k)
      atTop (𝓝 (ρ.real {0})) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m => countVoid_partial_error ρ hI m) hdecay

/-- Absolute convergence of the binomial moments gives a genuine Fredholm alternating
series for the probability of the empty observation. -/
theorem countVoid_hasSum (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hI : ∀ k, Integrable (fun n : ℕ => (n.choose k : ℝ)) ρ)
    (hS : Summable (countMoment ρ)) :
    HasSum (fun k => (-1 : ℝ)^k * countMoment ρ k) (ρ.real {0}) := by
  have pos (k : ℕ) : 0 ≤ countMoment ρ k := integral_nonneg (fun _ => Nat.cast_nonneg _)
  apply (hasSum_iff_tendsto_nat_of_summable_norm ?_).2
  · exact (tendsto_add_atTop_iff_nat 1).mp (countVoid_tendsto ρ hI hS.tendsto_atTop_zero)
  · simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pos _)] using hS

end U22V
