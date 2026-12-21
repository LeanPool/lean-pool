/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200PoincareRead

/-! # Poisson Thinning -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace C200.Physical.Jump
variable {X : Type*}

/-- Exact fair-thinning probability of k real proposals in n marked ticks.
It vanishes for all k>n, without any infinite-Reals truncation. -/
def bin (n k : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ n * (n.choose k)

/-- Pascal recursion for marking or discarding the last clock tick. -/
theorem bin_succ (n k : ℕ) : bin (n + 1) (k + 1) = 2⁻¹ * (bin n k + bin n (k + 1)) := by
  simp only [bin, Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring

/-- One-step recursion for the exact binomial transform of arbitrary
nonnegative data; no integrability restriction on the test sequence. -/
theorem binmix_succ (n : ℕ) (F : ℕ → ℝ≥0∞) :
    (∑' k, bin (n + 1) k * F k) =
      2⁻¹ * ((∑' k, bin n k * F k) + (∑' k, bin n k * F (k + 1))) :=
  by
  have zer : bin (n + 1) 0 = 2⁻¹ * bin n 0 := by simp [bin, pow_succ, mul_comm]
  conv_lhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [zer, bin_succ, add_mul, mul_assoc, tsum_add, ENNReal.tsum_mul_left]
  have split := tsum_eq_zero_add' (f := fun k => bin n k * F k) CompleteLattice.summable
  rw [split]
  simp only [mul_add]; ring

/-- After n ticks, the executable lazy kernel is exactly the mixture over
its genuine-jump count, not just a generator with the same invariant law. -/
theorem lazy_steps (K : X → PMF X) (n : ℕ) (x y : X) :
    steps (lazyK K) n x y = ∑' k, bin n k * steps K k x y := by
  induction n generalizing x y with
  | zero =>
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp [bin, steps]
  | succ n ih =>
    rw [binmix_succ, steps_succ_left, PMF.bind_apply]
    change eavg (lazyK K x) (fun z => steps (lazyK K) n z y) = _
    have double := lazy_test K (fun z => steps (lazyK K) n z y) x
    have div := congrArg (fun z : ℝ≥0∞ => 2⁻¹ * z) double
    simp only [← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul] at div
    rw [div]
    simp only [ih]
    congr 2
    unfold eavg
    simp only [← ENNReal.tsum_mul_left]; rw [tsum_comm]; apply tsum_congr; intro k
    rw [steps_succ_left K k x, PMF.bind_apply, ← ENNReal.tsum_mul_left]; apply tsum_congr;
    intro z; ring

/-- Split a Poisson clock atom into two independent equal-rate clock atoms.
Both the no-real-jump and zero-rate cases are included. -/
theorem poisson_split_atom (a : ℝ≥0) (j k : ℕ) :
    (poissonMeasure (2 * a)).toPMF (j + k) * bin (j + k) k =
      (poissonMeasure a).toPMF j * (poissonMeasure a).toPMF k :=
  by
  have breal :
    bin (j + k) k = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + k) * ((j + k).choose k : ℕ)) :=
    by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simp [bin, ENNReal.ofReal_inv_of_pos]
  rw [breal]
  simp only [Measure.toPMF_apply, poissonMeasure_singleton, NNReal.coe_mul, NNReal.coe_ofNat]
  rw [←
    ENNReal.ofReal_mul
      (show 0 ≤ Real.exp (-(2 * (a : ℝ))) * (2 * (a : ℝ)) ^ (j + k) / (j + k).factorial by
        positivity),
    ←
    ENNReal.ofReal_mul
      (show 0 ≤ Real.exp (-(a : ℝ)) * (a : ℝ) ^ j / j.factorial by positivity)]
  congr 1
  have rat :
    ((j + k).choose k : ℝ) / ((j + k).factorial : ℝ) =
      1 / ((j.factorial : ℝ) * k.factorial) :=
    by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul, ← mul_assoc]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j k
  have powers : ((2 : ℝ) * a) ^ (j + k) * (2⁻¹ : ℝ) ^ (j + k) = (a : ℝ) ^ (j + k) := by
    rw [← mul_pow]; congr 1; ring
  rw [show -(2 * (a : ℝ)) = -(a : ℝ) + -(a : ℝ) by ring, Real.exp_add]
  calc
    _ =
        (Real.exp (-(a : ℝ)) * Real.exp (-(a : ℝ))) *
            (((2 : ℝ) * a) ^ (j + k) * (2⁻¹ : ℝ) ^ (j + k)) *
          (((j + k).choose k : ℝ) / (j + k).factorial) :=
      by ring
    _ = _ := by rw [rat, powers, pow_add]; ring

/-- The marginal number of retained proposals has exactly the original Poisson law. -/
theorem clock_thin (a : ℝ≥0) (k : ℕ) :
    (∑' n, (poissonMeasure (2 * a)).toPMF n * bin n k) = (poissonMeasure a).toPMF k :=
  by
  let F (n : ℕ) := (poissonMeasure (2 * a)).toPMF n * bin n k
  have low : ∑ n ∈ Finset.range k, F n = 0 :=
    Finset.sum_eq_zero
      (fun n hn => by simp [F, bin, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hn)])
  change (∑' n, F n) = _
  have tot : (∑ n ∈ Finset.range k, F n) + ∑' j, F (j + k) = ∑' n, F n :=
    Summable.sum_add_tsum_nat_add' CompleteLattice.summable
  rw [← tot, low, zero_add]
  change (∑' j, (poissonMeasure (2 * a)).toPMF (j + k) * bin (j + k) k) = _
  simp only [poisson_split_atom, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact physical clock identity, as stochastic kernels at every time;
the mathematical lazy-clock proof therefore predicts the real Poisson chain,
not an artificial rescaling of the read schedule. -/
theorem native_thinning (K : X → PMF X) (rate t : ℝ≥0) (x : X) :
    heat (lazyK K) (2 * rate) t x = heat K rate t x :=
  by
  apply PMF.ext; intro y
  simp only [heat, PMF.bind_apply, lazy_steps, mul_assoc, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]; apply tsum_congr; intro k
  simp only [← mul_assoc, ENNReal.tsum_mul_right]
  change (∑' i, (poissonMeasure ((2 * rate) * t)).toPMF i * bin i k) * steps K k x y = _
  rw [show (2 * rate) * t = 2 * (rate * t) from mul_assoc ..]
  exact congrArg (fun z : ℝ≥0∞ => z * steps K k x y) (clock_thin (rate * t) k)

end C200.Physical.Jump
