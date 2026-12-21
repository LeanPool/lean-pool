/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients2
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.HeatPoly
public import Mathlib.Topology.Instances.Real.Lemmas
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charlier polynomials in the low-density scaling

`ubCharlier T j x = ∑_{i + m = j} (−T)^i/i! · C(x, m)` is the signed Poisson evolution
`e^{−TΔ}` of the binomial polynomial `C(·, j)` (`newtonPoisson_polyChoose`). In the variable
`z = (x − r²t)/r` and after division by `r^j` it satisfies the three-term recurrence
`(j + 1) c_{j+1} = (z − j/r) c_j − t c_{j−1}` (`ubCharlierScaled_succ`). This gives at once the
bound `|c_j| ≤ C (1 + |z|)^j`, uniform in `r ≥ 1` and in `x ∈ ℤ`, and the limit
`c_j → e^{−t∂²/2}(z^j/j!)` as `r → ∞`.
-/

public section

open Filter Polynomial
open scoped BigOperators Topology

namespace KPZIdentification.RBM.UniformBound

open KPZDirectedLandscape KPZIdentification.RBM.Formula

/-- The Charlier polynomial `e^{−TΔ} C(·, j)` at the integer `x`. -/
@[expose] noncomputable def ubCharlier (T : ℝ) (j : ℕ) (x : ℤ) : ℝ :=
  ∑ p ∈ Finset.antidiagonal j, (-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2

/-- `r^{−j} e^{−r²tΔ} C(·, j)`. -/
@[expose] noncomputable def ubCharlierScaled (t r : ℝ) (j : ℕ) (x : ℤ) : ℝ :=
  (r ^ j)⁻¹ * ubCharlier (r ^ 2 * t) j x

theorem ubPolyChoose_zero (x : ℤ) : TASEP.polyChoose x 0 = 1 := by
  simp [TASEP.polyChoose]

theorem ubPolyChoose_succ (x : ℤ) (j : ℕ) :
    ((j : ℝ) + 1) * TASEP.polyChoose x (j + 1) = ((x : ℝ) - j) * TASEP.polyChoose x j := by
  unfold TASEP.polyChoose
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem ub_weight_succ (T : ℝ) (i : ℕ) :
    ((i : ℝ) + 1) * ((-T) ^ (i + 1) / ((i + 1).factorial : ℝ)) =
      -T * ((-T) ^ i / (i.factorial : ℝ)) := by
  rw [Nat.factorial_succ]
  push_cast
  have : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem ubCharlier_zero (T : ℝ) (x : ℤ) : ubCharlier T 0 x = 1 := by
  simp [ubCharlier, ubPolyChoose_zero]

private theorem ub_sum_fst_mul (T : ℝ) (j : ℕ) (x : ℤ) :
    ∑ p ∈ Finset.antidiagonal (j + 1),
      (p.1 : ℝ) * ((-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2) =
      -T * ubCharlier T j x := by
  rw [Finset.Nat.sum_antidiagonal_succ, ubCharlier, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  linear_combination TASEP.polyChoose x p.2 * ub_weight_succ T p.1

private theorem ub_sum_snd_mul (T : ℝ) (j : ℕ) (x : ℤ) :
    ∑ p ∈ Finset.antidiagonal (j + 1),
      (p.2 : ℝ) * ((-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2) =
      (x : ℝ) * ubCharlier T j x - ∑ p ∈ Finset.antidiagonal j,
        (p.2 : ℝ) * ((-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2) := by
  rw [Finset.Nat.sum_antidiagonal_succ', ubCharlier, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  linear_combination (-T) ^ p.1 / (p.1.factorial : ℝ) * ubPolyChoose_succ x p.2

private theorem ub_sum_add (T : ℝ) (j : ℕ) (x : ℤ) :
    ∑ p ∈ Finset.antidiagonal j,
      (p.1 : ℝ) * ((-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2) +
    ∑ p ∈ Finset.antidiagonal j,
      (p.2 : ℝ) * ((-T) ^ p.1 / (p.1.factorial : ℝ) * TASEP.polyChoose x p.2) =
      (j : ℝ) * ubCharlier T j x := by
  rw [← Finset.sum_add_distrib, ubCharlier, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : ((p.1 : ℝ) + p.2) = j := by exact_mod_cast Finset.mem_antidiagonal.mp hp
  rw [← h]
  ring

theorem ubCharlier_one (T : ℝ) (x : ℤ) : ubCharlier T 1 x = x - T := by
  simp [ubCharlier, Finset.Nat.antidiagonal_succ, TASEP.polyChoose]
  ring

/-- The three-term recurrence of the Charlier polynomials. -/
theorem ubCharlier_succ_succ (T : ℝ) (j : ℕ) (x : ℤ) :
    ((j : ℝ) + 2) * ubCharlier T (j + 2) x =
      ((x : ℝ) - T - (j + 1)) * ubCharlier T (j + 1) x - T * ubCharlier T j x := by
  have h1 := ub_sum_add T (j + 2) x
  rw [ub_sum_fst_mul T (j + 1), ub_sum_snd_mul T (j + 1)] at h1
  have h2 := ub_sum_add T (j + 1) x
  rw [ub_sum_fst_mul T j] at h2
  push_cast at h1 h2
  linear_combination -h1 - h2

theorem ubCharlierScaled_zero (t r : ℝ) (x : ℤ) : ubCharlierScaled t r 0 x = 1 := by
  simp [ubCharlierScaled, ubCharlier_zero]

theorem ubCharlierScaled_one (t : ℝ) {r : ℝ} (_hr : 0 < r) (x : ℤ) :
    ubCharlierScaled t r 1 x = (x - r ^ 2 * t) / r := by
  rw [ubCharlierScaled, ubCharlier_one, pow_one, div_eq_inv_mul]

theorem ubCharlierScaled_succ (t : ℝ) {r : ℝ} (hr : 0 < r) (j : ℕ) (x : ℤ) :
    ((j : ℝ) + 2) * ubCharlierScaled t r (j + 2) x =
      ((x - r ^ 2 * t) / r - (j + 1) / r) * ubCharlierScaled t r (j + 1) x -
        t * ubCharlierScaled t r j x := by
  have h := ubCharlier_succ_succ (r ^ 2 * t) j x
  unfold ubCharlierScaled
  rw [mul_left_comm, h]
  field_simp
  ring

/-- Polynomial bound, uniform in `r ≥ 1` and `x ∈ ℤ`. -/
theorem ubCharlierScaled_bound {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ x : ℤ,
      |ubCharlierScaled t r j x| ≤ C * (1 + |(x - r ^ 2 * t) / r|) ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨1, zero_le_one, fun r _ x => by simp [ubCharlierScaled_zero]⟩
  | one =>
    refine ⟨1, zero_le_one, fun r hr x => ?_⟩
    rw [ubCharlierScaled_one t (by linarith), one_mul, pow_one]
    linarith
  | more j ih0 ih1 =>
    obtain ⟨C0, hC0, h0⟩ := ih0
    obtain ⟨C1, hC1, h1⟩ := ih1
    refine ⟨((j : ℝ) + 2) * C1 + t * C0, by positivity, fun r hr x => ?_⟩
    have hr0 : 0 < r := by linarith
    set z := (x - r ^ 2 * t) / r
    have hz := abs_nonneg z
    have hb : |z - ((j : ℝ) + 1) / r| ≤ ((j : ℝ) + 2) * (1 + |z|) := by
      have hj : 0 ≤ ((j : ℝ) + 1) / r := by positivity
      have hj' : ((j : ℝ) + 1) / r ≤ (j : ℝ) + 1 := div_le_self (by positivity) hr
      have hnn : 0 ≤ (j : ℝ) * |z| := by positivity
      calc |z - ((j : ℝ) + 1) / r| ≤ |z| + |((j : ℝ) + 1) / r| := abs_sub _ _
        _ ≤ |z| + ((j : ℝ) + 1) := by rw [abs_of_nonneg hj]; linarith
        _ ≤ _ := by nlinarith
    have hrec := ubCharlierScaled_succ t hr0 j x
    have h0' := h0 r hr x
    have h1' := h1 r hr x
    have hpow : (1 + |z|) ^ j ≤ (1 + |z|) ^ (j + 2) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hle : |((j : ℝ) + 2) * ubCharlierScaled t r (j + 2) x| ≤
        (((j : ℝ) + 2) * C1 + t * C0) * (1 + |z|) ^ (j + 2) := by
      rw [hrec]
      calc |(z - ((j : ℝ) + 1) / r) * ubCharlierScaled t r (j + 1) x -
            t * ubCharlierScaled t r j x|
          ≤ |z - ((j : ℝ) + 1) / r| * |ubCharlierScaled t r (j + 1) x| +
              t * |ubCharlierScaled t r j x| := by
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_pos ht]
        _ ≤ ((j : ℝ) + 2) * (1 + |z|) * (C1 * (1 + |z|) ^ (j + 1)) +
              t * (C0 * (1 + |z|) ^ (j + 2)) := by
            gcongr
            exact h0'.trans (by gcongr)
        _ = _ := by ring
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (j : ℝ) + 2)] at hle
    refine le_trans ?_ hle
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])

/-- The limit `e^{−t∂²/2}(X^j/j!)`. -/
@[expose] noncomputable def ubHeatMonomial (t : ℝ) (j : ℕ) : ℝ[X] :=
  rbmHeatPoly (-t) (C ((j.factorial : ℝ)⁻¹) * X ^ j)

theorem ubHeatMonomial_zero (t : ℝ) : ubHeatMonomial t 0 = 1 := by
  simpa [ubHeatMonomial] using rbmHeatPoly_C (-t) 1

private theorem ub_X_mul_monomial (j : ℕ) :
    C ((j : ℝ) + 1) * (C (((j + 1).factorial : ℝ)⁻¹) * X ^ (j + 1)) =
      (X - C 0) * (C ((j.factorial : ℝ)⁻¹) * X ^ j) := by
  have h : ((j : ℝ) + 1) * ((j + 1).factorial : ℝ)⁻¹ = (j.factorial : ℝ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [← mul_assoc, ← C_mul, h, C_0]
  ring

private theorem ub_derivative_monomial (j : ℕ) :
    derivative (C (((j + 1).factorial : ℝ)⁻¹) * X ^ (j + 1) : ℝ[X]) =
      C ((j.factorial : ℝ)⁻¹) * X ^ j := by
  rw [derivative_C_mul_X_pow]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem ubHeatMonomial_one (t : ℝ) : ubHeatMonomial t 1 = X := by
  have h := rbmHeatPoly_X_sub_C_mul (-t) 0 1
  have h1 : rbmHeatPoly (-t) 1 = 1 := by simpa using rbmHeatPoly_C (-t) 1
  have h0 : rbmHeatPoly (-t) 0 = 0 := by simpa using rbmHeatPoly_C (-t) 0
  simpa [ubHeatMonomial, h1, h0] using h

theorem ubHeatMonomial_succ (t : ℝ) (j : ℕ) (z : ℝ) :
    ((j : ℝ) + 2) * (ubHeatMonomial t (j + 2)).eval z =
      z * (ubHeatMonomial t (j + 1)).eval z - t * (ubHeatMonomial t j).eval z := by
  have h := rbmHeatPoly_X_sub_C_mul (-t) 0 (C (((j + 1).factorial : ℝ)⁻¹) * X ^ (j + 1))
  rw [← ub_X_mul_monomial, rbmHeatPoly_C_mul, ub_derivative_monomial] at h
  have he := congrArg (Polynomial.eval z) h
  simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_zero] at he
  push_cast at he
  unfold ubHeatMonomial
  linear_combination he

theorem tendsto_ubCharlierScaled (t : ℝ) {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {x : ℕ → ℤ}
    {z : ℝ} (hx : Tendsto (fun n => ((x n : ℝ) - r n ^ 2 * t) / r n) atTop (𝓝 z)) (j : ℕ) :
    Tendsto (fun n => ubCharlierScaled t (r n) j (x n)) atTop
      (𝓝 ((ubHeatMonomial t j).eval z)) := by
  have hpos : ∀ᶠ n in atTop, 0 < r n := hr.eventually_gt_atTop 0
  induction j using Nat.twoStepInduction with
  | zero => simp [ubCharlierScaled_zero, ubHeatMonomial_zero]
  | one =>
    rw [ubHeatMonomial_one, eval_X]
    exact hx.congr' (hpos.mono fun n hn => (ubCharlierScaled_one t hn _).symm)
  | more j ih0 ih1 =>
    have hj : Tendsto (fun n => ((j : ℝ) + 1) / r n) atTop (𝓝 0) :=
      hr.const_div_atTop _
    have h := (((hx.sub hj).mul ih1).sub (ih0.const_mul t)).const_mul ((j : ℝ) + 2)⁻¹
    have hne : ((j : ℝ) + 2) ≠ 0 := by positivity
    have hlim : ((j : ℝ) + 2)⁻¹ * ((z - 0) * (ubHeatMonomial t (j + 1)).eval z -
        t * (ubHeatMonomial t j).eval z) = (ubHeatMonomial t (j + 2)).eval z := by
      rw [sub_zero, ← ubHeatMonomial_succ, inv_mul_cancel_left₀ hne]
    rw [hlim] at h
    refine h.congr' (hpos.mono fun n hn => ?_)
    dsimp only
    rw [← ubCharlierScaled_succ t hn j (x n), inv_mul_cancel_left₀ hne]

open scoped fwdDiff in
private theorem ub_fwdDiff_polyChoose (i j : ℕ) :
    Δ_[(1 : ℤ)]^[i] (fun z : ℤ => TASEP.polyChoose z j) =
      fun z => if i ≤ j then TASEP.polyChoose z (j - i) else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    unfold fwdDiff
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i + 1), by omega⟩
      have h1 : i + 1 + m - i = m + 1 := by omega
      have h2 : i + 1 + m - (i + 1) = m := by omega
      simp only [h.le, ite_true, Nat.succ_le_of_lt h, h1, h2, TASEP.polyChoose_pascal]
      ring
    · subst h
      simp [ubPolyChoose_zero]
    · simp [show ¬ i ≤ j by omega, show ¬ i + 1 ≤ j by omega]

/-- The host's finite Newton formula evolves `C(·, j)` into the Charlier polynomial. -/
theorem newtonPoisson_polyChoose (d : ℕ) (T : ℝ) {j : ℕ} (hj : j ≤ d) (x : ℤ) :
    TASEP.newtonPoisson d (-T) (fun z => TASEP.polyChoose z j) x = ubCharlier T j x := by
  have hdiff (i : ℕ) : (∑ l ∈ Finset.range (i + 1),
      (-1 : ℝ) ^ (i - l) * (i.choose l : ℝ) * TASEP.polyChoose (x + l) j) =
      if i ≤ j then TASEP.polyChoose x (j - i) else 0 := by
    have h := congrFun (ub_fwdDiff_polyChoose i j) x
    rw [fwdDiff_iter_eq_sum_shift] at h
    rw [← h]
    simp only [nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
  unfold TASEP.newtonPoisson ubCharlier
  simp only [hdiff]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i m => (-T) ^ i / (i.factorial : ℝ) * TASEP.polyChoose x m)]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun i hi => ?_)
    fun i hi => ?_
  · rw [ite_eq_right, mul_zero]
    simp only [Finset.mem_sdiff, Finset.mem_range] at hi
    omega
  · rw [ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]

end KPZIdentification.RBM.UniformBound

end
