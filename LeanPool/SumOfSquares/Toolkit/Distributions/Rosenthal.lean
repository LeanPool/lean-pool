/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Distributions.MomentComparison
public import LeanPool.SumOfSquares.Toolkit.Distributions.PolynomialMoments.Basic
public import LeanPool.SumOfSquares.Toolkit.Inequalities.AMGM
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rosenthal's inequality

Let `Xᵢ`, `i ∈ ι`, be independent random variables with moments `E[Xᵢ^k] = m i k`
(`SoS.indepExpect`), normalized and centered (`m i 0 = 1`, `m i 1 = 0`) and positive up to degree
`t` (`SoS.IsPosMoment`), with `σᵢ² = E[Xᵢ²]` and `Mᵢ = E[Xᵢ^{2t}]`; the odd moments need not
vanish.

* **Rosenthal's inequality** (`SoS.Derives.rosenthal`):
  `E (∑ᵢ aᵢ Xᵢ)^{2t} ≤ (4t)^t (∑ᵢ σᵢ² aᵢ²)^t + (2t)^{2t} ∑ᵢ Mᵢ aᵢ^{2t}` for indeterminates `aᵢ`,
  from no hypotheses, in degree `2t` and size `(4t)^t (∑ᵢ σᵢ²)^t + ((2t)^{2t} + n^{2t-1}) ∑ᵢ Mᵢ`,
  `n = |ι|`. The difference is a sum of squares in `a` (`SoS.isSumSq_rosenthal`).

**Proof sketch.** Let `uᵢ = aᵢ xᵢ`, `S = ∑ᵢ uᵢ`, `Sᵢ = S - uᵢ`, `V = ∑ᵢ σᵢ² aᵢ²`,
`W = ∑ᵢ Mᵢ aᵢ^{2t}`, and `q = 2t - 2`. The expectation over `x` maps sums of squares of degree at
most `2t` in `x` to sums of squares in `a` (`SoS.isSumSq_indepExpect_of_isSumSq`), and
`E[uᵢʲ F] = E[Xᵢʲ] aᵢʲ E[F]` for `F` not involving `xᵢ`.

1. Centering: `E[S^{2t}] = ∑ᵢ E[uᵢ (S^{2t-1} - Sᵢ^{2t-1})]`, as `E[uᵢ Sᵢ^{2t-1}] = 0`.
2. In two variables, `4t u² v^q + 2 (2t)^{2t-1} u^{2t} - u ((v + u)^{2t-1} - v^{2t-1})` is a sum
   of squares: by the binomial theorem, up to nonnegative multiples of `u² v^q` and `u^{2t}` it is
   `∑_{j ≤ q} C(q + 1, j + 1) q^{-(j+1)} u² Dⱼ` with the weighted AM–GM terms
   `Dⱼ = j (q u)^q + (q - j) v^q - q (q u)^j v^{q-j}`, and its coefficients of `u² v^q` and
   `u^{2t}` are `(q + 1)((1 + 1/q)^q - 1) ≤ 2 (q + 1)` and at most `(q + 1)^{q+1}`. For `t = 1`
   it is `7 u²`.
3. At `u = uᵢ`, `v = Sᵢ`, under the expectation and summed over `i`, with the tangent line
   inequality `E[S^q] - E[Sᵢ^q] = E[(Sᵢ + uᵢ)^q - Sᵢ^q - q uᵢ Sᵢ^{q-1}] ≥ 0`:
   `4t V E[S^q] + 2 (2t)^{2t-1} W - E[S^{2t}]` is a sum of squares.
4. Young's inequality `(t - 1) Z^t + U^t - t Z^{t-1} U ≥ 0` at `Z = S²` and `U = 4t V`, under the
   expectation, plus `t` times step 3.

If `σᵢ² = 1` and `Mᵢ ≤ K^{2t}`, then `E⟨a, X⟩^{2t} ≤ ((4t)^t + (2tK)^{2t}) ‖a‖^{2t}`, since
`∑ᵢ aᵢ^{2t} ≤ ‖a‖^{2t}`.

## References

* [H. P. Rosenthal, *On the subspaces of L^p (p > 2) spanned by sequences of independent random
  variables*][Ros70]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Rosenthal

/-! ### Binomial sums -/

/-- `∑_{j < n} C(n, j + 1) x^{j+1} = (1 + x)^n - 1`. -/
private theorem sum_choose_succ_mul_pow (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, (n.choose (j + 1) : ℝ) * x ^ (j + 1) = (1 + x) ^ n - 1 := by
  have h := add_pow x 1 n
  rw [sum_range_succ'] at h
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [add_comm 1 x, h, add_sub_cancel_right]
  exact sum_congr rfl fun j _ ↦ mul_comm _ _

/-- `(1 + 1/q)^q ≤ 3`. -/
private theorem one_add_inv_pow_le {q : ℕ} (hq : q ≠ 0) : (1 + (q : ℝ)⁻¹) ^ q ≤ 3 := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  calc (1 + (q : ℝ)⁻¹) ^ q ≤ Real.exp (q : ℝ)⁻¹ ^ q :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q : ℝ)⁻¹]) q
    _ = Real.exp 1 := by rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hq']
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- The coefficient of `u² v^q` in the two-variable certificate is
`∑_{j ≤ q} C(q + 1, j + 1) q^{-(j+1)} (q - j) = (q + 1)((1 + 1/q)^q - 1) ≤ 2 (q + 1)`. -/
private theorem sum_coeff_v_le {q : ℕ} (hq : q ≠ 0) :
    ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) * ((q - j : ℕ) : ℝ) ≤
      2 * (q + 1) := by
  have e : ∀ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) *
      ((q - j : ℕ) : ℝ) = (q + 1) * ((q.choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1)) := fun j _ ↦ by
    have h := Nat.choose_mul_succ_eq q (j + 1)
    rw [show q + 1 - (j + 1) = q - j by omega] at h
    have h' : ((q.choose (j + 1) : ℕ) : ℝ) * (q + 1) =
        ((q + 1).choose (j + 1) : ℕ) * (q - j : ℕ) := by exact_mod_cast h
    linear_combination (q : ℝ)⁻¹ ^ (j + 1) * h'.symm
  rw [sum_congr rfl e, ← mul_sum, sum_range_succ, Nat.choose_succ_self, Nat.cast_zero, zero_mul,
    add_zero, sum_choose_succ_mul_pow]
  have := one_add_inv_pow_le hq
  nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- The coefficient of `u^{q+2}` in the two-variable certificate is at most `(q + 1)^{q+1}`. -/
private theorem sum_coeff_u_le {q : ℕ} (hq : q ≠ 0) :
    ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) * ((j : ℝ) * q ^ q) ≤
      (q + 1) ^ (q + 1) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  calc _ ≤ ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) * q ^ (q + 1) :=
        sum_le_sum fun j hj ↦ by
          have hj' : (j : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
          gcongr
          rw [pow_succ']
          gcongr
    _ = q ^ (q + 1) * ((1 + (q : ℝ)⁻¹) ^ (q + 1) - 1) := by
        rw [← sum_mul, mul_comm, sum_choose_succ_mul_pow]
    _ ≤ q ^ (q + 1) * (1 + (q : ℝ)⁻¹) ^ (q + 1) := by
        gcongr
        linarith
    _ = (q + 1) ^ (q + 1) := by
        rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ hq']

/-! ### Two variables -/

section TwoVariables

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **Weighted AM–GM** for two powers of even degree `q`: `j y^q + (q - j) z^q - q y^j z^{q-j}` is
a sum of squares. -/
private theorem isSumSq_amgm (y z : R) {q j : ℕ} (hj : j ≤ q) (hq : Even q) :
    IsSumSq ((j : ℝ) • y ^ q + ((q - j : ℕ) : ℝ) • z ^ q - (q : ℝ) • (y ^ j * z ^ (q - j))) := by
  have h := (Derives.amgm_pow_weighted (univ : Finset (Fin 2)) ![j, q - j]
    (by simp [Fin.sum_univ_two]; omega) hq).isSumSq_of_empty.map
    (aeval ![y, z] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] R)
  convert h using 1
  simp [Fin.sum_univ_two, Fin.prod_univ_two, Algebra.smul_def]

/-- **The tangent line inequality**: `(v + u)^{2s} - v^{2s} - 2s u v^{2s-1}` is a sum of
squares. -/
private theorem isSumSq_tangent (u v : R) (s : ℕ) :
    IsSumSq ((v + u) ^ (2 * s) - v ^ (2 * s) - (2 * s : ℝ) • (u * v ^ (2 * s - 1))) := by
  rcases s with _ | n
  · simp
  have h := (isSumSq_pow_tangent (X 1 + X 0 : MvPolynomial (Fin 2) ℝ) (X 1)
    (n := n + 1) (by omega)).map (aeval ![u, v] : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] R)
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at h ⊢
  convert h using 1
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Algebra.smul_def, map_natCast, map_ofNat, map_one, Nat.cast_add,
    Nat.cast_one]
  ring

/-- The binomial theorem:
`u ((v + u)^{q+1} - v^{q+1}) = ∑_{j ≤ q} C(q + 1, j + 1) u^{j+2} v^{q-j}`. -/
private theorem mul_add_pow_sub_pow (u v : R) (q : ℕ) :
    u * ((v + u) ^ (q + 1) - v ^ (q + 1)) =
      ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) • (u ^ (j + 2) * v ^ (q - j)) := by
  rw [add_comm v u, add_pow, sum_range_succ']
  simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero,
    add_sub_cancel_right]
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, show q + 1 - (j + 1) = q - j by omega]
  ring

/-- The weighted AM–GM terms of the two-variable certificate add up to
`A u² v^q + α u^{q+2} - u ((v + u)^{q+1} - v^{q+1})`, with
`wⱼ = C(q + 1, j + 1) q^{-(j+1)}`, `A = ∑ⱼ wⱼ (q - j)`, and `α = ∑ⱼ wⱼ j q^q`. -/
private theorem sum_smul_amgm (u v : R) {q : ℕ} (hq : q ≠ 0) :
    ∑ j ∈ range (q + 1), (((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1)) •
      (u ^ 2 * ((j : ℝ) • ((q : ℝ) • u) ^ q + ((q - j : ℕ) : ℝ) • v ^ q -
        (q : ℝ) • (((q : ℝ) • u) ^ j * v ^ (q - j)))) =
      (∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) *
          ((q - j : ℕ) : ℝ)) • (u ^ 2 * v ^ q) +
        (∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) *
          ((j : ℝ) * q ^ q)) • u ^ (q + 2) - u * ((v + u) ^ (q + 1) - v ^ (q + 1)) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  rw [mul_add_pow_sub_pow, sum_smul, sum_smul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hw : ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) * q * q ^ j =
      ((q + 1).choose (j + 1) : ℝ) := by
    rw [mul_assoc, mul_assoc, ← pow_succ', inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq'), mul_one]
  have hw' := congrArg (algebraMap ℝ R) hw
  simp only [map_mul, map_pow] at hw'
  simp only [Algebra.smul_def, map_mul, map_pow]
  linear_combination (-(u ^ (j + 2) * v ^ (q - j))) * hw'

/-- **The two-variable certificate**:
`4(s + 1) u² v^{2s} + 2 (2s + 2)^{2s+1} u^{2s+2} - u ((v + u)^{2s+1} - v^{2s+1})` is a sum of
squares. -/
private theorem isSumSq_cert (u v : R) (s : ℕ) :
    IsSumSq ((4 * (s + 1) : ℝ) • (u ^ 2 * v ^ (2 * s)) +
      (2 * (2 * s + 2) ^ (2 * s + 1) : ℝ) • u ^ (2 * s + 2) -
        u * ((v + u) ^ (2 * s + 1) - v ^ (2 * s + 1))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · convert (Real.isSquare_iff.2 (by norm_num : (0 : ℝ) ≤ 7)).isSumSq.smul (IsSumSq.sq u)
      using 1
    simp only [Algebra.smul_def, Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_add, pow_one,
      add_sub_cancel_left]
    have h7 : algebraMap ℝ R 7 = algebraMap ℝ R 4 + algebraMap ℝ R (2 * 2) - 1 := by
      rw [← map_add, ← map_one (algebraMap ℝ R), ← map_sub]
      norm_num
    rw [h7]
    ring
  set q := 2 * s with hqdef
  have hq : q ≠ 0 := by omega
  have hqe : Even q := ⟨s, two_mul s⟩
  have hq2 : (q : ℝ) = 2 * s := by rw [hqdef]; push_cast; ring
  set A := ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) *
    ((q - j : ℕ) : ℝ)
  set α := ∑ j ∈ range (q + 1), ((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1) *
    ((j : ℝ) * q ^ q)
  have hA : A ≤ 4 * (s + 1) := by linarith [sum_coeff_v_le hq]
  have hα : α ≤ 2 * (2 * s + 2) ^ (q + 1) := by
    have h1 : ((q : ℝ) + 1) ^ (q + 1) ≤ (2 * s + 2) ^ (q + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (0 : ℝ) ≤ (2 * s + 2) ^ (q + 1) := by positivity
    linarith [sum_coeff_u_le hq]
  have hsum : IsSumSq (∑ j ∈ range (q + 1), (((q + 1).choose (j + 1) : ℝ) * (q : ℝ)⁻¹ ^ (j + 1)) •
      (u ^ 2 * ((j : ℝ) • ((q : ℝ) • u) ^ q + ((q - j : ℕ) : ℝ) • v ^ q -
        (q : ℝ) • (((q : ℝ) • u) ^ j * v ^ (q - j))))) :=
    IsSumSq.sum fun j hj ↦ (Real.isSquare_iff.2 (by positivity)).isSumSq.smul
      ((IsSumSq.sq u).mul (isSumSq_amgm _ v (Nat.lt_succ_iff.1 (mem_range.1 hj)) hqe))
  rw [sum_smul_amgm u v hq] at hsum
  have h := (hsum.add ((Real.isSquare_iff.2 (sub_nonneg.2 hA)).isSumSq.smul
    (IsSumSq.sq (u * v ^ s)))).add ((Real.isSquare_iff.2 (sub_nonneg.2 hα)).isSumSq.smul
      (IsSumSq.sq (u ^ (s + 1))))
  convert h using 1
  simp only [Algebra.smul_def, map_sub]
  ring

end TwoVariables

/-! ### Independent coordinates -/

variable {ι : Type*} [Fintype ι] {m : ι → ℕ → ℝ}

omit [Fintype ι] in
private theorem totalDegree_X_mul_le (i : ι) :
    (C (X i) * X i : MvPolynomial ι (MvPolynomial ι ℝ)).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le

/-- `E[1] = 1`. -/
private theorem indepExpect_one (hone : ∀ i, m i 0 = 1) :
    indepExpect m (1 : MvPolynomial ι (MvPolynomial ι ℝ)) = 1 := by
  simp [indepExpect_eq_momentExpect, momentExpect_one, hone]

section Rest

variable [DecidableEq ι]

/-- The pairing without the coordinate `i`: `Sᵢ = ∑_{j ≠ i} aⱼ xⱼ`. -/
private noncomputable def rest (i : ι) : MvPolynomial ι (MvPolynomial ι ℝ) :=
  ∑ j ∈ univ.erase i, C (X j) * X j

private theorem rest_add (i : ι) : rest i + C (X i) * X i = pairing := by
  rw [rest, add_comm, pairing]
  exact add_sum_erase _ (fun j ↦ C (X j) * X j) (mem_univ i)

private theorem totalDegree_rest_le (i : ι) : (rest i).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun j _ ↦ totalDegree_X_mul_le j

/-- `Sᵢ^d` does not involve `xᵢ`. -/
private theorem rest_pow_free (i : ι) (d : ℕ) : ∀ β ∈ (rest i ^ d).support, β i = 0 := by
  have h : degreeOf i (rest i) = 0 := Nat.le_zero.1 ((degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j hj ↦ (degreeOf_C_mul_le _ _ _).trans_eq (by
      rw [degreeOf_X, ite_eq_right (Ne.symm (ne_of_mem_erase hj))])))
  exact fun β hβ ↦ Nat.le_zero.1 ((le_degreeOf_of_mem_support i hβ).trans
    ((degreeOf_pow_le _ _ _).trans_eq (by rw [h, mul_zero])))

/-- **Independence**: `E[uᵢʲ Sᵢ^d] = E[Xᵢʲ] aᵢʲ E[Sᵢ^d]` for `uᵢ = aᵢ xᵢ`. -/
private theorem indepExpect_mul_rest_pow (hone : ∀ i, m i 0 = 1) (i : ι) (j d : ℕ) :
    indepExpect m ((C (X i) * X i) ^ j * rest i ^ d) =
      m i j • (X i ^ j * indepExpect m (rest i ^ d)) := by
  rw [mul_pow, mul_assoc, ← map_pow, indepExpect_eq_momentExpect, momentExpect_C_mul,
    ← indepExpect_eq_momentExpect, indepExpect_X_pow_mul (hone i) (rest_pow_free i d),
    mul_smul_comm]

/-- **Centering**: `E[S^{n+2}] = ∑ᵢ E[uᵢ (S^{n+1} - Sᵢ^{n+1})]`, as `E[uᵢ Sᵢ^{n+1}] = 0`. -/
private theorem indepExpect_pairing_pow_eq_sum (hone : ∀ i, m i 0 = 1)
    (hcenter : ∀ i, m i 1 = 0) (n : ℕ) :
    indepExpect m (pairing ^ (n + 2)) =
      ∑ i, indepExpect m (C (X i) * X i * (pairing ^ (n + 1) - rest i ^ (n + 1))) := by
  have h : (pairing ^ (n + 2) : MvPolynomial ι (MvPolynomial ι ℝ)) =
      ∑ i, (C (X i) * X i * (pairing ^ (n + 1) - rest i ^ (n + 1)) +
        (C (X i) * X i) ^ 1 * rest i ^ (n + 1)) := by
    rw [pow_succ']
    nth_rw 1 [pairing]
    rw [sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h, indepExpect_eq_momentExpect, momentExpect_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := indepExpect_mul_rest_pow hone i 1 (n + 1)
  rw [hcenter, zero_smul, indepExpect_eq_momentExpect] at h1
  rw [momentExpect_add, h1, add_zero, indepExpect_eq_momentExpect]

/-- **Deleting a coordinate**: `E[S^{2s}] - E[Sᵢ^{2s}]` is a sum of squares in `a`. -/
private theorem isSumSq_indepExpect_sub_rest (hone : ∀ i, m i 0 = 1) (hcenter : ∀ i, m i 1 = 0)
    {s : ℕ} (hpos : ∀ i, IsPosMoment (m i) (s + 1)) (i : ι) :
    IsSumSq (indepExpect m (pairing ^ (2 * s)) - indepExpect m (rest i ^ (2 * s))) := by
  have hu := totalDegree_X_mul_le i
  have hv := totalDegree_rest_le i
  have hdeg : ((rest i + C (X i) * X i) ^ (2 * s) - rest i ^ (2 * s) -
      (2 * s : ℝ) • (C (X i) * X i * rest i ^ (2 * s - 1))).totalDegree ≤ 2 * (s + 1) := by
    refine (totalDegree_sub_le_of_le (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le _
      ((totalDegree_add_le_of_le hv hu).trans_eq (max_self 1))) (totalDegree_pow_le_of_le _ hv))
      ((totalDegree_smul_le _ _).trans
        (totalDegree_mul_le_of_le hu (totalDegree_pow_le_of_le _ hv)))).trans ?_
    omega
  have h := isSumSq_indepExpect_of_isSumSq hpos (isSumSq_tangent (C (X i) * X i) (rest i) s) hdeg
  have h1 := indepExpect_mul_rest_pow hone i 1 (2 * s - 1)
  rw [hcenter, zero_smul, pow_one] at h1
  rw [rest_add] at h
  simp only [indepExpect_eq_momentExpect, momentExpect_sub, momentExpect_smul] at h h1 ⊢
  rwa [h1, smul_zero, sub_zero] at h

/-- **One coordinate**: the two-variable certificate at `u = uᵢ`, `v = Sᵢ`, under `E`:
`4(s + 1) E[Xᵢ²] aᵢ² E[Sᵢ^{2s}] + 2 (2s + 2)^{2s+1} E[Xᵢ^{2s+2}] aᵢ^{2s+2} -
E[uᵢ (S^{2s+1} - Sᵢ^{2s+1})]` is a sum of squares in `a`. -/
private theorem isSumSq_indepExpect_cert (hone : ∀ i, m i 0 = 1) {s : ℕ}
    (hpos : ∀ i, IsPosMoment (m i) (s + 1)) (i : ι) :
    IsSumSq ((4 * (s + 1) : ℝ) • (m i 2 • (X i ^ 2 * indepExpect m (rest i ^ (2 * s)))) +
      (2 * (2 * s + 2) ^ (2 * s + 1) : ℝ) • (m i (2 * s + 2) • X i ^ (2 * s + 2)) -
        indepExpect m (C (X i) * X i * (pairing ^ (2 * s + 1) - rest i ^ (2 * s + 1)))) := by
  have hu := totalDegree_X_mul_le i
  have hv := totalDegree_rest_le i
  have hdeg : ((4 * (s + 1) : ℝ) • ((C (X i) * X i) ^ 2 * rest i ^ (2 * s)) +
      (2 * (2 * s + 2) ^ (2 * s + 1) : ℝ) • (C (X i) * X i) ^ (2 * s + 2) -
        C (X i) * X i * ((rest i + C (X i) * X i) ^ (2 * s + 1) - rest i ^ (2 * s + 1))
          ).totalDegree ≤ 2 * (s + 1) := by
    refine (totalDegree_sub_le_of_le (totalDegree_add_le_of_le ((totalDegree_smul_le _ _).trans
      (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le _ hu) (totalDegree_pow_le_of_le _ hv)))
      ((totalDegree_smul_le _ _).trans (totalDegree_pow_le_of_le _ hu)))
      (totalDegree_mul_le_of_le hu (totalDegree_sub_le_of_le (totalDegree_pow_le_of_le _
        ((totalDegree_add_le_of_le hv hu).trans_eq (max_self 1)))
        (totalDegree_pow_le_of_le _ hv)))).trans ?_
    omega
  have h := isSumSq_indepExpect_of_isSumSq hpos (isSumSq_cert (C (X i) * X i) (rest i) s) hdeg
  have h2 := indepExpect_mul_rest_pow hone i 2 (2 * s)
  have h3 := indepExpect_mul_rest_pow hone i (2 * s + 2) 0
  simp only [pow_zero, mul_one, indepExpect_one hone] at h3
  rw [rest_add] at h
  simp only [indepExpect_eq_momentExpect, momentExpect_sub, momentExpect_add,
    momentExpect_smul] at h h2 h3 ⊢
  rwa [h2, h3] at h

end Rest

/-- **All coordinates**: with `V = ∑ᵢ E[Xᵢ²] aᵢ²` and `W = ∑ᵢ E[Xᵢ^{2s+2}] aᵢ^{2s+2}`,
`4(s + 1) V E[S^{2s}] + 2 (2s + 2)^{2s+1} W - E[S^{2s+2}]` is a sum of squares in `a`. -/
private theorem isSumSq_indepExpect_comb (hone : ∀ i, m i 0 = 1) (hcenter : ∀ i, m i 1 = 0)
    {s : ℕ} (hpos : ∀ i, IsPosMoment (m i) (s + 1)) :
    IsSumSq ((4 * (s + 1) : ℝ) • ((∑ i, C (m i 2) * X i ^ 2) * indepExpect m (pairing ^ (2 * s))) +
      (2 * (2 * s + 2) ^ (2 * s + 1) : ℝ) • ∑ i, C (m i (2 * s + 2)) * X i ^ (2 * s + 2) -
        indepExpect m (pairing ^ (2 * s + 2))) := by
  classical
  have h1 := IsSumSq.sum fun i (_ : i ∈ univ) ↦ isSumSq_indepExpect_cert hone hpos i
  have h2 := IsSumSq.sum fun i (_ : i ∈ univ) ↦
    (Real.isSquare_iff.2 (by positivity : (0 : ℝ) ≤ 4 * (s + 1))).isSumSq.smul
      ((Real.isSquare_iff.2 ((hpos i).two_mul_nonneg (by omega : 1 ≤ s + 1))).isSumSq.smul
        ((IsSumSq.sq (X i)).mul (isSumSq_indepExpect_sub_rest hone hcenter hpos i)))
  convert h1.add h2 using 1
  rw [indepExpect_pairing_pow_eq_sum hone hcenter, ← sum_add_distrib, sum_mul, smul_sum,
    smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_C_mul, mul_one]
  ring

/-- **Young's inequality** `(t - 1) Z^t + U^t - t Z^{t-1} U ≥ 0` under `E`, at `t = s + 1`,
`Z = S²`, and `U = 4(s + 1) V` for `V = ∑ᵢ E[Xᵢ²] aᵢ²`. -/
private theorem isSumSq_indepExpect_young (hone : ∀ i, m i 0 = 1) {s : ℕ}
    (hpos : ∀ i, IsPosMoment (m i) (s + 1)) :
    IsSumSq ((s : ℝ) • indepExpect m (pairing ^ (2 * s + 2)) +
      ((4 * (s + 1) : ℝ) ^ (s + 1)) • (∑ i, C (m i 2) * X i ^ 2) ^ (s + 1) -
        (((s : ℝ) + 1) * (4 * (s + 1))) •
          ((∑ i, C (m i 2) * X i ^ 2) * indepExpect m (pairing ^ (2 * s)))) := by
  set V : MvPolynomial ι ℝ := ∑ i, C (m i 2) * X i ^ 2
  have hV : IsSumSq V := IsSumSq.sum fun i _ ↦
    isSumSq_C_mul ((hpos i).two_mul_nonneg (by omega : 1 ≤ s + 1)) (IsSumSq.sq _)
  have hb : IsSumSq ((4 * (s + 1) : ℝ) • C V : MvPolynomial ι (MvPolynomial ι ℝ)) :=
    (Real.isSquare_iff.2 (by positivity)).isSumSq.smul (hV.map C)
  have hy := isSumSq_young_of_isSumSq (IsSumSq.sq pairing) hb (q := s + 1) (by omega)
  have e : (((s + 1 : ℕ) : MvPolynomial ι (MvPolynomial ι ℝ)) - 1) * (pairing ^ 2) ^ (s + 1) +
      ((4 * (s + 1) : ℝ) • C V) ^ (s + 1) -
        ((s + 1 : ℕ) : MvPolynomial ι (MvPolynomial ι ℝ)) * (pairing ^ 2) ^ (s + 1 - 1) *
          ((4 * (s + 1) : ℝ) • C V) =
      (s : ℝ) • pairing ^ (2 * s + 2) + ((4 * (s + 1) : ℝ) ^ (s + 1)) • C (V ^ (s + 1)) -
        (((s : ℝ) + 1) * (4 * (s + 1))) • (C V * pairing ^ (2 * s)) := by
    rw [smul_pow]
    simp only [Algebra.smul_def, map_pow, map_mul, map_add, map_natCast, map_ofNat, map_one,
      Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, ← pow_mul]
    ring
  rw [e] at hy
  have hdeg : ((s : ℝ) • pairing ^ (2 * s + 2) + ((4 * (s + 1) : ℝ) ^ (s + 1)) • C (V ^ (s + 1)) -
      (((s : ℝ) + 1) * (4 * (s + 1))) • (C V * pairing ^ (2 * s)) :
        MvPolynomial ι (MvPolynomial ι ℝ)).totalDegree ≤ 2 * (s + 1) := by
    refine (totalDegree_sub_le_of_le (totalDegree_add_le_of_le ((totalDegree_smul_le _ _).trans
      (totalDegree_pairing_pow_le _)) ((totalDegree_smul_le _ _).trans (totalDegree_C _).le))
      ((totalDegree_smul_le _ _).trans (totalDegree_mul_le_of_le (totalDegree_C _).le
        (totalDegree_pairing_pow_le _)))).trans ?_
    omega
  have h := isSumSq_indepExpect_of_isSumSq hpos hy hdeg
  have h0 : (∏ i, m i ((0 : ι →₀ ℕ) i)) = 1 := by simp [hone]
  simp only [indepExpect_eq_momentExpect, momentExpect_sub, momentExpect_add, momentExpect_smul,
    momentExpect_C, momentExpect_C_mul, h0, one_smul] at h ⊢
  exact h

/-! ### Sizes -/

/-- `‖∑ᵢ cᵢ aᵢ^k‖₁ ≤ ∑ᵢ cᵢ` for `cᵢ ≥ 0`. -/
private theorem coeffNorm1_sum_C_mul_X_pow_le {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (k : ℕ) :
    coeffNorm1 (∑ i, C (c i) * X i ^ k : MvPolynomial ι ℝ) ≤ ∑ i, c i :=
  (coeffNorm1_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    rw [coeffNorm1_C_mul, coeffNorm1_X_pow, mul_one, abs_of_nonneg (hc i)])

/-- `‖E(∑ᵢ aᵢ Xᵢ)^{2t}‖₁ ≤ n^{2t-1} ∑ᵢ E[Xᵢ^{2t}]` for `t ≥ 1`, `n = |ι|`. -/
private theorem coeffNorm1_indepExpect_le (hone : ∀ i, m i 0 = 1) {t : ℕ}
    (hpos : ∀ i, IsPosMoment (m i) t) (ht : 1 ≤ t) :
    coeffNorm1 (indepExpect m ((∑ i, C (X i) * X i) ^ (2 * t))) ≤
      (Fintype.card ι : ℝ) ^ (2 * t - 1) * ∑ i, m i (2 * t) := by
  classical
  have hposM := fun (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ t) ↦
    momentExpect_prod_sq_nonneg hpos hp
  have h1 := coeffNorm1_momentExpect_pairing_pow_le_momentExpect hposM
  have h2 := momentExpect_sum_sq_pow_le hposM ht
  have e : ∀ i, (∏ j, m j (Finsupp.single i (2 * t) j)) = m i (2 * t) := fun i ↦ by
    rw [prod_eq_single i (fun j _ hj ↦ by rw [Finsupp.single_eq_of_ne hj, hone]) (by simp),
      Finsupp.single_eq_same]
  simp only [e] at h2
  calc _ ≤ (Fintype.card ι : ℝ) ^ t *
        momentExpect (fun β ↦ ∏ i, m i (β i)) ((∑ i, X i ^ 2 : MvPolynomial ι ℝ) ^ t) := h1
    _ ≤ (Fintype.card ι : ℝ) ^ t * ((Fintype.card ι : ℝ) ^ (t - 1) * ∑ i, m i (2 * t)) := by
        gcongr
    _ = _ := by rw [← mul_assoc, ← pow_add, show t + (t - 1) = 2 * t - 1 by omega]

end Rosenthal

open Rosenthal

variable {ι : Type*} [Fintype ι]

/-- **Rosenthal's inequality**: for independent centered `Xᵢ` with moments `E[Xᵢ^k] = m i k`
(`m i 0 = 1`, `m i 1 = 0`) positive up to degree `t`,
`(4t)^t (∑ᵢ σᵢ² aᵢ²)^t + (2t)^{2t} ∑ᵢ Mᵢ aᵢ^{2t} - E (∑ᵢ aᵢ Xᵢ)^{2t}` is a sum of squares in the
indeterminates `aᵢ = X i`, for `σᵢ² = E[Xᵢ²]` and `Mᵢ = E[Xᵢ^{2t}]`. -/
theorem isSumSq_rosenthal {m : ι → ℕ → ℝ} {t : ℕ} (hone : ∀ i, m i 0 = 1)
    (hcenter : ∀ i, m i 1 = 0) (hpos : ∀ i, IsPosMoment (m i) t) :
    IsSumSq (C ((4 * t : ℝ) ^ t) * (∑ i, C (m i 2) * X i ^ 2) ^ t +
      C ((2 * t : ℝ) ^ (2 * t)) * ∑ i, C (m i (2 * t)) * X i ^ (2 * t) -
        indepExpect m ((∑ i, C (X i) * X i) ^ (2 * t))) := by
  rcases t with _ | s
  · simp [hone, indepExpect_one hone]
  have h := (isSumSq_indepExpect_young hone hpos).add
    ((Real.isSquare_iff.2 (by positivity : (0 : ℝ) ≤ s + 1)).isSumSq.smul
      (isSumSq_indepExpect_comb hone hcenter hpos))
  unfold pairing at h
  convert h using 1
  have e1 : (4 * ((s + 1 : ℕ) : ℝ)) ^ (s + 1) = (4 * (s + 1) : ℝ) ^ (s + 1) := by push_cast; ring
  have e2 : (2 * ((s + 1 : ℕ) : ℝ)) ^ (2 * (s + 1)) =
      ((s : ℝ) + 1) * (2 * (2 * s + 2) ^ (2 * s + 1)) := by
    push_cast
    ring
  rw [e1, e2, show 2 * (s + 1) = 2 * s + 2 by ring]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one]
  ring

namespace Derives

/-- **Rosenthal's inequality**: for independent centered `Xᵢ` with moments `E[Xᵢ^k] = m i k`
(`m i 0 = 1`, `m i 1 = 0`) positive up to degree `t`,
`E (∑ᵢ aᵢ Xᵢ)^{2t} ≤ (4t)^t (∑ᵢ σᵢ² aᵢ²)^t + (2t)^{2t} ∑ᵢ Mᵢ aᵢ^{2t}` for indeterminates `aᵢ = X i`,
`σᵢ² = E[Xᵢ²]`, and `Mᵢ = E[Xᵢ^{2t}]`, from no hypotheses, in degree `2t` and size
`(4t)^t (∑ᵢ σᵢ²)^t + ((2t)^{2t} + n^{2t-1}) ∑ᵢ Mᵢ`, `n = |ι|`.

No SoS source found; an SoS form of [Ros70] with explicit constants. In SoS, [KS17a, Lemma 5.9]
bounds these moments only for subgaussian coordinates. -/
theorem rosenthal {m : ι → ℕ → ℝ} {t : ℕ} (hone : ∀ i, m i 0 = 1) (hcenter : ∀ i, m i 1 = 0)
    (hpos : ∀ i, IsPosMoment (m i) t) :
    Derives (∅ : System ι) (2 * t) 0
      ((4 * t : ℝ) ^ t * (∑ i, m i 2) ^ t +
        ((2 * t : ℝ) ^ (2 * t) + (Fintype.card ι : ℝ) ^ (2 * t - 1)) * ∑ i, m i (2 * t))
      (C ((4 * t : ℝ) ^ t) * (∑ i, C (m i 2) * X i ^ 2) ^ t +
        C ((2 * t : ℝ) ^ (2 * t)) * ∑ i, C (m i (2 * t)) * X i ^ (2 * t) -
          indepExpect m ((∑ i, C (X i) * X i) ^ (2 * t))) := by
  refine of_isSumSq ∅ (isSumSq_rosenthal hone hcenter hpos) ?_ ?_
  · have hV : (∑ i, C (m i 2) * X i ^ 2 : MvPolynomial ι ℝ).totalDegree ≤ 2 :=
      totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le
    have hW : (∑ i, C (m i (2 * t)) * X i ^ (2 * t) : MvPolynomial ι ℝ).totalDegree ≤ 2 * t :=
      totalDegree_finsetSum_le fun i _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_X_pow _ _).le
    refine (totalDegree_sub_le_of_le (totalDegree_add_le_of_le ((totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le t hV)) ((totalDegree_C_mul_le _ _).trans hW))
      (totalDegree_momentExpect_pairing_pow_le (fun β ↦ ∏ i, m i (β i)) (2 * t))).trans ?_
    omega
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, map_one, one_mul, hone, sum_const,
      card_univ, nsmul_eq_mul, indepExpect_one hone, add_sub_cancel_left, zero_tsub]
    rw [← map_natCast (C : ℝ →+* MvPolynomial ι ℝ), coeffNorm1_C,
      abs_of_nonneg (Nat.cast_nonneg _)]
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card ι)]
  have hσ : ∀ i, 0 ≤ m i 2 := fun i ↦ (hpos i).two_mul_nonneg (j := 1) ht
  have hM : ∀ i, 0 ≤ m i (2 * t) := fun i ↦ (hpos i).two_mul_nonneg le_rfl
  have h4 : (0 : ℝ) ≤ (4 * t) ^ t := by positivity
  have h2 : (0 : ℝ) ≤ (2 * t) ^ (2 * t) := by positivity
  refine (coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le
    (a := (4 * t : ℝ) ^ t * (∑ i, m i 2) ^ t) (b := (2 * t : ℝ) ^ (2 * t) * ∑ i, m i (2 * t)) ?_ ?_)
    (coeffNorm1_indepExpect_le hone hpos ht)).trans_eq (by ring)
  · rw [coeffNorm1_C_mul, abs_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left
      (coeffNorm1_pow_le_of_le (coeffNorm1_sum_C_mul_X_pow_le hσ 2) t) h4
  · rw [coeffNorm1_C_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_left (coeffNorm1_sum_C_mul_X_pow_le hM _) h2

end Derives

end SoS
