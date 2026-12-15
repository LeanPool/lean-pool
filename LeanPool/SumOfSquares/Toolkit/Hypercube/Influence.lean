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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.Cube

/-!
# Noise, derivatives, and influences

For the truth table `f(x) = X x` of a function on the hypercube `ι → Bool`, `n = |ι|`, with
Fourier coefficients `f̂(S)` (`SoS.Cube.coeff`), as polynomials in the values:

* the **noise operator** `T_ρ f(x) = ∑_S ρ^{|S|} f̂(S) χ_S(x)` (`SoS.Cube.noise`) and the **noise
  stability** `Stab_ρ[f] = ∑_S ρ^{|S|} f̂(S)² = E[f T_ρ f]` (`SoS.Cube.stab`,
  `SoS.Cube.sum_X_mul_noise`);
* the **derivative** `D_i f(x) = (f(x^{i ↦ 0}) - f(x^{i ↦ 1})) / 2 = ∑_{S ∋ i} f̂(S) χ_{S ∖ i}(x)`,
  with `x^{i ↦ b}` the point `x` with bit `i` set to `b` (`SoS.Cube.deriv`, `SoS.Cube.deriv_eq`),
  whose Fourier coefficients are `f̂(S ∪ i)` at the sets `S ∌ i` and `0` at the others
  (`SoS.Cube.aeval_deriv_coeff`);
* the **influence** `Inf_i[f] = E[(D_i f)²] = ∑_{S ∋ i} f̂(S)²` (`SoS.Cube.inf`,
  `SoS.Cube.inf_eq`), the **low-degree influence** `Inf_i^{≤d}[f] = ∑_{S ∋ i, |S| ≤ d} f̂(S)²`
  (`SoS.Cube.lowInf`, a sum of squares increasing in `d`, `SoS.Cube.isSumSq_lowInf_sub`), the
  **total influence** `I[f] = ∑ᵢ Inf_i[f] = ∑_S |S| f̂(S)²` (`SoS.Cube.totalInf`,
  `SoS.Cube.totalInf_eq`), and the **variance**
  `Var[f] = E[f²] - E[f]² = ∑_{S ≠ ∅} f̂(S)²` (`SoS.Cube.var`, `SoS.Cube.var_eq`), with
  `E[f] = f̂(∅)` (`SoS.Cube.sum_X_eq_coeff_empty`);
* the **low-degree part** `f^{≤k}(x) = ∑_{|S| ≤ k} f̂(S) χ_S(x)` (`SoS.Cube.low`), with
  `E[f f^{≤k}] = W^{≤k}[f]` (`SoS.Cube.sum_X_mul_low`).

A statement about `f` holds for `D_i f` by substituting its values (`SoS.Derives.apply`), and
the substitution acts on Fourier coefficients as above (`SoS.Cube.aeval_deriv_sum`).

* **The Poincaré inequality, at every level** (`SoS.Derives.poincare`): `k W^{≥k}[f] ≤ I[f]`,
  `W^{≥k}[f] = ∑_{|S| ≥ k} f̂(S)²`, from no hypotheses, in degree `2` and size `n 2^n`;
  coefficientwise, `|S| - k [|S| ≥ k] ≥ 0`. At `k = 1` it is `Var[f] ≤ I[f]`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
-/

@[expose] public section

namespace SoS

namespace Cube

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Noise -/

/-- The noise operator `T_ρ f(x) = ∑_S ρ^{|S|} f̂(S) χ_S(x)` applied to the truth table `f`, a
linear polynomial. -/
noncomputable def noise (ρ : ℝ) (x : ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  ∑ S, C (chi S x) * (C (ρ ^ S.card) * coeff S)

/-- The noise stability `Stab_ρ[f] = ∑_S ρ^{|S|} f̂(S)² = E_x[f(x) T_ρ f(x)]` of the truth table
`f`. -/
noncomputable def stab (ρ : ℝ) : MvPolynomial (ι → Bool) ℝ :=
  ∑ S, C (ρ ^ S.card) * coeff S ^ 2

/-- `∑ₓ f(x) T_ρ f(x) = 2^n Stab_ρ[f]`. -/
theorem sum_X_mul_noise (ρ : ℝ) :
    (∑ x : ι → Bool, X x * noise ρ x : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * stab ρ := by
  simp only [noise, stab, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  calc ∑ x, X x * (C (chi S x) * (C (ρ ^ S.card) * coeff S)) =
        (∑ x, C (chi S x) * X x) * (C (ρ ^ S.card) * coeff S) := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = C (2 ^ Fintype.card ι) * (C (ρ ^ S.card) * coeff S ^ 2) := by
        rw [sum_C_chi_mul_X]
        ring

theorem totalDegree_noise_le (ρ : ℝ) (x : ι → Bool) : (noise ρ x).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_C_mul_le _ _).trans (totalDegree_coeff_le S))

theorem coeffNorm1_noise_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (x : ι → Bool) :
    coeffNorm1 (noise ρ x) ≤ 2 ^ Fintype.card ι := by
  refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans_eq (by simp)
  rw [coeffNorm1_C_mul, coeffNorm1_C_mul, abs_pow, abs_chi, one_mul]
  exact (mul_le_of_le_one_left (coeffNorm1_nonneg _) (pow_le_one₀ (abs_nonneg ρ) hρ)).trans
    (coeffNorm1_coeff_le S)

/-! ### The low-degree part -/

/-- The low-degree part `f^{≤k}(x) = ∑_{|S| ≤ k} f̂(S) χ_S(x)` of the truth table `f`, a linear
polynomial. -/
noncomputable def low (k : ℕ) (x : ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  ∑ S with S.card ≤ k, C (chi S x) * coeff S

theorem totalDegree_low_le (k : ℕ) (x : ι → Bool) : (low k x).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans (totalDegree_coeff_le S)

theorem coeffNorm1_low_le (k : ℕ) (x : ι → Bool) :
    coeffNorm1 (low k x) ≤ 2 ^ Fintype.card ι := by
  refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun S _ ↦ ?_).trans ?_
  · rw [coeffNorm1_C_mul, abs_chi, one_mul]
    exact coeffNorm1_coeff_le S
  · rw [mul_one]
    exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset])

/-- `∑ₓ f(x) f^{≤k}(x) = 2^n W^{≤k}[f]`. -/
theorem sum_X_mul_low (k : ℕ) :
    (∑ x : ι → Bool, X x * low k x : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * ∑ S with S.card ≤ k, coeff S ^ 2 := by
  simp only [low, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  calc ∑ x, X x * (C (chi S x) * coeff S) = (∑ x, C (chi S x) * X x) * coeff S := by
        rw [sum_mul]
        exact sum_congr rfl fun x _ ↦ by ring
    _ = C (2 ^ Fintype.card ι) * coeff S ^ 2 := by
        rw [sum_C_chi_mul_X]
        ring

/-! ### Derivatives -/

/-- The derivative `D_i f(x) = (f(x^{i ↦ 0}) - f(x^{i ↦ 1})) / 2` of the truth table `f`, a linear
polynomial, with `x^{i ↦ b}` the point `x` with bit `i` set to `b` (the bit `0` is `false`). -/
noncomputable def deriv (i : ι) (x : ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  C (1 / 2) * (X (Function.update x i false) - X (Function.update x i true))

omit [Fintype ι] in
theorem chi_update_sub_chi_update (S : Finset ι) (i : ι) (x : ι → Bool) :
    chi S (Function.update x i false) - chi S (Function.update x i true) =
      if i ∈ S then 2 * chi (S.erase i) x else 0 := by
  split_ifs with hi
  · have h : ∀ b, chi (S.erase i) (Function.update x i b) = chi (S.erase i) x := fun b ↦
      prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hS : ∀ y : ι → Bool, chi S y = sgn (y i) * chi (S.erase i) y := fun y ↦
      (mul_prod_erase S (fun j ↦ sgn (y j)) hi).symm
    rw [hS, hS, h, h, Function.update_self, Function.update_self, ← sub_mul]
    norm_num [sgn]
  · have h : ∀ b, chi S (Function.update x i b) = chi S x := fun b ↦
      prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [h, h, sub_self]

/-- **The Fourier expansion of a derivative**: `D_i f(x) = ∑_{S ∋ i} f̂(S) χ_{S ∖ i}(x)`. -/
theorem deriv_eq (i : ι) (x : ι → Bool) :
    deriv i x = ∑ S with i ∈ S, coeff S * C (chi (S.erase i) x) := by
  rw [deriv, X_eq_sum_coeff, X_eq_sum_coeff, ← sum_sub_distrib, mul_sum, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [← mul_sub, ← C_sub, chi_update_sub_chi_update]
  split_ifs
  · rw [C_mul, map_ofNat]
    linear_combination (coeff S * C (chi (S.erase i) x)) * C_half_mul_two
  · simp

omit [Fintype ι] in
theorem totalDegree_deriv_le (i : ι) (x : ι → Bool) : (deriv i x).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans
    ((totalDegree_sub _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le))

omit [Fintype ι] in
theorem coeffNorm1_deriv_le (i : ι) (x : ι → Bool) : coeffNorm1 (deriv i x) ≤ 1 := by
  rw [deriv, coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
  linarith [coeffNorm1_sub_le_of_le (coeffNorm1_X (Function.update x i false)).le
    (coeffNorm1_X (Function.update x i true)).le]

/-- **The Fourier coefficients of a derivative**: `(D_i f)^(S) = f̂(S ∪ i)` for `i ∉ S`, and `0`
for `i ∈ S`. -/
theorem aeval_deriv_coeff (i : ι) (T : Finset ι) :
    aeval (deriv i) (coeff T) = if i ∈ T then 0 else coeff (insert i T) := by
  have key : aeval (deriv i) (coeff T) =
      ∑ S with i ∈ S, if T = S.erase i then coeff S else 0 := by
    conv_lhs => rw [coeff]
    simp only [map_mul, map_sum, aeval_C, aeval_X, algebraMap_eq]
    simp_rw [deriv_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun S _ ↦ ?_
    have h : ∑ x : ι → Bool, C ((2 ^ Fintype.card ι : ℝ)⁻¹) *
        (C (chi T x) * (coeff S * C (chi (S.erase i) x))) =
        coeff S * C ((2 ^ Fintype.card ι : ℝ)⁻¹ *
          ∑ x : ι → Bool, chi T x * chi (S.erase i) x) := by
      rw [C_mul, map_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [C_mul]; ring
    rw [h, sum_chi_mul_chi]
    split_ifs
    · rw [inv_mul_cancel₀ (by positivity), C_1, mul_one]
    · simp
  rw [key]
  split_ifs with hT
  · exact sum_eq_zero fun S _ ↦ by
      refine ite_eq_right ?_
      rintro rfl
      exact notMem_erase i S hT
  · rw [sum_eq_single_of_mem (insert i T) (by simp), ite_eq_left (erase_insert hT).symm]
    intro S hS hne
    refine ite_eq_right ?_
    rintro rfl
    exact hne (insert_erase (mem_filter.1 hS).2).symm

/-- Substituting `D_i f` in a weighted sum of squared Fourier coefficients:
`∑_S w(S) (D_i f)^(S)² = ∑_{S ∋ i} w(S ∖ i) f̂(S)²`. -/
theorem aeval_deriv_sum (i : ι) (w : Finset ι → ℝ) :
    aeval (deriv i) (∑ S : Finset ι, C (w S) * coeff S ^ 2) =
      ∑ S with i ∈ S, C (w (S.erase i)) * coeff S ^ 2 := by
  simp only [map_sum, map_mul, aeval_C, algebraMap_eq, map_pow, aeval_deriv_coeff]
  have h : ∀ T : Finset ι, C (w T) * (if i ∈ T then 0 else coeff (insert i T)) ^ 2 =
      if i ∉ T then C (w T) * coeff (insert i T) ^ 2 else 0 := fun T ↦ by
    split_ifs <;> simp
  simp_rw [h]
  rw [← sum_filter]
  refine sum_nbij' (insert i) (fun S ↦ S.erase i) (fun T hT ↦ ?_) (fun S hS ↦ ?_)
    (fun T hT ↦ ?_) (fun S hS ↦ ?_) (fun T hT ↦ ?_)
  · simp
  · simp
  · exact erase_insert (mem_filter.1 hT).2
  · exact insert_erase (mem_filter.1 hS).2
  · rw [erase_insert (mem_filter.1 hT).2]

/-! ### Influences and variance -/

/-- The influence `Inf_i[f] = E_x[D_i f(x)²]` of the coordinate `i` on the truth table `f`. -/
noncomputable def inf (i : ι) : MvPolynomial (ι → Bool) ℝ :=
  C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, deriv i x ^ 2

/-- The total influence `I[f] = ∑ᵢ Inf_i[f]` of the truth table `f`. -/
noncomputable def totalInf : MvPolynomial (ι → Bool) ℝ := ∑ i, inf i

/-- The low-degree influence `Inf_i^{≤d}[f] = ∑_{S ∋ i, |S| ≤ d} f̂(S)²` of the truth table `f`. -/
noncomputable def lowInf (d : ℕ) (i : ι) : MvPolynomial (ι → Bool) ℝ :=
  ∑ S with i ∈ S ∧ S.card ≤ d, coeff S ^ 2

/-- The variance `Var[f] = E[f²] - E[f]²` of the truth table `f`, with `E[f] = f̂(∅)`. -/
noncomputable def var : MvPolynomial (ι → Bool) ℝ :=
  C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, X x ^ 2 - coeff ∅ ^ 2

/-- `Inf_i[f] = ∑_{S ∋ i} f̂(S)²`. -/
theorem inf_eq (i : ι) : inf i = ∑ S with i ∈ S, coeff S ^ 2 := by
  have h := aeval_deriv_sum i fun _ ↦ 1
  simp only [map_one, one_mul] at h
  rw [← h, sum_coeff_sq]
  simp [inf]

/-- `I[f] = ∑_S |S| f̂(S)²`. -/
theorem totalInf_eq : totalInf = ∑ S : Finset ι, C (S.card : ℝ) * coeff S ^ 2 := by
  simp only [totalInf, inf_eq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← map_natCast C]

/-- `Var[f] = ∑_{S ≠ ∅} f̂(S)²`. -/
theorem var_eq : (var : MvPolynomial (ι → Bool) ℝ) = ∑ S ∈ univ.erase ∅, coeff S ^ 2 := by
  rw [var, ← sum_coeff_sq, ← add_sum_erase _ _ (mem_univ ∅), add_sub_cancel_left]

theorem isSumSq_inf (i : ι) : IsSumSq (inf i) :=
  (isSumSq_C (by positivity)).mul (IsSumSq.sum_sq _ _)

theorem isSumSq_lowInf (d : ℕ) (i : ι) : IsSumSq (lowInf d i) :=
  IsSumSq.sum_sq _ _

/-- `Inf_i^{≤d'}[f] - Inf_i^{≤d}[f]` is a sum of squares for `d ≤ d'`. -/
theorem isSumSq_lowInf_sub {d d' : ℕ} (h : d ≤ d') (i : ι) :
    IsSumSq (lowInf d' i - lowInf d i) := by
  unfold lowInf
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine IsSumSq.sum fun S _ ↦ ?_
  split_ifs with h1 h2 h2
  · rw [sub_self]
    exact IsSumSq.zero
  · rw [sub_zero]
    exact IsSumSq.sq _
  · exact absurd ⟨h2.1, h2.2.trans h⟩ h1
  · rw [sub_self]
    exact IsSumSq.zero

theorem totalDegree_inf_le (i : ι) : (inf i).totalDegree ≤ 2 :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦
    totalDegree_pow_le_of_le 2 (totalDegree_deriv_le i x))

theorem coeffNorm1_inf_le (i : ι) : coeffNorm1 (inf i) ≤ 1 := by
  rw [inf, coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun x _ ↦
    (coeffNorm1_pow_le_of_le (coeffNorm1_deriv_le i x) 2).trans_eq (one_pow 2))
    (by positivity)).trans_eq ?_
  simp

/-- A Fourier weight `∑_{P S} f̂(S)²` has degree at most `2`. -/
theorem totalDegree_sum_coeff_sq_le (P : Finset ι → Prop) [DecidablePred P] :
    (∑ S with P S, coeff S ^ 2 : MvPolynomial (ι → Bool) ℝ).totalDegree ≤ 2 :=
  totalDegree_finsetSum_le fun S _ ↦ totalDegree_pow_le_of_le 2 (totalDegree_coeff_le S)

/-- A Fourier weight `∑_{P S} f̂(S)²` has `‖·‖₁ ≤ 2^n`. -/
theorem coeffNorm1_sum_coeff_sq_le (P : Finset ι → Prop) [DecidablePred P] :
    coeffNorm1 (∑ S with P S, coeff S ^ 2 : MvPolynomial (ι → Bool) ℝ) ≤ 2 ^ Fintype.card ι := by
  refine (coeffNorm1_sum_le_card_mul _ _ fun S _ ↦
    (coeffNorm1_pow_le_of_le (coeffNorm1_coeff_le S) 2).trans_eq (one_pow 2)).trans ?_
  rw [mul_one]
  exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset])

end Cube

/-! ### The Poincaré inequality -/

namespace Derives

open MvPolynomial Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A combination `∑_S c_S f̂(S)²` of squared Fourier coefficients with `0 ≤ c_S ≤ B` is a sum of
squares, in degree `2` and size `2^n B`, `n = |ι|`. -/
theorem sum_C_mul_coeff_sq (A : System (ι → Bool)) {k : ℕ} (hk : 2 ≤ k) (q : ℕ)
    {c : Finset ι → ℝ} {B : ℝ} (hc : ∀ S, 0 ≤ c S ∧ c S ≤ B) :
    Derives A k q (2 ^ Fintype.card ι * B) (∑ S, C (c S) * Cube.coeff S ^ 2) := by
  refine of_isSumSq A (IsSumSq.sum fun S _ ↦ isSumSq_C_mul (hc S).1 (IsSumSq.sq _)) ?_ ?_
  · exact totalDegree_finsetSum_le fun S _ ↦ (totalDegree_C_mul_le _ _).trans
      ((totalDegree_pow_le_of_le 2 (Cube.totalDegree_coeff_le S)).trans (by omega))
  · refine (coeffNorm1_sum_le_card_mul _ _ (b := B) fun S _ ↦ ?_).trans_eq ?_
    · rw [coeffNorm1_C_mul, abs_of_nonneg (hc S).1]
      exact (mul_le_of_le_one_right (hc S).1 ((coeffNorm1_pow_le_of_le
        (Cube.coeffNorm1_coeff_le S) 2).trans_eq (one_pow 2))).trans (hc S).2
    · rw [card_univ, Fintype.card_finset]
      push_cast
      ring

/-- **The Poincaré inequality, at every level**: `k W^{≥k}[f] ≤ I[f]` for the truth table `f` of a
function on the hypercube `ι → Bool` and every `k`, with `W^{≥k}[f] = ∑_{|S| ≥ k} f̂(S)²`: from no
hypotheses, in degree `2` and size `n 2^n`, `n = |ι|`. At `k = 1` it is `Var[f] ≤ I[f]`.

No SoS source found; classical, see [ODo14, §2.3 and Proposition 3.2]. -/
theorem poincare (k : ℕ) :
    Derives (∅ : System (ι → Bool)) 2 0 (Fintype.card ι * 2 ^ Fintype.card ι)
      (Cube.totalInf - C (k : ℝ) * ∑ S with k ≤ S.card, Cube.coeff S ^ 2) := by
  set c : Finset ι → ℝ := fun S ↦ S.card - if k ≤ S.card then (k : ℝ) else 0
  have hc : ∀ S : Finset ι, 0 ≤ c S ∧ c S ≤ Fintype.card ι := fun S ↦ by
    have hn : (S.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ S
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [c]
    split_ifs with h
    · have : (k : ℝ) ≤ S.card := by exact_mod_cast h
      constructor <;> linarith
    · constructor <;> linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  refine ((sum_C_mul_coeff_sq ∅ le_rfl 0 hc).mono_size (mul_comm _ _).le).congr ?_
  rw [Cube.totalInf_eq, mul_sum, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [c]
  split_ifs
  · rw [map_sub]
    ring
  · simp

end Derives

end SoS
