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

public import LeanPool.SumOfSquares.Toolkit.Basic
public import Mathlib.Data.Fintype.Powerset

/-!
# The hypercube and Fourier coefficients

The hypercube is `ι → Bool` for a finite type `ι` of coordinates, a bit `b` standing for the sign
`(-1)^b` (`SoS.Cube.sgn`). The **character** of `S ⊆ ι` is `χ_S(x) = ∏_{i ∈ S} (-1)^{xᵢ}`
(`SoS.Cube.chi`), and the **Fourier coefficient** of `g : (ι → Bool) → ℝ` is
`ĝ(S) = E_x[g(x) χ_S(x)]` (`SoS.Cube.fourierCoeff`), the average over the `2^n` points,
`n = |ι|`.

For sum-of-squares statements about a function on the hypercube, its values `f(x) = X x` are the
indeterminates (its *truth table*), and its Fourier coefficients are the linear polynomials
`f̂(S) = E_x[χ_S(x) X x]` (`SoS.Cube.coeff`). A function with values `±1` is the system
`{f(x)² = 1}ₓ` (`SoS.cubeSystem (ι → Bool)`); one with values in `{0, 1}` is
`SoS.booleanSystem univ id`, and one with values in `{-1, 0, 1}` is `{f(x)³ = f(x)}ₓ`
(`SoS.Cube.ternarySystem`).

* The points of the cube are the subsets `U = {i : xᵢ = true}` (`SoS.Cube.equivFinset`): sums over
  the subsets of `ι` are sums over the cube (`SoS.Cube.sum_powerset_univ`), and
  `χ_S(x) = (-1)^{|S ∩ U|}` (`SoS.Cube.neg_one_pow_card_inter_equivFinset`).
* `SoS.Cube.sum_chi_mul_chi`: orthogonality of characters, `∑ₓ χ_S(x) χ_T(x) = 2^n [S = T]`.
* `SoS.Cube.sum_fourierCoeff_mul_chi`: the Fourier expansion `g = ∑_S ĝ(S) χ_S`.
* `SoS.Cube.sum_mul_eq_sum_fourierCoeff`, `SoS.Cube.sum_sq_eq_sum_fourierCoeff`: Plancherel and
  Parseval, `E_x[g h] = ∑_S ĝ(S) h_hat(S)`; for truth tables, `SoS.Cube.sum_X_sq_eq` and
  `SoS.Cube.sum_coeff_sq`.
* For truth tables, `f̂(S)` has degree `1` and `‖·‖₁ ≤ 1` (`SoS.Cube.totalDegree_coeff_le`,
  `SoS.Cube.coeffNorm1_coeff_le`), and `E[f] = f̂(∅)` (`SoS.Cube.sum_X_eq_coeff_empty`); the same
  for a truth table `f(x) = X (e x)` among other indeterminates (`SoS.Cube.rename_coeff_empty`,
  `SoS.Cube.X_eq_sum_rename_coeff`).
-/

@[expose] public section

namespace SoS

namespace Cube

open Finset MvPolynomial

variable {ι : Type*}

/-! ### Characters and Fourier coefficients -/

/-- The sign `(-1)^b` of a bit: `false ↦ 1`, `true ↦ -1`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The character `χ_S(x) = ∏_{i ∈ S} (-1)^{xᵢ}`. -/
def chi (S : Finset ι) (x : ι → Bool) : ℝ := ∏ i ∈ S, sgn (x i)

/-- The Fourier coefficient `ĝ(S) = 2^{-n} ∑ₓ g(x) χ_S(x)`, `n = |ι|`. -/
noncomputable def fourierCoeff [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (S : Finset ι) :
    ℝ :=
  (∑ x, g x * chi S x) / 2 ^ Fintype.card ι

/-- The Fourier coefficient `f̂(S) = 2^{-n} ∑ₓ χ_S(x) f(x)` of the truth table `f(x) = X x`, a
linear polynomial. -/
noncomputable def coeff [Fintype ι] [DecidableEq ι] (S : Finset ι) : MvPolynomial (ι → Bool) ℝ :=
  C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, C (chi S x) * X x

theorem totalDegree_X_sq_sub_one_le (x : ι → Bool) :
    (X x ^ 2 - 1 : MvPolynomial (ι → Bool) ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le (totalDegree_X_pow _ _).le (by simp))

theorem coeffNorm1_X_sq_sub_one_le (x : ι → Bool) :
    coeffNorm1 (X x ^ 2 - 1 : MvPolynomial (ι → Bool) ℝ) ≤ 2 :=
  (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow x 2).le coeffNorm1_one.le).trans_eq one_add_one_eq_two

/-- The system `{f(x)³ = f(x)}ₓ` of a function with values in `{-1, 0, 1}` on the hypercube. -/
noncomputable def ternarySystem : System (ι → Bool) :=
  System.eqs (Set.range fun x ↦ X x ^ 3 - X x)

@[simp] theorem ineq_ternarySystem : (ternarySystem : System (ι → Bool)).ineq = ∅ := rfl

@[simp] theorem mem_ternarySystem {f : MvPolynomial (ι → Bool) ℝ} :
    f ∈ (ternarySystem : System (ι → Bool)).eq ↔ ∃ x, X x ^ 3 - X x = f := Iff.rfl

/-- Every `f(x)³ - f(x)` is an equality of `SoS.Cube.ternarySystem`. -/
theorem X_pow_three_sub_X_mem_ternarySystem (x : ι → Bool) :
    (X x ^ 3 - X x) ∈ (ternarySystem : System (ι → Bool)).eq :=
  ⟨x, rfl⟩

/-- The points of the cube as subsets: `x ↦ {i : xᵢ = true}`, with inverse `U ↦ (i ↦ [i ∈ U])`. -/
def equivFinset [Fintype ι] [DecidableEq ι] : (ι → Bool) ≃ Finset ι where
  toFun x := univ.filter fun i ↦ x i = true
  invFun U i := decide (i ∈ U)
  left_inv x := by
    funext i
    simp
  right_inv U := by
    ext i
    simp

/-- A sum over the subsets of `ι` is a sum over the points of the cube. -/
theorem sum_powerset_univ [Fintype ι] [DecidableEq ι] {M : Type*} [AddCommMonoid M]
    (F : Finset ι → M) :
    ∑ U ∈ (univ : Finset ι).powerset, F U = ∑ x : ι → Bool, F (equivFinset x) := by
  rw [powerset_univ]
  exact (Equiv.sum_comp equivFinset F).symm

/-! ### Basic identities -/

theorem sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> simp [sgn]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

theorem chi_empty (x : ι → Bool) : chi ∅ x = 1 := by
  simp [chi]

theorem chi_singleton (i : ι) (x : ι → Bool) : chi {i} x = sgn (x i) := by
  simp [chi]

/-- A character as a product over all coordinates. -/
theorem chi_eq_prod_univ [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    chi S x = ∏ j, if j ∈ S then sgn (x j) else 1 := by
  simp [chi]

theorem chi_sq (S : Finset ι) (x : ι → Bool) : chi S x ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  simp [sgn_sq]

theorem abs_chi (S : Finset ι) (x : ι → Bool) : |chi S x| = 1 := by
  rw [chi, abs_prod]
  exact Finset.prod_eq_one fun i _ ↦ by cases x i <;> simp [sgn]

/-- `χ_S(x) = (-1)^{|S ∩ {i : xᵢ}|}`. -/
theorem chi_eq_neg_one_pow (S : Finset ι) (x : ι → Bool) :
    chi S x = (-1) ^ (S.filter fun i ↦ x i = true).card := by
  rw [chi, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [sgn]

/-- `(-1)^{|S ∩ U|} = χ_S(x)` for the set `U = {i : xᵢ = true}` of a point `x`, as a constant
polynomial. -/
theorem neg_one_pow_card_inter_equivFinset [Fintype ι] [DecidableEq ι] {σ : Type*}
    (S : Finset ι) (x : ι → Bool) :
    (-1 : MvPolynomial σ ℝ) ^ (S ∩ equivFinset x).card = C (chi S x) := by
  rw [chi_eq_neg_one_pow, map_pow, map_neg, map_one]
  congr 2
  ext i
  simp [equivFinset]

/-- `χ_S χ_T = χ_{S ∆ T}`. -/
theorem chi_mul_chi [DecidableEq ι] (S T : Finset ι) (x : ι → Bool) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  have h : ∀ U ⊆ S ∪ T, chi U x = ∏ j ∈ S ∪ T, if j ∈ U then sgn (x j) else 1 := fun U hU ↦ by
    rw [chi, Finset.prod_ite_mem, Finset.inter_eq_right.2 hU]
  rw [h S Finset.subset_union_left, h T Finset.subset_union_right,
    h _ (symmDiff_le_sup (a := S) (b := T)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2 : sgn (x j) * sgn (x j) = 1 := by rw [← sq]; exact sgn_sq _
  by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [hS, hT, Finset.mem_symmDiff, h2]

/-- `χ_{univ ∖ S} = χ_univ χ_S`. -/
theorem chi_compl [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → Bool) :
    chi (univ \ S) x = chi univ x * chi S x := by
  rw [chi_mul_chi]
  congr 1
  ext i
  simp [Finset.mem_symmDiff]

/-- `χ_S(-x) = (-1)^{|S|} χ_S(x)` at the antipode `-x = (!xᵢ)ᵢ`. -/
theorem chi_not (S : Finset ι) (x : ι → Bool) :
    chi S (fun i ↦ !x i) = (-1) ^ S.card * chi S x := by
  simp only [chi, sgn_not, Finset.prod_neg]

/-- The sum of a character: `2^n` for the trivial one, `0` otherwise. -/
theorem sum_chi [Fintype ι] [DecidableEq ι] (U : Finset ι) :
    ∑ x : ι → Bool, chi U x = if U = ∅ then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_eq_prod_univ]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if j ∈ U then sgn b else 1)]
  have h : ∀ j, ∑ b : Bool, (if j ∈ U then sgn b else 1) = if j ∈ U then (0 : ℝ) else 2 := by
    intro j
    split_ifs <;> simp [sgn]
  simp_rw [h]
  split_ifs with hU
  · subst hU
    simp
  · obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty hU
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **Orthogonality of characters**: `∑ₓ χ_S(x) χ_T(x) = 2^n [S = T]`. -/
theorem sum_chi_mul_chi [Fintype ι] [DecidableEq ι] (S T : Finset ι) :
    ∑ x, chi S x * chi T x = if S = T then (2 : ℝ) ^ Fintype.card ι else 0 := by
  simp_rw [chi_mul_chi]
  rw [sum_chi]
  have h : symmDiff S T = ∅ ↔ S = T := symmDiff_eq_bot
  simp only [h]

/-- **Orthogonality of points**: `∑_S χ_S(x) χ_S(y) = 2^n [x = y]`. -/
theorem sum_chi_mul_chi_pts [Fintype ι] (x y : ι → Bool) :
    ∑ S, chi S x * chi S y = if x = y then (2 : ℝ) ^ Fintype.card ι else 0 := by
  have h1 : ∀ S : Finset ι, chi S x * chi S y = ∏ i ∈ S, (sgn (x i) * sgn (y i)) := by
    intro S
    simp [chi, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [show (∑ S : Finset ι, ∏ i ∈ S, (sgn (x i) * sgn (y i))) =
      ∏ i, (1 + sgn (x i) * sgn (y i)) by rw [Finset.prod_one_add, Finset.powerset_univ]]
  have h2 : ∀ i, 1 + sgn (x i) * sgn (y i) = if x i = y i then 2 else 0 := by
    intro i
    cases x i <;> cases y i <;> simp [sgn] <;> norm_num
  simp_rw [h2]
  split_ifs with hxy
  · subst hxy
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- `∑ₓ g(x) χ_S(x) = 2^n ĝ(S)`. -/
theorem sum_mul_chi [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) (S : Finset ι) :
    ∑ x, g x * chi S x = 2 ^ Fintype.card ι * fourierCoeff g S := by
  unfold fourierCoeff
  field_simp

/-- **Fourier expansion**: `g(x) = ∑_S ĝ(S) χ_S(x)`. -/
theorem sum_fourierCoeff_mul_chi [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ)
    (x : ι → Bool) : ∑ S, fourierCoeff g S * chi S x = g x := by
  have h2m : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  apply mul_left_cancel₀ h2m
  calc 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * chi S x =
        ∑ S, (∑ y, g y * chi S y) * chi S x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [sum_mul_chi]
        ring
    _ = ∑ y, g y * ∑ S, chi S y * chi S x := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
        ring
    _ = 2 ^ Fintype.card ι * g x := by
        simp_rw [sum_chi_mul_chi_pts]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- **Plancherel**: `∑ₓ g(x) h(x) = 2^n ∑_S ĝ(S) h_hat(S)`. -/
theorem sum_mul_eq_sum_fourierCoeff [Fintype ι] [DecidableEq ι] (g h : (ι → Bool) → ℝ) :
    ∑ x, g x * h x = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * fourierCoeff h S := by
  calc ∑ x, g x * h x = ∑ x, g x * ∑ S, fourierCoeff h S * chi S x := by
        simp_rw [sum_fourierCoeff_mul_chi]
    _ = ∑ S, fourierCoeff h S * ∑ x, g x * chi S x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        ring
    _ = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S * fourierCoeff h S := by
        simp_rw [sum_mul_chi, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        ring

/-- **Parseval**: `∑ₓ g(x)² = 2^n ∑_S ĝ(S)²`. -/
theorem sum_sq_eq_sum_fourierCoeff [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → ℝ) :
    ∑ x, g x ^ 2 = 2 ^ Fintype.card ι * ∑ S, fourierCoeff g S ^ 2 := by
  simp_rw [sq]
  exact sum_mul_eq_sum_fourierCoeff g g

/-! ### Truth tables -/

section TruthTables

variable [Fintype ι] [DecidableEq ι]

/-- The Fourier coefficient of a truth table, evaluated at a real function. -/
theorem eval_coeff (g : (ι → Bool) → ℝ) (S : Finset ι) : eval g (coeff S) = fourierCoeff g S := by
  simp only [coeff, fourierCoeff, map_mul, map_sum, eval_C, eval_X]
  rw [div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem totalDegree_coeff_le (S : Finset ι) : (coeff S).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans (totalDegree_finsetSum_le fun x _ ↦
    (totalDegree_C_mul_le _ _).trans (totalDegree_X x).le)

theorem coeffNorm1_coeff_le (S : Finset ι) : coeffNorm1 (coeff S) ≤ 1 := by
  rw [coeff, coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun x _ ↦ ?_)
    (by positivity)).trans_eq ?_
  · rw [coeffNorm1_C_mul, coeffNorm1_X, mul_one, abs_chi]
  · simp

/-- `∑ₓ χ_S(x) f(x) = 2^n f̂(S)`. -/
theorem sum_C_chi_mul_X (S : Finset ι) :
    (∑ x : ι → Bool, C (chi S x) * X x : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * coeff S := by
  rw [coeff, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (by positivity), C_1, one_mul]

/-- `∑ₓ f(x) = 2^n f̂(∅)`: the mean `E[f]` is `f̂(∅)`. -/
theorem sum_X_eq_coeff_empty :
    (∑ x : ι → Bool, X x : MvPolynomial (ι → Bool) ℝ) = C (2 ^ Fintype.card ι) * coeff ∅ := by
  rw [← sum_C_chi_mul_X]
  simp [chi_empty]

/-- **Parseval for truth tables**: `∑ₓ f(x)² = 2^n ∑_S f̂(S)²`, an identity of polynomials. -/
theorem sum_X_sq_eq :
    (∑ x : ι → Bool, X x ^ 2 : MvPolynomial (ι → Bool) ℝ) =
      C (2 ^ Fintype.card ι) * ∑ S, coeff S ^ 2 := by
  apply MvPolynomial.funext
  intro g
  simp only [map_sum, map_pow, eval_X, map_mul, eval_C, eval_coeff]
  exact sum_sq_eq_sum_fourierCoeff g

/-- **Parseval**: `∑_S f̂(S)² = 2^{-n} ∑ₓ f(x)²`. -/
theorem sum_coeff_sq :
    (∑ S : Finset ι, coeff S ^ 2 : MvPolynomial (ι → Bool) ℝ) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, X x ^ 2 := by
  rw [sum_X_sq_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]

/-- **The Fourier expansion of a truth table**: `f(x) = ∑_S f̂(S) χ_S(x)`, an identity of
polynomials. -/
theorem X_eq_sum_coeff (x : ι → Bool) :
    (X x : MvPolynomial (ι → Bool) ℝ) = ∑ S, coeff S * C (chi S x) := by
  apply MvPolynomial.funext
  intro g
  simp only [map_sum, map_mul, eval_X, eval_C, eval_coeff]
  exact (sum_fourierCoeff_mul_chi g x).symm

/-! ### Renamed truth tables

The truth table among other indeterminates, `f(x) = X (e x)`, such as `X (Sum.inl x)` and
`X (Sum.inr y)` for two functions. -/

variable {σ : Type*} (e : (ι → Bool) → σ)

theorem totalDegree_rename_coeff_le (S : Finset ι) : (rename e (coeff S)).totalDegree ≤ 1 :=
  (totalDegree_rename_le _ _).trans (totalDegree_coeff_le S)

theorem coeffNorm1_rename_coeff_le (S : Finset ι) : coeffNorm1 (rename e (coeff S)) ≤ 1 :=
  (coeffNorm1_rename_le _ _).trans (coeffNorm1_coeff_le S)

/-- `f̂(∅) = 2⁻ⁿ ∑ₓ f(x)`. -/
theorem rename_coeff_empty :
    rename e (coeff (∅ : Finset ι)) = C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x, X (e x) := by
  simp [coeff, chi_empty, map_sum, map_mul, rename_X]

/-- **The Fourier expansion**: `f(x) = ∑_S f̂(S) χ_S(x)`. -/
theorem X_eq_sum_rename_coeff (x : ι → Bool) :
    (X (e x) : MvPolynomial σ ℝ) = ∑ S, C (chi S x) * rename e (coeff S) := by
  have h := congrArg (rename e) (X_eq_sum_coeff (ι := ι) x)
  simp only [rename_X, map_sum, map_mul, rename_C] at h
  rw [h]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

end TruthTables

end Cube

end SoS
