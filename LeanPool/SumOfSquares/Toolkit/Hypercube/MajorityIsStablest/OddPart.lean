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

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Smoothing

/-!
# The odd part of a function on the cube

For the truth table `f(x) = X x` of a function on the cube `ι → Bool`, `n = |ι|`, and the antipode
`-x = (!xᵢ)ᵢ`, the odd part `g(x) = (1 + f(x) - f(-x))/2` (`SoS.Cube.oddPart`) has mean `1/2`
identically, and `1 - g(x) = g(-x)` (`SoS.Cube.one_sub_oddPart`):

* its Fourier coefficients are `ĝ(∅) = 1/2`, `ĝ(S) = f̂(S)` for `|S|` odd, and `ĝ(S) = 0` for `|S|`
  even and nonempty (`SoS.Cube.aeval_oddPart_coeff`), as `χ_S(-x) = (-1)^{|S|} χ_S(x)`
  (`SoS.Cube.chi_not`); so
  `Inf_i^{≤d}[g] = ∑_{S ∋ i, |S| ≤ d, |S| odd} f̂(S)²` (`SoS.Cube.aeval_oddPart_lowInf`), and
  `Inf_i^{≤d}[f]² - Inf_i^{≤d}[g]²` is a sum of squares (`SoS.Cube.isSumSq_lowInf_sq_sub`), in
  degree `4` and size `2n 4ⁿ` summed over `i` (`SoS.MIS.derives_sum_lowInf_sq_sub`);
* for `ρ`-correlated `x, y` (`SoS.Cube.corrWeight`),
  `E_ρ[f(x) f(y) + (1 - f(x)) (1 - f(y))] + 2 E_{-ρ}[g(x) g(y)] =
  1 + 2 (f̂(∅) - 1/2)² + 2 ∑_{S ≠ ∅, |S| even} ρ^{|S|} f̂(S)²`
  (`SoS.Cube.sum_corrWeight_add_oddPart`), a sum of squares plus `1`, in degree `2` and size
  `2ⁿ⁺¹ + 9/2` for `|ρ| ≤ 1` (`SoS.MIS.derives_sum_corrWeight_add_oddPart`);
* on the box (`SoS.boxSystem`), `g(x) ≥ 0`, in degree `deg g(x)`, with at most one hypothesis in
  each term of the proof, and size `‖g(x)‖₁` (`SoS.MIS.derives_oddPart`); so substituting `g` for
  both
  functions maps the box of two functions to proofs from the box of `f`
  (`SoS.MIS.derives_aeval_oddPart`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace Cube

variable {ι : Type*}

/-- The odd part `g(x) = (1 + f(x) - f(-x))/2` of the truth table `f(x) = X x`, with the antipode
`-x = (!xᵢ)ᵢ`. -/
noncomputable def oddPart (x : ι → Bool) : MvPolynomial (ι → Bool) ℝ :=
  C (1 / 2) * (1 + X x - X fun i ↦ !x i)

/-- The antipode `x ↦ -x` is an involution. -/
private theorem involutive_not : Function.Involutive fun (x : ι → Bool) i ↦ !x i :=
  fun x ↦ funext fun i ↦ Bool.not_not (x i)

/-- `1 - g(x) = g(-x)`. -/
theorem one_sub_oddPart (x : ι → Bool) : 1 - oddPart x = oddPart fun i ↦ !x i := by
  simp only [oddPart, Bool.not_not]
  linear_combination (-1 : MvPolynomial (ι → Bool) ℝ) * C_half_mul_two

theorem totalDegree_oddPart_le (x : ι → Bool) : (oddPart x).totalDegree ≤ 1 :=
  (totalDegree_C_mul_le _ _).trans ((totalDegree_sub_le_of_le
    (totalDegree_add_le_of_le totalDegree_one.le (totalDegree_X x).le) (totalDegree_X _).le).trans
      (by simp))

theorem coeffNorm1_oddPart_le (x : ι → Bool) : coeffNorm1 (oddPart x) ≤ 3 / 2 := by
  have h := coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le coeffNorm1_one.le
    (coeffNorm1_X x).le) (coeffNorm1_X (fun i ↦ !x i)).le
  rw [oddPart, coeffNorm1_C_mul, abs_of_pos (by norm_num)]
  linarith

variable [Fintype ι] [DecidableEq ι]

/-- `∑ₓ χ_S(x) f(-x) = (-1)^{|S|} 2ⁿ f̂(S)`. -/
private theorem sum_C_chi_mul_X_not (S : Finset ι) :
    ∑ x : ι → Bool, C (chi S x) * (X (fun i ↦ !x i) : MvPolynomial (ι → Bool) ℝ) =
      C ((-1) ^ S.card) * (C (2 ^ Fintype.card ι) * coeff S) := by
  rw [← sum_C_chi_mul_X, mul_sum, ← Equiv.sum_comp (involutive_not.toPerm _)]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [Function.Involutive.coe_toPerm, Bool.not_not, chi_not, C_mul, mul_assoc]

/-- **The Fourier coefficients of the odd part**: `ĝ(∅) = 1/2`, `ĝ(S) = f̂(S)` for `|S|` odd, and
`ĝ(S) = 0` for `|S|` even and nonempty. -/
theorem aeval_oddPart_coeff (S : Finset ι) :
    aeval oddPart (coeff S) = if S = ∅ then C (1 / 2) else if Even S.card then 0 else coeff S := by
  have hinv : (C ((2 ^ Fintype.card ι : ℝ)⁻¹) : MvPolynomial (ι → Bool) ℝ) *
      C (2 ^ Fintype.card ι) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (by positivity), C_1]
  have hsum : ∑ x : ι → Bool, C (chi S x) * oddPart x = C (1 / 2) *
      (∑ x : ι → Bool, C (chi S x) + ∑ x : ι → Bool, C (chi S x) * X x -
        ∑ x : ι → Bool, C (chi S x) * X fun i ↦ !x i) := by
    rw [← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [oddPart]; ring
  rw [sum_C_chi_mul_X, sum_C_chi_mul_X_not, ← map_sum, sum_chi] at hsum
  have hc : aeval oddPart (coeff S) =
      C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ x : ι → Bool, C (chi S x) * oddPart x := by
    simp only [coeff, map_mul, map_sum, aeval_C, algebraMap_eq, aeval_X]
  rw [hc, hsum]
  split_ifs with hS he
  · subst hS
    simp only [card_empty, pow_zero, C_1]
    linear_combination C (1 / 2) * hinv
  · simp only [he.neg_one_pow, C_0, C_1]
    ring
  · simp only [(Nat.not_even_iff_odd.1 he).neg_one_pow, C_0, C_neg, C_1]
    linear_combination (C (1 / 2) * 2 * coeff S) * hinv + coeff S * C_half_mul_two

/-- `Inf_i^{≤d}[g] = ∑_{S ∋ i, |S| ≤ d, |S| odd} f̂(S)²` for the odd part `g`. -/
theorem aeval_oddPart_lowInf (d : ℕ) (i : ι) :
    aeval oddPart (lowInf d i) = ∑ S with i ∈ S ∧ S.card ≤ d ∧ ¬Even S.card, coeff S ^ 2 := by
  rw [lowInf, map_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [map_pow, aeval_oddPart_coeff]
  by_cases hi : i ∈ S
  · by_cases he : Even S.card <;> simp [hi, ne_empty_of_mem hi, he]
  · simp [hi]

/-- `Inf_i^{≤d}[f]² - Inf_i^{≤d}[g]²` is a sum of squares for the odd part `g`. -/
theorem isSumSq_lowInf_sq_sub (d : ℕ) (i : ι) :
    IsSumSq (lowInf d i ^ 2 - aeval oddPart (lowInf d i) ^ 2) := by
  have ha : IsSumSq (aeval oddPart (lowInf d i)) := (isSumSq_lowInf d i).map (aeval oddPart)
  have hΔ : IsSumSq (lowInf d i - aeval oddPart (lowInf d i)) := by
    rw [aeval_oddPart_lowInf, lowInf, sum_filter, sum_filter, ← sum_sub_distrib]
    refine IsSumSq.sum fun S _ ↦ ?_
    by_cases h1 : i ∈ S ∧ S.card ≤ d <;> by_cases h2 : Even S.card <;>
      simp [h1, h2, IsSumSq.sq, IsSumSq.zero]
  have e : lowInf d i ^ 2 - aeval oddPart (lowInf d i) ^ 2 =
      (lowInf d i - aeval oddPart (lowInf d i)) *
        (lowInf d i - aeval oddPart (lowInf d i) + aeval oddPart (lowInf d i) +
          aeval oddPart (lowInf d i)) := by ring
  rw [e]
  exact hΔ.mul ((hΔ.add ha).add ha)

/-- `E_ρ[u(x) u(y)] = ∑_S ρ^{|S|} û(S)²` for `u = ∑_S û(S) χ_S`. -/
private theorem sum_corrWeight_mul_self {u : (ι → Bool) → MvPolynomial (ι → Bool) ℝ}
    {F : Finset ι → MvPolynomial (ι → Bool) ℝ} (hu : ∀ x, u x = ∑ S, C (chi S x) * F S)
    (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (corrWeight ρ x y) * (u x * u y) =
      ∑ S, C (ρ ^ S.card) * F S ^ 2 := by
  have h := sum_corrWeight_mul_fourier (R := MvPolynomial (ι → Bool) ℝ) ρ F F
  simp only [algebraMap_eq, ← hu] at h
  simpa only [sq] using h

/-- `E_ρ[f(x) f(y) + (1 - f(x)) (1 - f(y))] + 2 E_{-ρ}[g(x) g(y)] =
1 + 2 (f̂(∅) - 1/2)² + 2 ∑_{S ≠ ∅, |S| even} ρ^{|S|} f̂(S)²` for the odd part `g`. -/
theorem sum_corrWeight_add_oddPart (ρ : ℝ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool,
        C (corrWeight ρ x y) * (X x * X y + (1 - X x) * (1 - X y)) +
      2 * ∑ x : ι → Bool, ∑ y : ι → Bool, C (corrWeight (-ρ) x y) * (oddPart x * oddPart y) =
      1 + 2 * (coeff ∅ - C (1 / 2)) ^ 2 +
        ∑ S with S ≠ ∅ ∧ Even S.card, C (2 * ρ ^ S.card) * coeff S ^ 2 := by
  have hX : ∀ x : ι → Bool, (X x : MvPolynomial (ι → Bool) ℝ) = ∑ S, C (chi S x) * coeff S :=
    fun x ↦ (X_eq_sum_coeff x).trans (sum_congr rfl fun S _ ↦ mul_comm _ _)
  have h1 : ∀ x : ι → Bool, (1 - X x : MvPolynomial (ι → Bool) ℝ) =
      ∑ S, C (chi S x) * ((if S = ∅ then 1 else 0) - coeff S) := fun x ↦ by
    simp [mul_sub, sum_sub_distrib, ← hX, chi_empty]
  have hg : ∀ x : ι → Bool, oddPart x = ∑ S, C (chi S x) * aeval oddPart (coeff S) := fun x ↦ by
    simpa only [aeval_X, map_sum, map_mul, aeval_C, algebraMap_eq] using
      congrArg (aeval oddPart) (hX x)
  have hsplit : ∑ x : ι → Bool, ∑ y : ι → Bool,
      C (corrWeight ρ x y) * (X x * X y + (1 - X x) * (1 - X y)) =
        ∑ x : ι → Bool, ∑ y : ι → Bool, C (corrWeight ρ x y) * (X x * X y) +
          ∑ x : ι → Bool, ∑ y : ι → Bool, C (corrWeight ρ x y) *
            ((1 - X x) * (1 - X (R := ℝ) y)) := by
    simp only [mul_add, sum_add_distrib]
  rw [hsplit, sum_corrWeight_mul_self hX, sum_corrWeight_mul_self h1, sum_corrWeight_mul_self hg,
    sum_filter, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← add_sum_erase _ _ (mem_univ ∅), ← add_sum_erase _ _ (mem_univ ∅)]
  have hS : ∀ S ∈ univ.erase (∅ : Finset ι),
      C (ρ ^ S.card) * coeff S ^ 2 +
          C (ρ ^ S.card) * ((if S = ∅ then 1 else 0) - coeff S) ^ 2 +
        2 * (C ((-ρ) ^ S.card) * aeval oddPart (coeff S) ^ 2) =
      if S ≠ ∅ ∧ Even S.card then C (2 * ρ ^ S.card) * coeff S ^ 2 else 0 := by
    intro S hS
    have hS := ne_of_mem_erase hS
    rw [aeval_oddPart_coeff]
    rcases Nat.even_or_odd S.card with he | ho
    · simp only [hS, he, ne_eq, not_false_eq_true, and_true, ite_false, ite_true, C_mul,
        he.neg_pow, map_ofNat]
      ring
    · simp only [hS, Nat.not_even_iff_odd.2 ho, ite_false, and_false, ho.neg_pow, C_neg]
      ring
  rw [sum_congr rfl hS]
  simp only [card_empty, pow_zero, C_1, one_mul, ite_true, aeval_oddPart_coeff, ne_eq,
    not_true_eq_false, false_and, ite_false]
  linear_combination (2 * coeff ∅) * C_half_mul_two

end Cube

namespace MIS

variable {ι : Type*}

/-! ### The box -/

/-- `g(x) ≥ 0` on the box, in degree `deg g(x)` and size `‖g(x)‖₁`, for the odd part `g`. -/
theorem derives_oddPart (x : ι → Bool) :
    Derives (boxSystem (ι → Bool)) (Cube.oddPart x).totalDegree 1
      (coeffNorm1 (Cube.oddPart x)) (Cube.oddPart x) := by
  set y : ι → Bool := fun i ↦ !x i
  by_cases hx : y = x
  · have h : Cube.oddPart x = C (1 / 2) := by
      rw [Cube.oddPart, show (fun i ↦ !x i) = x from hx]
      ring
    rw [h]
    exact Derives.of_isSumSq _ (isSumSq_C (by norm_num)) le_rfl le_rfl
  classical
  have hx0 : (0 : (ι → Bool) →₀ ℕ) ≠ Finsupp.single x 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have hy0 : (0 : (ι → Bool) →₀ ℕ) ≠ Finsupp.single y 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have hxy : Finsupp.single x 1 ≠ Finsupp.single y 1 :=
    fun h ↦ hx ((Finsupp.single_left_inj one_ne_zero).1 h).symm
  have h0 : (Cube.oddPart x).coeff 0 = 1 / 2 := by
    simp only [Cube.oddPart, show (fun i ↦ !x i) = y from rfl]
    simp [coeff_X, hx0, hy0]
  have hx1 : (Cube.oddPart x).coeff (Finsupp.single x 1) = 1 / 2 := by
    simp only [Cube.oddPart, show (fun i ↦ !x i) = y from rfl]
    simp [coeff_X, coeff_one, hx0.symm, hxy]
  have hy1 : (Cube.oddPart x).coeff (Finsupp.single y 1) = -(1 / 2) := by
    simp [Cube.oddPart, coeff_X, coeff_one, hy0.symm, hxy.symm, y]
  have hdeg : 1 ≤ (Cube.oddPart x).totalDegree := by
    simpa using le_totalDegree (s := Finsupp.single x 1) (p := Cube.oddPart x)
      (by rw [mem_support_iff, hx1]; norm_num)
  have hnorm : 3 / 2 ≤ coeffNorm1 (Cube.oddPart x) := by
    have h := sum_abs_coeff_le_coeffNorm1 (Cube.oddPart x)
      {0, Finsupp.single x 1, Finsupp.single y 1}
    rw [sum_insert (by simp [hx0, hy0]), sum_insert (by simp [hxy]), sum_singleton, h0, hx1,
      hy1] at h
    norm_num at h
    linarith
  have hd := ((derives_X x).C_mul (c := 1 / 2) (by norm_num)).add
    ((derives_one_sub_X y).C_mul (c := 1 / 2) (by norm_num))
  refine (hd.mono hdeg (by linarith)).congr ?_
  rw [Cube.oddPart]
  ring

/-- Substituting the odd part `g` for both functions maps the box of two functions to proofs from
the box, in the degree and size of the substituted constraint. -/
theorem derives_aeval_oddPart {b : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ}
    (hb : b ∈ (boxSystem ((ι → Bool) ⊕ (ι → Bool))).ineq) :
    Derives (boxSystem (ι → Bool)) (aeval (Sum.elim Cube.oddPart Cube.oddPart) b).totalDegree 1
      (coeffNorm1 (aeval (Sum.elim Cube.oddPart Cube.oddPart) b))
      (aeval (Sum.elim Cube.oddPart Cube.oddPart) b) := by
  rcases hb with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · rcases v with x | x <;> simpa using derives_oddPart x
  · rcases v with x | x <;> simpa [Cube.one_sub_oddPart] using derives_oddPart fun i ↦ !x i

variable [Fintype ι] [DecidableEq ι]

/-! ### Sums of squares -/

/-- `E_ρ[f(x) f(y) + (1 - f(x)) (1 - f(y))] + 2 E_{-ρ}[g(x) g(y)] - 1` is a sum of squares for the
odd part `g`, in degree `2` and size `2ⁿ⁺¹ + 9/2`. -/
theorem derives_sum_corrWeight_add_oddPart {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Derives (∅ : System (ι → Bool)) 2 0 (2 * 2 ^ Fintype.card ι + 9 / 2)
      (∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X x * X y + (1 - X x) * (1 - X y)) +
        2 * ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight (-ρ) x y) * (Cube.oddPart x * Cube.oddPart y) - 1) := by
  have hsum := Derives.sum_C_mul_coeff_sq (∅ : System (ι → Bool)) le_rfl 0
    (c := fun S : Finset ι ↦ if S ≠ ∅ ∧ Even S.card then 2 * ρ ^ S.card else 0) (B := 2) fun S ↦ by
      split_ifs with h
      · have h1 : ρ ^ S.card ≤ 1 := (le_abs_self _).trans
          ((abs_pow ρ S.card).trans_le (pow_le_one₀ (abs_nonneg ρ) hρ))
        exact ⟨by linarith [h.2.pow_nonneg ρ], by linarith⟩
      · norm_num
  have hsq := Derives.of_isSumSq (∅ : System (ι → Bool)) (k := 2) (q := 0) (Z := 9 / 2)
    (isSumSq_C_mul (c := 2) (by norm_num) (IsSumSq.sq (Cube.coeff ∅ - C (1 / 2))))
    ((totalDegree_C_mul_le _ _).trans ((totalDegree_pow_le_of_le 2 (totalDegree_sub_le_of_le
      (Cube.totalDegree_coeff_le ∅) (totalDegree_C (1 / 2 : ℝ)).le)).trans (by simp)))
    (by
      rw [coeffNorm1_C_mul, abs_of_pos (by norm_num)]
      have := coeffNorm1_pow_le_of_le (coeffNorm1_sub_le_of_le
        (Cube.coeffNorm1_coeff_le (∅ : Finset ι))
        (coeffNorm1_C (1 / 2 : ℝ)).le) 2
      rw [abs_of_pos (by norm_num)] at this
      linarith)
  refine ((hsq.add hsum).mono_size (by linarith)).congr ?_
  rw [Cube.sum_corrWeight_add_oddPart, sum_filter, map_ofNat]
  simp only [apply_ite C, C_0, ite_mul, zero_mul]
  ring

/-- `Inf^{≤d}[f]` and `Inf^{≤d}[g]` for the odd part `g`: Fourier weights of degree `2` and
`‖·‖₁ ≤ 2ⁿ`. -/
private theorem lowInf_bounds (d : ℕ) (i : ι) :
    (Cube.lowInf d i ^ 2).totalDegree ≤ 4 ∧ coeffNorm1 (Cube.lowInf d i ^ 2) ≤ 4 ^ Fintype.card ι ∧
      (aeval Cube.oddPart (Cube.lowInf d i) ^ 2).totalDegree ≤ 4 ∧
        coeffNorm1 (aeval Cube.oddPart (Cube.lowInf d i) ^ 2) ≤ 4 ^ Fintype.card ι := by
  have h4 : ((2 : ℝ) ^ Fintype.card ι) ^ 2 = 4 ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [Cube.aeval_oddPart_lowInf, Cube.lowInf]
  refine ⟨totalDegree_pow_le_of_le 2 (Cube.totalDegree_sum_coeff_sq_le _), ?_,
    totalDegree_pow_le_of_le 2 (Cube.totalDegree_sum_coeff_sq_le _), ?_⟩
  · exact (coeffNorm1_pow_le_of_le (Cube.coeffNorm1_sum_coeff_sq_le _) 2).trans_eq h4
  · exact (coeffNorm1_pow_le_of_le (Cube.coeffNorm1_sum_coeff_sq_le _) 2).trans_eq h4

/-- `∑ᵢ (Inf_i^{≤d}[f]² - Inf_i^{≤d}[g]²)` is a sum of squares for the odd part `g`, in degree `4`
and size `2n 4ⁿ`. -/
theorem derives_sum_lowInf_sq_sub (d : ℕ) :
    Derives (∅ : System (ι → Bool)) 4 0 (2 * Fintype.card ι * 4 ^ Fintype.card ι)
      (∑ i, Cube.lowInf d i ^ 2 - ∑ i, aeval Cube.oddPart (Cube.lowInf d i) ^ 2) := by
  refine Derives.of_isSumSq _ ?_ ?_ ?_
  · rw [← sum_sub_distrib]
    exact IsSumSq.sum fun i _ ↦ Cube.isSumSq_lowInf_sq_sub d i
  · exact (totalDegree_sub_le_of_le (totalDegree_finsetSum_le fun i _ ↦ (lowInf_bounds d i).1)
      (totalDegree_finsetSum_le fun i _ ↦ (lowInf_bounds d i).2.2.1)).trans (by simp)
  · have h := coeffNorm1_sub_le_of_le
      (coeffNorm1_sum_le_card_mul (univ : Finset ι) _ fun i _ ↦ (lowInf_bounds d i).2.1)
      (coeffNorm1_sum_le_card_mul (univ : Finset ι) _ fun i _ ↦ (lowInf_bounds d i).2.2.2)
    rw [card_univ] at h
    linarith

end MIS

end SoS
