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

/-!
# Newton polytopes of sums of squares, and forms that are not sums of squares

The monomials of the terms of a sum of squares lie in half its Newton polytope. So some
nonnegative forms are not sums of squares, and have no sum-of-squares proof of nonnegativity.
For a weight `w : σ → ℤ` and a monomial `α`, `⟨w, α⟩ = ∑ᵢ αᵢ wᵢ` is `Finsupp.weight w α`.

* **Half Newton polytopes** (`SoS.two_mul_weight_le`): for real polynomials, if
  `⟨w, α⟩ ≤ c` for every monomial `α` of `∑ q ∈ L, q * q`, then `2⟨w, β⟩ ≤ c` for every
  monomial `β` of every `q ∈ L`. Hence, in a sum of squares, the coefficient of `γ` is nonnegative
  if no two distinct monomials satisfying such halved inequalities add up to `γ`
  (`SoS.NewtonPolytope.coeff_nonneg_of_weight`).
* **The Motzkin form** `x⁴y² + x²y⁴ + z⁶ - 3x²y²z²` is nonnegative (`SoS.eval_motzkin_nonneg`)
  and not a sum of squares (`SoS.not_isSumSq_motzkin`), so `motzkin ≥ 0` has no proof from no
  hypotheses, of any degree (`SoS.not_derives_motzkin`).
* **The Choi–Lam quartic** `w⁴ + x²y² + y²z² + z²x² - 4wxyz` is nonnegative
  (`SoS.eval_choiLam_nonneg`) and not a sum of squares (`SoS.not_isSumSq_choiLam`), so
  `choiLam ≥ 0` has no proof from no hypotheses, of any degree (`SoS.not_derives_choiLam`).

## Proof sketch

* Half Newton polytopes: let `M` be the largest weight of a monomial of a `q ∈ L`. All other
  products of monomials having smaller weight, the part of weight `2M` of `∑ q * q` is the sum of
  the squares of the parts of weight `M` of the `q`
  (`MvPolynomial.weightedHomogeneousComponent_mul_self`). One of these parts is nonzero, so
  this sum of squares is nonzero, and the sum has a monomial of weight `2M ≤ c`.
* Motzkin: with `s = x² + y²`, `p = x²y²`, and `t = z²`, the form is
  `p(s - 3t) + t³ = ((x² - y²)²(3t - s) + (s + t)(s - 2t)²) / 4`, nonnegative by the first
  expression if `s ≥ 3t` and by the second if `s ≤ 3t`. The halved inequalities for the weights
  `±(1, 1, 1)`, `(-2, 1, 0)`, `(1, -2, 0)` hold only at `(2, 1, 0)`, `(1, 2, 0)`, `(0, 0, 3)`,
  `(1, 1, 1)`, and the only two of these adding up to `(2, 2, 2)` are `(1, 1, 1)` twice. So the
  coefficient of `x²y²z²` in a sum of squares is nonnegative, while in the form it is `-3`.
* Choi–Lam: the quartic is `(w² - xy)² + z²(x - y)² + 2xy(w - z)²`, and also
  `(w² + xy)² + z²(x + y)² - 2xy(w + z)²`; one of the two is nonnegative term by term. The halved
  inequalities for the weights `±(1, 1, 1, 1)`, `(0, 1, -1, -1)`, `(0, -1, 1, -1)`,
  `(0, -1, -1, 1)` hold only at `(2, 0, 0, 0)`, `(0, 1, 1, 0)`, `(0, 0, 1, 1)`, `(0, 1, 0, 1)`, and
  no two of these add up to `(1, 1, 1, 1)`. So the coefficient of `wxyz` in a sum of squares is
  `0`, while in the quartic it is `-4`.

## References

* [M.-D. Choi and T. Y. Lam, *Extremal positive semidefinite forms*][CL77]
* [M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*][Lau09]
* [B. Reznick, *Extremal PSD forms with few terms*][Rez78]
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*}

namespace NewtonPolytope

/-- The coefficient of `γ` in `∑ q ∈ L, q * q` is nonnegative if no two distinct monomials of a
`q ∈ L` add up to `γ`. -/
theorem coeff_list_sum_mul_self_nonneg {L : List (MvPolynomial σ ℝ)} {γ : σ →₀ ℕ}
    (h : ∀ q ∈ L, ∀ a ∈ q.support, ∀ b ∈ q.support, a + b = γ → a = b) :
    0 ≤ ((L.map fun q ↦ q * q).sum).coeff γ := by
  classical
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    refine add_nonneg ?_ (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    rw [coeff_mul]
    refine Finset.sum_nonneg fun x hx ↦ ?_
    by_cases h₁ : x.1 ∈ p.support
    · by_cases h₂ : x.2 ∈ p.support
      · rw [h p List.mem_cons_self _ h₁ _ h₂ (Finset.mem_antidiagonal.1 hx)]
        exact mul_self_nonneg _
      · simp [notMem_support_iff.1 h₂]
    · simp [notMem_support_iff.1 h₁]

end NewtonPolytope

/-- **Half Newton polytopes.** If every monomial `α` of `∑ q ∈ L, q * q` has `⟨w, α⟩ ≤ c` for an
integer weight `w`, then every monomial `β` of every `q ∈ L` has `2⟨w, β⟩ ≤ c`. Applied to all
weights, this says that the monomials of each `q` lie in half the Newton polytope of the sum.

Known; [Rez78, Theorem 1] (for forms, `C(g_j) ⊆ (1/2) C(f)` when `f = ∑ g_j²`, for the Newton
polytopes `C`), for polynomials [Lau09, Theorem 8.1(ii)]. -/
theorem two_mul_weight_le {L : List (MvPolynomial σ ℝ)} (w : σ → ℤ) {c : ℤ}
    (hc : ∀ α ∈ ((L.map fun q ↦ q * q).sum).support, Finsupp.weight w α ≤ c)
    {q : MvPolynomial σ ℝ} (hq : q ∈ L) {β : σ →₀ ℕ} (hβ : β ∈ q.support) :
    2 * Finsupp.weight w β ≤ c := by
  classical
  have hβS : β ∈ L.toFinset.biUnion support :=
    Finset.mem_biUnion.2 ⟨q, List.mem_toFinset.2 hq, hβ⟩
  obtain ⟨α₀, hα₀S, hmax⟩ := (L.toFinset.biUnion support).exists_max_image (Finsupp.weight w)
    ⟨β, hβS⟩
  obtain ⟨q₀, hq₀, hα₀⟩ := Finset.mem_biUnion.1 hα₀S
  rw [List.mem_toFinset] at hq₀
  set M := Finsupp.weight w α₀
  have hle : ∀ p ∈ L, ∀ γ ∈ p.support, Finsupp.weight w γ ≤ M :=
    fun p hp γ hγ ↦ hmax γ (Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, hγ⟩)
  suffices 2 * M ≤ c by linarith [hle q hq β hβ]
  by_contra! hlt
  -- The part of weight `2M` of the sum vanishes, and it is the sum of the squares of the parts
  -- of weight `M`.
  have hzero : weightedHomogeneousComponent w (2 * M) ((L.map fun q ↦ q * q).sum) = 0 :=
    weightedHomogeneousComponent_eq_zero' _ _ fun d hd ↦ ((hc d hd).trans_lt hlt).ne
  have hsq : L.map (weightedHomogeneousComponent w (2 * M) ∘ fun q ↦ q * q) =
      (L.map (weightedHomogeneousComponent w M)).map fun p ↦ p * p := by
    rw [List.map_map]
    exact List.map_congr_left fun p hp ↦
      weightedHomogeneousComponent_mul_self (hle p hp)
  rw [map_list_sum, List.map_map, hsq] at hzero
  have h₀ := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff α₀)
    (IsFormallyReal.eq_zero_of_list_sum_mul_self_eq_zero hzero _ (List.mem_map.2 ⟨q₀, hq₀, rfl⟩))
  rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl] at h₀
  exact mem_support_iff.1 hα₀ h₀

namespace NewtonPolytope

/-- Let `g` be a sum of squares with `⟨w i, α⟩ ≤ c i` for every `i` and every monomial `α` of `g`.
If no two distinct monomials `a`, `b` with `2⟨w i, a⟩ ≤ c i` and `2⟨w i, b⟩ ≤ c i` for every `i`
add up to `γ`, then the coefficient of `γ` in `g` is nonnegative. -/
theorem coeff_nonneg_of_weight {g : MvPolynomial σ ℝ} (hg : IsSumSq g) {k : ℕ}
    (w : Fin k → σ → ℤ) (c : Fin k → ℤ) (hc : ∀ i, ∀ α ∈ g.support, Finsupp.weight (w i) α ≤ c i)
    {γ : σ →₀ ℕ} (h : ∀ a b : σ →₀ ℕ, (∀ i, 2 * Finsupp.weight (w i) a ≤ c i) →
      (∀ i, 2 * Finsupp.weight (w i) b ≤ c i) → a + b = γ → a = b) :
    0 ≤ g.coeff γ := by
  obtain ⟨L, rfl⟩ := hg.exists_list
  exact coeff_list_sum_mul_self_nonneg fun q hq a ha b hb ↦ h a b
    (fun i ↦ two_mul_weight_le (w i) (hc i) hq ha) fun i ↦ two_mul_weight_le (w i) (hc i) hq hb

end NewtonPolytope

/-- The Motzkin form `x⁴y² + x²y⁴ + z⁶ - 3x²y²z²`. -/
noncomputable def motzkin : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 2 ^ 6 - C 3 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

/-- The monomials of the Motzkin form. -/
private theorem support_motzkin : motzkin.support ⊆ {Finsupp.single 0 4 + Finsupp.single 1 2,
    Finsupp.single 0 2 + Finsupp.single 1 4, Finsupp.single 2 6,
    Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2} := by
  intro α hα
  contrapose hα
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hα
  rw [notMem_support_iff]
  simp [motzkin, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, coeff_monomial,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄]

/-- The Motzkin form is nonnegative.

Known; for the Motzkin form, nonnegative by the arithmetic–geometric inequality and not a sum of
squares, by the monomials the squares can contain, in [CL77, Proposition 2.3] (there `S'`,
attributed to Motzkin), and by Newton polytopes in [Rez78, Theorem 4] (`M` is an optimal yoyo, p.
369). -/
theorem eval_motzkin_nonneg (x : Fin 3 → ℝ) : 0 ≤ eval x motzkin := by
  simp only [motzkin, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]
  have hp : 0 ≤ x 0 ^ 2 * x 1 ^ 2 := by positivity
  have ht : 0 ≤ x 2 ^ 2 := sq_nonneg _
  rcases le_total (3 * x 2 ^ 2) (x 0 ^ 2 + x 1 ^ 2) with h | h
  · nlinarith [mul_nonneg hp (sub_nonneg.2 h), pow_nonneg ht 3]
  · nlinarith [mul_nonneg (sq_nonneg (x 0 ^ 2 - x 1 ^ 2)) (sub_nonneg.2 h),
      mul_nonneg (add_nonneg (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) ht)
        (sq_nonneg (x 0 ^ 2 + x 1 ^ 2 - 2 * x 2 ^ 2))]

/-- The Motzkin form is not a sum of squares of real polynomials.

Known; for the Motzkin form, nonnegative by the arithmetic–geometric inequality and not a sum of
squares, by the monomials the squares can contain, in [CL77, Proposition 2.3] (there `S'`,
attributed to Motzkin), and by Newton polytopes in [Rez78, Theorem 4] (`M` is an optimal yoyo, p.
369). -/
theorem not_isSumSq_motzkin : ¬ IsSumSq motzkin := by
  intro h
  have hγ := NewtonPolytope.coeff_nonneg_of_weight h
    ![![1, 1, 1], ![-1, -1, -1], ![-2, 1, 0], ![1, -2, 0]] ![6, -6, 0, 0] ?_
    (γ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2) ?_
  · norm_num [motzkin, X_pow_eq_monomial, monomial_mul_monomial, C_mul_monomial, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_succ] at hγ
  · intro i α hα
    have := support_motzkin hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [Finsupp.weight_single]
  · intro a b ha hb hab
    simp [Fin.forall_fin_succ, Finsupp.weight_eq_sum, Fin.sum_univ_three] at ha hb
    simp [Finsupp.ext_iff, Fin.forall_fin_succ] at hab ⊢
    omega

/-- `motzkin ≥ 0` has no sum-of-squares proof from no hypotheses, of any degree and size.

Known; for the Motzkin form, nonnegative by the arithmetic–geometric inequality and not a sum of
squares, by the monomials the squares can contain, in [CL77, Proposition 2.3] (there `S'`,
attributed to Motzkin), and by Newton polytopes in [Rez78, Theorem 4] (`M` is an optimal yoyo, p.
369). -/
theorem not_derives_motzkin {k q : ℕ} {Z : ℝ} : ¬ Derives (∅ : System (Fin 3)) k q Z motzkin :=
  fun h ↦ not_isSumSq_motzkin h.isSumSq_of_empty

/-- The Choi–Lam quartic `w⁴ + x²y² + y²z² + z²x² - 4wxyz`. -/
noncomputable def choiLam : MvPolynomial (Fin 4) ℝ :=
  X 0 ^ 4 + X 1 ^ 2 * X 2 ^ 2 + X 2 ^ 2 * X 3 ^ 2 + X 3 ^ 2 * X 1 ^ 2 -
    C 4 * X 0 * X 1 * X 2 * X 3

/-- The monomials of the Choi–Lam quartic. -/
private theorem support_choiLam : choiLam.support ⊆ {Finsupp.single 0 4,
    Finsupp.single 1 2 + Finsupp.single 2 2, Finsupp.single 2 2 + Finsupp.single 3 2,
    Finsupp.single 3 2 + Finsupp.single 1 2,
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1} := by
  intro α hα
  contrapose hα
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hα
  rw [notMem_support_iff]
  simp [choiLam, X, monomial_pow, monomial_mul_monomial, C_mul_monomial, coeff_monomial,
    Ne.symm h₁, Ne.symm h₂, Ne.symm h₃, Ne.symm h₄, Ne.symm h₅]

/-- The Choi–Lam quartic is nonnegative.

Known; for the Choi–Lam quartic, [CL77, Proposition 2.1] (nonnegative by the arithmetic–geometric
inequality, and not a sum of squares, as the squares can only involve `xy`, `yz`, `zx`, and
`w²`). -/
theorem eval_choiLam_nonneg (x : Fin 4 → ℝ) : 0 ≤ eval x choiLam := by
  simp only [choiLam, map_sub, map_add, map_mul, map_pow, eval_X, eval_C]
  rcases le_total 0 (x 1 * x 2) with h | h
  · nlinarith [sq_nonneg (x 0 ^ 2 - x 1 * x 2),
      mul_nonneg (sq_nonneg (x 3)) (sq_nonneg (x 1 - x 2)), mul_nonneg h (sq_nonneg (x 0 - x 3))]
  · nlinarith [sq_nonneg (x 0 ^ 2 + x 1 * x 2),
      mul_nonneg (sq_nonneg (x 3)) (sq_nonneg (x 1 + x 2)),
      mul_nonneg (neg_nonneg.2 h) (sq_nonneg (x 0 + x 3))]

/-- The Choi–Lam quartic is not a sum of squares of real polynomials.

Known; for the Choi–Lam quartic, [CL77, Proposition 2.1] (nonnegative by the arithmetic–geometric
inequality, and not a sum of squares, as the squares can only involve `xy`, `yz`, `zx`, and
`w²`). -/
theorem not_isSumSq_choiLam : ¬ IsSumSq choiLam := by
  intro h
  have hγ := NewtonPolytope.coeff_nonneg_of_weight h
    ![![1, 1, 1, 1], ![-1, -1, -1, -1], ![0, 1, -1, -1], ![0, -1, 1, -1], ![0, -1, -1, 1]]
    ![4, -4, 0, 0, 0] ?_
    (γ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1) ?_
  · norm_num [choiLam, X, monomial_pow, monomial_mul_monomial, C_mul_monomial, coeff_monomial,
      Finsupp.ext_iff, Fin.forall_fin_succ] at hγ
  · intro i α hα
    have := support_choiLam hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> fin_cases i <;> simp [Finsupp.weight_single]
  · intro a b ha hb hab
    simp [Fin.forall_fin_succ, Finsupp.weight_eq_sum, Fin.sum_univ_four] at ha hb
    simp [Finsupp.ext_iff, Fin.forall_fin_succ] at hab ⊢
    omega

/-- `choiLam ≥ 0` has no sum-of-squares proof from no hypotheses, of any degree and size.

Known; for the Choi–Lam quartic, [CL77, Proposition 2.1] (nonnegative by the arithmetic–geometric
inequality, and not a sum of squares, as the squares can only involve `xy`, `yz`, `zx`, and
`w²`). -/
theorem not_derives_choiLam {k q : ℕ} {Z : ℝ} : ¬ Derives (∅ : System (Fin 4)) k q Z choiLam :=
  fun h ↦ not_isSumSq_choiLam h.isSumSq_of_empty

end SoS
