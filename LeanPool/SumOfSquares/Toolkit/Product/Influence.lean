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

public import LeanPool.SumOfSquares.Toolkit.Product.Noise

/-!
# Influences and the Efron–Stein inequality

For a finite probability space `(Ω, μ)` (`SoS.FinProb`) and the truth table `f(w) = X w` of a
function on `Ω^ι`, `n = |ι|`, with the Efron–Stein norms `Q_E = ‖f^{=E}‖₂²` (`SoS.FinProb.esSq`):

* the **influence** `Inf_i[f] = E[(Lᵢ f)²] = E[Varᵢ f] = ∑_{E ∋ i} Q_E` (`SoS.FinProb.inf`,
  `SoS.FinProb.inf_eq_sum`) and the **total influence** `I[f] = ∑ᵢ Inf_i[f] = ∑_E |E| Q_E`
  (`SoS.FinProb.totalInf`, `SoS.FinProb.totalInf_eq_sum`);
* `Q_∅ = (E f)²` (`SoS.FinProb.esSq_empty`), so `Var[f] = Q - (E f)² = ∑_{E ≠ ∅} Q_E`
  (`SoS.FinProb.normSq_eq_sum`);
* a combination `∑_E c_E Q_E` with `0 ≤ c_E ≤ B` is a sum of squares in degree `2` and size
  `5^n B`, since `‖Q_E‖₁ ≤ 4^{|E|}` (`SoS.Derives.sum_C_mul_esSq`).

* **The Efron–Stein inequality, at every level** (`SoS.Derives.efron_stein`):
  `k ∑_{|E| ≥ k} Q_E ≤ I[f]`, from no hypotheses, in degree `2` and size `n 5^n`;
  coefficientwise, `|E| - k [|E| ≥ k] ≥ 0`. At `k = 1` it is `Var[f] ≤ ∑ᵢ E[Varᵢ f]`.

## References

* [B. Efron and C. Stein, *The jackknife estimate of variance*][ES81]
* [J. M. Steele, *An Efron–Stein inequality for nonsymmetric statistics*][Ste86]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

namespace FinProb

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι] (P : FinProb Ω)

/-- The influence `Inf_i[f] = E_x[(Lᵢ f)(x)²] = E[Varᵢ f]` of the coordinate `i`. -/
noncomputable def inf (i : ι) : MvPolynomial (ι → Ω) ℝ := P.expect fun x ↦ P.deriv {i} x ^ 2

/-- The total influence `I[f] = ∑ᵢ Inf_i[f]`. -/
noncomputable def totalInf : MvPolynomial (ι → Ω) ℝ := ∑ i : ι, P.inf i

/-- `Inf_i[f] = ∑_{E ∋ i} Q_E`. -/
theorem inf_eq_sum (i : ι) : P.inf i = ∑ E with i ∈ E, P.esSq E := by
  simp only [inf, P.deriv_eq_sum, P.expect_sum_esPart_sq, sum_filter, singleton_subset_iff]
  refine sum_congr rfl fun E _ ↦ ?_
  split_ifs <;> simp

/-- `I[f] = ∑_E |E| Q_E`. -/
theorem totalInf_eq_sum : P.totalInf = ∑ E : Finset ι, C (E.card : ℝ) * P.esSq E := by
  simp only [totalInf, inf_eq_sum, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun E _ ↦ ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← map_natCast C]

/-- `Q_∅ = (E f)²`. -/
theorem esSq_empty : P.esSq (∅ : Finset ι) = P.expect (fun x ↦ X x) ^ 2 := by
  have h : ∀ x : ι → Ω, P.esPart ∅ x = P.expect (fun w ↦ X w) := fun x ↦ by
    simp only [esPart, notMem_empty, ↓reduceIte, Product.op, kAvg, expect, Product.avg]
  simp only [esSq, h, expect, Product.avg, ← sum_mul, ← map_sum, P.sum_prod_μ, map_one, one_mul]

end FinProb

namespace Derives

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype ι] [DecidableEq ι]

/-- A combination `∑_E c_E Q_E` of Efron–Stein norms with `0 ≤ c_E ≤ B` is a sum of squares, in
degree `2` and size `5^n B`, `n = |ι|`. -/
theorem sum_C_mul_esSq (A : System (ι → Ω)) {k : ℕ} (hk : 2 ≤ k) (q : ℕ) (P : FinProb Ω)
    {c : Finset ι → ℝ} {B : ℝ} (hc : ∀ E, 0 ≤ c E ∧ c E ≤ B) :
    Derives A k q (5 ^ Fintype.card ι * B) (∑ E, C (c E) * P.esSq E) := by
  refine of_isSumSq A (IsSumSq.sum fun E _ ↦ isSumSq_C_mul (hc E).1 (P.isSumSq_esSq E)) ?_ ?_
  · exact totalDegree_finsetSum_le fun E _ ↦ (totalDegree_C_mul_le _ _).trans
      ((P.totalDegree_esSq_le E).trans hk)
  · refine (coeffNorm1_sum_le _ _).trans ?_
    calc ∑ E, coeffNorm1 (C (c E) * P.esSq E) ≤ ∑ E : Finset ι, B * 4 ^ E.card :=
          sum_le_sum fun E _ ↦ by
            rw [coeffNorm1_C_mul, abs_of_nonneg (hc E).1]
            exact mul_le_mul (hc E).2 (P.coeffNorm1_esSq_le E) (coeffNorm1_nonneg _)
              ((hc E).1.trans (hc E).2)
      _ = 5 ^ Fintype.card ι * B := by
          rw [← mul_sum, Product.sum_pow_card]
          norm_num [mul_comm]

/-- **The Efron–Stein inequality, at every level**: `k ∑_{|E| ≥ k} Q_E ≤ I[f]` for the truth table
`f` of a function on a finite product space `Ω^ι` and every `k`, with the Efron–Stein norms
`Q_E = ‖f^{=E}‖₂²`: from no hypotheses, in degree `2` and size `n 5^n`, `n = |ι|`. At `k = 1` it
is `Var[f] ≤ ∑ᵢ E[Varᵢ f]`.

No SoS source found; classical: the bound on the variance is the Efron–Stein inequality [ES81,
Theorem 2], [Ste86, (2.1)], and every level follows from the formula for the total influence in
[ODo14, Proposition 8.23]. -/
theorem efron_stein (P : FinProb Ω) (k : ℕ) :
    Derives (∅ : System (ι → Ω)) 2 0 (Fintype.card ι * 5 ^ Fintype.card ι)
      (P.totalInf - C (k : ℝ) * ∑ E with k ≤ E.card, P.esSq E) := by
  set c : Finset ι → ℝ := fun E ↦ E.card - if k ≤ E.card then (k : ℝ) else 0
  have hc : ∀ E : Finset ι, 0 ≤ c E ∧ c E ≤ Fintype.card ι := fun E ↦ by
    have hn : (E.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ E
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [c]
    split_ifs with h
    · have : (k : ℝ) ≤ E.card := by exact_mod_cast h
      constructor <;> linarith
    · constructor <;> linarith [(Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card)]
  refine ((sum_C_mul_esSq ∅ le_rfl 0 P hc).mono_size (mul_comm _ _).le).congr ?_
  rw [P.totalInf_eq_sum, mul_sum, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun E _ ↦ ?_
  simp only [c]
  split_ifs
  · rw [map_sub]
    ring
  · simp

end Derives

end SoS
