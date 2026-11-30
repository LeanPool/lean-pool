/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Linarith

/-!
# Endpoint envelope for an even product of linear factors

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 173–183:
the definitions of `R` and `M` and Lemma `lem:geom` (1). DAG node: `G01H_ProductEnvelope`.

This generic finite-product statement supplies the exact supremum and rationality needed
for the source perturbation coefficient. The endpoint-attainment argument expands the
source's omitted justification. It retains the actual supremum used in the source.

The roots may repeat. Injectivity and rationality are hypotheses of their own conclusion
clauses only. All derivatives here are formal polynomial derivatives followed by evaluation.
The second derivative is a sum over ordered distinct pairs, including empty products when
the index type has exactly two elements.
-/

@[expose] public section

noncomputable section

universe u

namespace Hilbert16

/-- Simultaneous endpoint domination for a polynomial with an even number of roots in `(0,1)`.

Source: §2.1, lines 173–183, of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
The agent-written expansion of the source argument is recorded in `G01H_ProductEnvelope`.

Proof: Write `U` for the full finite index set, `n` for its cardinality and `p_i=X-C(c_i)`.
The finite-product derivative rule and `p_i'=1` give
`P'=Σ_i ∏_{j∈U\{i}} p_j`. Differentiate this finite sum and apply the same rule to each
product with one index removed. This gives
`P''=Σ_i Σ_{j∈U\{i}} ∏_{k∈(U\{i})\{j}} p_k`.
Evaluation commutes with these products and sums, giving the two displayed formulas.
Distinct indices remain distinct even when their roots coincide; the second sum counts
both orders of each pair.

For `y∈[-2,2]`, the bound `|y-c_i|≤|y|+c_i≤2+c_i` holds for every index.
For any remaining set of indices `T`, put `A_T=∏_{i∈T}(2+c_i)`.
Multiplicativity of absolute value and the nonnegative finite-product comparison imply
`|∏_{i∈T}(y-c_i)|≤A_T`. Every `A_T` is positive, including the empty product `1`.
At `y=-2` the product itself equals `(-1)^|T| A_T`. The index counts `n`, `n-1`, `n-2`
are respectively even, odd, even. Thus `P(-2)=A_U`,
`P'(-2)=-Σ_i A_{U\{i}}`, and `P''(-2)=Σ_iΣ_{j≠i}A_{(U\{i})\{j}}`.
The first derivative is negative and the second positive: `n≥2` ensures a nonempty
first sum and an ordered distinct pair for the second sum. Apply the finite-sum triangle
inequality once to `P'` and twice to `P''`, and bound each omitted product by its `A_T`.
The resulting sums are exactly the absolute endpoint derivatives. Together with the
bound for `P` this proves the three endpoint bounds. Adding gives `F(y)≤F(-2)=E≥0`.

The image of `[-2,2]` under `F` contains `E`, attained at `-2`, and every image value
is at most `E`. It therefore has greatest element `E`; `IsGreatest.csSup_eq` gives its
real supremum. Membership and the upper bound also supply nonemptiness and boundedness.

If each root is rational, choose rational representatives `r_i`. In the preceding
formula for `E`, replace each `A_T` by the rational product `a_T=∏_{i∈T}(2+r_i)`.
The rational number `a_U+Σ_i a_{U\{i}}+Σ_iΣ_{j≠i}a_{(U\{i})\{j}}` casts to `E`,
because the rational-to-real ring homomorphism preserves each finite sum and product.
This proves rationality by an explicit witness, not by a closure claim about suprema.

If `y>2`, all factors `y-c_i` are positive. If `y<-2`, they are all negative but each
summand of `P''` has the even number `n-2` of them, so it is positive as well.
When `n=2` each such product is `1`. There is at least one ordered distinct pair, and
every term is positive; consequently `P''(y)>0` throughout `|y|>2`.

Finally assume `c` is injective and evaluate the first-derivative formula at `c_i`.
Every summand indexed by `j≠i` retains the factor `c_i-c_i=0`. The sole surviving
term is `∏_{j≠i}(c_i-c_j)`. Its factors are all nonzero by injectivity, so the product
and hence the derivative are nonzero. No earlier step requires injectivity. -/
theorem productEnvelope {ι : Type u} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (heven : Even (Fintype.card ι)) (hcard : 2 ≤ Fintype.card ι)
    (hc : ∀ i : ι, 0 < c i ∧ c i < 1) :
    let P : Polynomial ℝ := ∏ i : ι, (Polynomial.X - Polynomial.C (c i))
    let E : ℝ := P.eval (-2) - P.derivative.eval (-2) + P.derivative.derivative.eval (-2)
    let F : ℝ → ℝ := fun y ↦ |P.eval y| + |P.derivative.eval y| +
      |P.derivative.derivative.eval y|
    (∀ y : ℝ, P.derivative.eval y =
      ∑ i : ι, ∏ j ∈ Finset.univ.erase i, (y - c j)) ∧
    (∀ y : ℝ, P.derivative.derivative.eval y =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ∏ k ∈ (Finset.univ.erase i).erase j, (y - c k)) ∧
    (∀ y ∈ Set.Icc (-2 : ℝ) 2,
      |P.eval y| ≤ |P.eval (-2)| ∧
      |P.derivative.eval y| ≤ |P.derivative.eval (-2)| ∧
      |P.derivative.derivative.eval y| ≤ |P.derivative.derivative.eval (-2)|) ∧
    E = F (-2) ∧
    0 ≤ E ∧
    (∀ y ∈ Set.Icc (-2 : ℝ) 2, F y ≤ E) ∧
    sSup (F '' Set.Icc (-2 : ℝ) 2) = E ∧
    ((∀ i : ι, ∃ r : ℚ, (r : ℝ) = c i) → ∃ e : ℚ, (e : ℝ) = E) ∧
    (∀ y : ℝ, 2 < |y| → 0 < P.derivative.derivative.eval y) ∧
    (Function.Injective c → ∀ i : ι,
      P.derivative.eval (c i) = ∏ j ∈ Finset.univ.erase i, (c i - c j) ∧
      P.derivative.eval (c i) ≠ 0) := by
  classical
  let P : Polynomial ℝ := ∏ i : ι, (Polynomial.X - Polynomial.C (c i))
  let E := P.eval (-2) - P.derivative.eval (-2) + P.derivative.derivative.eval (-2)
  let F := fun y ↦ |P.eval y| + |P.derivative.eval y| +
    |P.derivative.derivative.eval y|
  let Q := fun (T : Finset ι) (y : ℝ) ↦ ∏ i ∈ T, (y - c i)
  let A := fun (T : Finset ι) ↦ ∏ i ∈ T, (2 + c i)
  have hd (T : Finset ι) :
      (∏ i ∈ T, (Polynomial.X - Polynomial.C (c i))).derivative =
        ∑ i ∈ T, ∏ j ∈ T.erase i, (Polynomial.X - Polynomial.C (c j)) := by
    simp only [Polynomial.derivative_prod_finset, Polynomial.derivative_X_sub_C, mul_one]
  have hp1 : P.derivative =
      ∑ i : ι, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (c j)) := hd _
  have hp2 : P.derivative.derivative =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
        ∏ k ∈ (Finset.univ.erase i).erase j, (Polynomial.X - Polynomial.C (c k)) := by
    rw [hp1, Polynomial.derivative_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ hd _)
  have h0 (y : ℝ) : P.eval y = Q Finset.univ y := by
    simp [P, Q, Polynomial.eval_prod]
  have h1 (y : ℝ) : P.derivative.eval y = ∑ i : ι, Q (Finset.univ.erase i) y := by
    rw [hp1]
    simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have h2 (y : ℝ) : P.derivative.derivative.eval y =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, Q ((Finset.univ.erase i).erase j) y := by
    rw [hp2]
    simp [Q, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have ha (T : Finset ι) : 0 < A T :=
    Finset.prod_pos (fun i _ ↦ by linarith [(hc i).1])
  have hq (T : Finset ι) (y : ℝ) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
      |Q T y| ≤ A T := by
    dsimp only [Q]
    rw [Finset.abs_prod]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    intro i hi
    apply abs_le.mpr
    constructor <;> linarith [(hc i).1, hy.1, hy.2]
  have hn (T : Finset ι) : Q T (-2) = (-1 : ℝ) ^ T.card * A T := by
    dsimp [Q, A]
    have heq (i : ι) : (-2 : ℝ) - c i = -(2 + c i) := by ring
    simp_rw [heq]
    exact Finset.prod_neg _
  have he1 : Odd (Fintype.card ι - 1) :=
    Nat.Even.sub_odd (by omega) heven odd_one
  have he2 : Even (Fintype.card ι - 1 - 1) := by
    apply Nat.even_iff.mpr
    have := Nat.even_iff.mp heven
    omega
  have heq1 (i : ι) : Q (Finset.univ.erase i) (-2) = -A (Finset.univ.erase i) := by
    rw [hn]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), he1.neg_one_pow]
  have heq2 (i j : ι) (hj : j ∈ Finset.univ.erase i) :
      Q ((Finset.univ.erase i).erase j) (-2) = A ((Finset.univ.erase i).erase j) := by
    rw [hn]
    simp [Finset.card_erase_of_mem hj,
      Finset.card_erase_of_mem (Finset.mem_univ i), he2.neg_one_pow]
  have ep0 : P.eval (-2) = A Finset.univ := by
    rw [h0, hn]
    simp [heven.neg_one_pow]
  have ep1 : P.derivative.eval (-2) = -∑ i : ι, A (Finset.univ.erase i) := by
    rw [h1]
    simp_rw [heq1]
    exact Finset.sum_neg_distrib _
  have ep2 : P.derivative.derivative.eval (-2) =
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, A ((Finset.univ.erase i).erase j) := by
    rw [h2]
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j hj ↦ heq2 i j hj))
  have hs1 : 0 ≤ ∑ i : ι, A (Finset.univ.erase i) :=
    Finset.sum_nonneg (fun _ _ ↦ (ha _).le)
  have hs2 : 0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      A ((Finset.univ.erase i).erase j) :=
    Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ (ha _).le))
  have hb (y : ℝ) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
      |P.eval y| ≤ |P.eval (-2)| ∧
      |P.derivative.eval y| ≤ |P.derivative.eval (-2)| ∧
      |P.derivative.derivative.eval y| ≤ |P.derivative.derivative.eval (-2)| := by
    refine ⟨?_, ?_, ?_⟩
    · rw [h0 y, ep0, abs_of_pos (ha _)]
      exact hq _ y hy
    · rw [h1 y, ep1, abs_neg, abs_of_nonneg hs1]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun i _ ↦ hq _ y hy))
    · rw [h2 y, ep2, abs_of_nonneg hs2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
      intro i hi
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j hj ↦ hq _ y hy))
  have hef : E = F (-2) := by
    dsimp [E, F]
    rw [ep0, ep1, ep2, abs_of_pos (ha _), abs_neg,
      abs_of_nonneg hs1, abs_of_nonneg hs2]
    ring
  have hEn : 0 ≤ E := by
    rw [hef]
    exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have hF (y : ℝ) (hy : y ∈ Set.Icc (-2 : ℝ) 2) : F y ≤ E := by
    rw [hef]
    exact add_le_add (add_le_add (hb y hy).1 (hb y hy).2.1) (hb y hy).2.2
  have hsup : sSup (F '' Set.Icc (-2 : ℝ) 2) = E := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨-2, by norm_num, hef.symm⟩, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    exact hF y hy
  have hrat : (∀ i : ι, ∃ r : ℚ, (r : ℝ) = c i) → ∃ e : ℚ, (e : ℝ) = E := by
    intro hr
    choose r hr using hr
    let a := fun (T : Finset ι) ↦ ∏ i ∈ T, (2 + r i)
    have hcast (T : Finset ι) : (a T : ℝ) = A T := by
      simp [a, A, hr]
    refine ⟨a Finset.univ + (∑ i : ι, a (Finset.univ.erase i)) +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, a ((Finset.univ.erase i).erase j), ?_⟩
    dsimp [E]
    rw [ep0, ep1, ep2]
    push_cast
    simp only [hcast]
    ring
  have houtside (y : ℝ) (hy : 2 < |y|) : 0 < P.derivative.derivative.eval y := by
    have hpos (i j : ι) (hj : j ∈ Finset.univ.erase i) :
        0 < Q ((Finset.univ.erase i).erase j) y := by
      rcases lt_abs.mp hy with hy | hy
      · exact Finset.prod_pos (fun k _ ↦ by linarith [(hc k).2])
      · have hpar : Even ((Finset.univ.erase i).erase j).card := by
          simpa only [Finset.card_erase_of_mem hj,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] using he2
        have heq : Q ((Finset.univ.erase i).erase j) y =
            (-1 : ℝ) ^ ((Finset.univ.erase i).erase j).card *
              ∏ k ∈ (Finset.univ.erase i).erase j, (c k - y) := by
          dsimp [Q]
          simp_rw [show ∀ k : ι, y - c k = -(c k - y) by intro k; ring]
          exact Finset.prod_neg _
        rw [heq, hpar.neg_one_pow, one_mul]
        exact Finset.prod_pos (fun k _ ↦ by linarith [(hc k).1])
    rw [h2]
    apply Finset.sum_pos
    · intro i hi
      apply Finset.sum_pos (fun j hj ↦ hpos i j hj)
      apply Finset.card_pos.mp
      simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    · apply Finset.card_pos.mp
      simpa only [Finset.card_univ] using (show 0 < Fintype.card ι by omega)
  have hroot : Function.Injective c → ∀ i : ι,
      P.derivative.eval (c i) = ∏ j ∈ Finset.univ.erase i, (c i - c j) ∧
      P.derivative.eval (c i) ≠ 0 := by
    intro hinj i
    have heq : P.derivative.eval (c i) = Q (Finset.univ.erase i) (c i) := by
      rw [h1]
      apply Finset.sum_eq_single i
      · intro j hj hji
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩)
        exact sub_self _
      · simp
    refine ⟨heq, ?_⟩
    rw [heq]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj ↦
      sub_ne_zero.mpr (fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h).symm))
  exact ⟨h1, h2, hb, hef, hEn, hF, hsup, hrat, houtside, hroot⟩

end Hilbert16
