/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Independence.Integration
public import LeanPool.StochasticAnalysisToolkit.PoissonSteinChen

/-!
# Poisson approximation under local dependence

Let `W = ∑ i, X i` be a finite sum of `{0, 1}`-valued random variables with means `p i`, and let
`N i ∋ i` be dependency neighbourhoods such that `X i` is independent of
`∑ j ∉ N i, X j`. With `r = ∑ i, p i > 0`, for every `A ⊆ ℕ`,
`|P(W ∈ A) - Po(r)(A)| ≤ min 1 (1 / r) * (b₁ + b₂)` where
`b₁ = ∑ i, ∑ j ∈ N i, p i p j` and `b₂ = ∑ i, ∑ j ∈ N i \ {i}, E[X i X j]`.

This is the Stein–Chen method (L. H. Y. Chen, *Poisson approximation for dependent trials*,
Ann. Probab. 3 (1975), 534–545, doi:10.1214/aop/1176996359) in the form of R. Arratia,
L. Goldstein and L. Gordon, *Two moments suffice for Poisson approximations: the Chen-Stein
method*, Ann. Probab. 17 (1989), 9–25, doi:10.1214/aop/1176991491, Theorem 1 with `b₃′ = 0`, with
the constant `min 1 (1 / r)` of A. D. Barbour and G. K. Eagleson (1983),
doi:10.2307/1426620. The independence hypothesis used here, that `X i` is independent of the
single variable `∑ j ∉ N i, X j`, is weaker than the usual one (independence from the family
`(X j)_{j ∉ N i}`).

The pool's `PoissonDeclumping.ChenStein.abs_map_sub_poissonMeasure_le` is the bound
`2 b₁ + 2 b₂ + b₃` for events, with the general term `b₃` and without the factor `min 1 (1 / r)`;
here independence from the outside sum makes the corresponding error term vanish, and the
bound includes the sharper factor.

## Main results

* `abs_measureReal_sum_mem_sub_poissonMeasure_le`: the local dependence bound;
* `abs_measureReal_sum_mem_sub_poissonMeasure_le_of_iIndepFun`: for independent Bernoulli
  variables, `|P(W ∈ A) - Po(r)(A)| ≤ min 1 (1 / r) * ∑ i, p i ^ 2` (a Le Cam-type bound, with the
  constant of A. D. Barbour and P. Hall, *On the rate of Poisson convergence*, Math. Proc.
  Cambridge Philos. Soc. 95 (1984), 473–480, doi:10.1017/S0305004100061806).

## Proof

With `g = g_A` the Stein–Chen solution, `P(W ∈ A) - Po(r)(A) = E[r g(W + 1) - W g(W)]
= ∑ i, E[p i g(W + 1) - X i g(W)]`. With `V i = ∑ j ∉ N i, X j`, each summand splits as
`p i E[g(W + 1) - g(V i + 1)] + E[X i (g(V i + 1) - g(W))]
+ (p i E g(V i + 1) - E[X i g(V i + 1)])`.
The last term vanishes by independence, and the increment bound
`|g(a) - g(b)| ≤ min 1 (1 / r) |a - b|` on `{1, 2, …}` bounds the first two by
`min 1 (1 / r) p i ∑ j ∈ N i, p j` and `min 1 (1 / r) ∑ j ∈ N i \ {i}, E[X i X j]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
open PoissonDeclumping.ChenStein (steinSolution steinSolution_equation)

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Any function of finitely many `{0, 1}`-valued measurable random variables is integrable. -/
private lemma integrable_comp_of_le_one [Finite ι] {X : ι → Ω → ℕ} (hXm : ∀ i, Measurable (X i))
    (hX1 : ∀ i ω, X i ω ≤ 1) (φ : (ι → ℕ) → ℝ) :
    Integrable (fun ω ↦ φ (fun i ↦ X i ω)) P := by
  classical
  have := Fintype.ofFinite ι
  refine Integrable.of_bound
    ((measurable_of_countable φ).comp (measurable_pi_iff.2 hXm)).aestronglyMeasurable
    (∑ v ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range 2), |φ v|) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine Finset.single_le_sum (f := fun v ↦ |φ v|) (fun v _ ↦ abs_nonneg _) ?_
  exact Fintype.mem_piFinset.2 fun i ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (hX1 i ω))

variable [Fintype ι] [DecidableEq ι]

/-- The contribution of one index `i` in the Stein–Chen argument under local dependence. -/
private lemma abs_integral_term_le {X : ι → Ω → ℕ} (hXm : ∀ i, Measurable (X i))
    (hX1 : ∀ i ω, X i ω ≤ 1) {N : ι → Finset ι} (hN : ∀ i, i ∈ N i)
    (hind : ∀ i, IndepFun (X i) (∑ j ∈ (N i)ᶜ, X j) P) {r : ℝ≥0} (hr : 0 < r) (A : Set ℕ)
    (i : ι) :
    |∫ ω, ((∫ ω, (X i ω : ℝ) ∂P) * steinSolution r A (∑ j, X j ω + 1) -
        X i ω * steinSolution r A (∑ j, X j ω)) ∂P| ≤
      min 1 (1 / (r : ℝ)) * ((∫ ω, (X i ω : ℝ) ∂P) * ∑ j ∈ N i, ∫ ω, (X j ω : ℝ) ∂P +
        ∑ j ∈ (N i).erase i, ∫ ω, (X i ω * X j ω : ℝ) ∂P) := by
  set g := steinSolution r A
  set ε := min 1 (1 / (r : ℝ))
  set p := ∫ ω, (X i ω : ℝ) ∂P
  have hε : 0 ≤ ε := le_min zero_le_one (by positivity)
  have hp : 0 ≤ p := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hint := integrable_comp_of_le_one (P := P) hXm hX1
  -- the decomposition `W = V + X i + ∑ j ∈ N i \ {i}, X j`
  have hW : ∀ ω, ∑ j, X j ω =
      ∑ j ∈ (N i)ᶜ, X j ω + (X i ω + ∑ j ∈ (N i).erase i, X j ω) := by
    intro ω
    rw [← Finset.sum_compl_add_sum (N i), Finset.add_sum_erase (N i) (fun j ↦ X j ω) (hN i)]
  have hV : ∀ ω, (∑ j ∈ (N i)ᶜ, X j) ω = ∑ j ∈ (N i)ᶜ, X j ω := fun ω ↦ Finset.sum_apply _ _ _
  -- the three terms
  set t₁ : Ω → ℝ := fun ω ↦ p * (g (∑ j, X j ω + 1) - g (∑ j ∈ (N i)ᶜ, X j ω + 1))
  set t₂ : Ω → ℝ := fun ω ↦ X i ω * (g (∑ j ∈ (N i)ᶜ, X j ω + 1) - g (∑ j, X j ω))
  set t₃ : Ω → ℝ := fun ω ↦ p * g (∑ j ∈ (N i)ᶜ, X j ω + 1) -
    X i ω * g (∑ j ∈ (N i)ᶜ, X j ω + 1)
  have ht₁ : Integrable t₁ P := hint fun v ↦ p * (g (∑ j, v j + 1) - g (∑ j ∈ (N i)ᶜ, v j + 1))
  have ht₂ : Integrable t₂ P :=
    hint fun v ↦ v i * (g (∑ j ∈ (N i)ᶜ, v j + 1) - g (∑ j, v j))
  have ht₃ : Integrable t₃ P :=
    hint fun v ↦ p * g (∑ j ∈ (N i)ᶜ, v j + 1) - v i * g (∑ j ∈ (N i)ᶜ, v j + 1)
  have hsplit : (fun ω ↦ p * g (∑ j, X j ω + 1) - X i ω * g (∑ j, X j ω)) =
      fun ω ↦ t₁ ω + t₂ ω + t₃ ω := by
    ext ω
    simp only [t₁, t₂, t₃]
    ring
  -- the third term vanishes by independence
  have h₃ : ∫ ω, t₃ ω ∂P = 0 := by
    have hindep := (hind i).comp (φ := fun k : ℕ ↦ (k : ℝ))
      (ψ := fun k : ℕ ↦ g (k + 1)) (measurable_of_countable _) (measurable_of_countable _)
    have hmul := hindep.integral_mul_eq_mul_integral
      ((measurable_of_countable _).comp (hXm i)).aestronglyMeasurable
      ((measurable_of_countable _).comp (by
        have := Finset.measurable_sum (N i)ᶜ fun j _ ↦ hXm j
        rwa [← Finset.sum_fn] at this)).aestronglyMeasurable
    simp only [Function.comp_def, Pi.mul_def, hV] at hmul
    simp only [t₃]
    rw [integral_sub (hint fun v ↦ p * g (∑ j ∈ (N i)ᶜ, v j + 1))
      (hint fun v ↦ v i * g (∑ j ∈ (N i)ᶜ, v j + 1)), integral_const_mul, hmul, sub_self]
  -- the first term
  have h₁ : |∫ ω, t₁ ω ∂P| ≤ ε * (p * ∑ j ∈ N i, ∫ ω, (X j ω : ℝ) ∂P) := by
    have hb : Integrable (fun ω ↦ ε * (p * ∑ j ∈ N i, (X j ω : ℝ))) P :=
      hint fun v ↦ ε * (p * ∑ j ∈ N i, (v j : ℝ))
    have := norm_integral_le_of_norm_le (f := t₁) hb (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_eq_abs] at this
      refine this.trans_eq ?_
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦
        hint fun v ↦ (v j : ℝ)]
    · simp only [t₁, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
      have h := abs_steinSolution_sub_le A hr (a := ∑ j, X j ω + 1)
        (b := ∑ j ∈ (N i)ᶜ, X j ω + 1) (by omega) (by omega)
      have hU : ((∑ j, X j ω + 1 : ℕ) : ℝ) - ((∑ j ∈ (N i)ᶜ, X j ω + 1 : ℕ) : ℝ) =
          ∑ j ∈ N i, (X j ω : ℝ) := by
        rw [← Finset.sum_compl_add_sum (N i)]
        push_cast
        ring
      rw [hU, abs_of_nonneg (a := ∑ j ∈ N i, (X j ω : ℝ))
        (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)] at h
      calc p * |g (∑ j, X j ω + 1) - g (∑ j ∈ (N i)ᶜ, X j ω + 1)|
          ≤ p * (ε * ∑ j ∈ N i, (X j ω : ℝ)) := by gcongr
        _ = ε * (p * ∑ j ∈ N i, (X j ω : ℝ)) := by ring
  -- the second term
  have h₂ : |∫ ω, t₂ ω ∂P| ≤ ε * ∑ j ∈ (N i).erase i, ∫ ω, (X i ω * X j ω : ℝ) ∂P := by
    have hb : Integrable (fun ω ↦ ε * ∑ j ∈ (N i).erase i, (X i ω * X j ω : ℝ)) P :=
      hint fun v ↦ ε * ∑ j ∈ (N i).erase i, (v i * v j : ℝ)
    have := norm_integral_le_of_norm_le (f := t₂) hb (ae_of_all _ fun ω ↦ ?_)
    · rw [Real.norm_eq_abs] at this
      refine this.trans_eq ?_
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
        hint fun v ↦ (v i * v j : ℝ)]
    · simp only [t₂, Real.norm_eq_abs, abs_mul]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hX1 i ω) with h0 | h1
      · simp only [h0, Nat.cast_zero, abs_zero, zero_mul]
        exact mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ by positivity)
      · have h := abs_steinSolution_sub_le A hr (a := ∑ j ∈ (N i)ᶜ, X j ω + 1)
          (b := ∑ j, X j ω) (by omega) (by rw [hW ω, h1]; omega)
        have hU : ((∑ j ∈ (N i)ᶜ, X j ω + 1 : ℕ) : ℝ) - ((∑ j, X j ω : ℕ) : ℝ) =
            -∑ j ∈ (N i).erase i, (X j ω : ℝ) := by
          rw [hW ω, h1]
          push_cast
          ring
        rw [hU, abs_neg, abs_of_nonneg (a := ∑ j ∈ (N i).erase i, (X j ω : ℝ))
          (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _)] at h
        simp only [h1, Nat.cast_one, abs_one, one_mul]
        exact h
  -- conclusion
  rw [show (fun ω ↦ p * g (∑ j, X j ω + 1) - X i ω * g (∑ j, X j ω)) =
      fun ω ↦ t₁ ω + t₂ ω + t₃ ω from hsplit,
    integral_add (f := fun ω ↦ t₁ ω + t₂ ω) (ht₁.add ht₂) ht₃,
    integral_add ht₁ ht₂, h₃, add_zero, mul_add]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- **Poisson approximation under local dependence** (Chen 1975; Arratia–Goldstein–Gordon 1989,
Theorem 1 with `b₃′ = 0`, with the Barbour–Eagleson constant `min 1 (1 / r)`). Let `X i` be
`{0, 1}`-valued random variables, `N i ∋ i` such that `X i` is independent of
`∑ j ∉ N i, X j`, and `r = ∑ i, E[X i] > 0`. Then for every `A ⊆ ℕ`,
`|P(∑ i, X i ∈ A) - Po(r)(A)| ≤ min 1 (1 / r) * (b₁ + b₂)`. -/
theorem abs_measureReal_sum_mem_sub_poissonMeasure_le {X : ι → Ω → ℕ}
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i ω, X i ω ≤ 1) {N : ι → Finset ι}
    (hN : ∀ i, i ∈ N i) (hind : ∀ i, IndepFun (X i) (∑ j ∈ (N i)ᶜ, X j) P) {r : ℝ≥0}
    (hr : 0 < r) (hrX : (r : ℝ) = ∑ i, ∫ ω, (X i ω : ℝ) ∂P) (A : Set ℕ) :
    |P.real {ω | ∑ i, X i ω ∈ A} - Po(r).real A| ≤
      min 1 (1 / (r : ℝ)) *
        (∑ i, ∑ j ∈ N i, (∫ ω, (X i ω : ℝ) ∂P) * ∫ ω, (X j ω : ℝ) ∂P +
          ∑ i, ∑ j ∈ (N i).erase i, ∫ ω, (X i ω * X j ω : ℝ) ∂P) := by
  set g := steinSolution r A
  have hint := integrable_comp_of_le_one (P := P) hXm hX1
  have hW : Measurable fun ω ↦ ∑ i, X i ω := Finset.measurable_sum _ fun i _ ↦ hXm i
  -- `P(W ∈ A) - Po(r)(A) = E[1_A(W) - Po(r)(A)]`
  have h1 : P.real {ω | ∑ i, X i ω ∈ A} - Po(r).real A =
      ∫ ω, (A.indicator 1 (∑ i, X i ω) - Po(r).real A) ∂P := by
    change P.real ((fun ω ↦ ∑ i, X i ω) ⁻¹' A) - _ = _
    rw [integral_sub (hint fun v ↦ A.indicator 1 (∑ i, v i)) (integrable_const _),
      integral_const, probReal_univ, one_smul,
      ← integral_indicator_one (hW (MeasurableSet.of_discrete (s := A)))]
    congr 1
  -- the Stein–Chen equation along `W`
  have hstein : ∀ ω, A.indicator 1 (∑ i, X i ω) - Po(r).real A =
      ∑ i, ((∫ ω, (X i ω : ℝ) ∂P) * g (∑ j, X j ω + 1) - X i ω * g (∑ j, X j ω)) := by
    intro ω
    rw [← steinSolution_equation hr A (∑ i, X i ω), hrX, Finset.sum_sub_distrib, Nat.cast_sum,
      Finset.sum_mul, Finset.sum_mul]
  simp_rw [h1, hstein]
  rw [integral_finsetSum _ fun i _ ↦
    hint fun v ↦ (∫ ω, (X i ω : ℝ) ∂P) * g (∑ j, v j + 1) - v i * g (∑ j, v j)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (abs_integral_term_le hXm hX1 hN hind hr A i).trans_eq ?_
  rw [Finset.mul_sum]

omit [DecidableEq ι] in
/-- **Poisson approximation for independent Bernoulli variables** (Le Cam's inequality, with
the bound of Barbour and Hall 1984 relaxed to `min 1 (1 / r)`): if the `X i` are independent and
`{0, 1}`-valued with `r = ∑ i, E[X i] > 0`, then
`|P(∑ i, X i ∈ A) - Po(r)(A)| ≤ min 1 (1 / r) * ∑ i, E[X i] ^ 2` for every `A ⊆ ℕ`. -/
theorem abs_measureReal_sum_mem_sub_poissonMeasure_le_of_iIndepFun {X : ι → Ω → ℕ}
    (hXm : ∀ i, Measurable (X i)) (hX1 : ∀ i ω, X i ω ≤ 1) (hind : iIndepFun X P) {r : ℝ≥0}
    (hr : 0 < r) (hrX : (r : ℝ) = ∑ i, ∫ ω, (X i ω : ℝ) ∂P) (A : Set ℕ) :
    |P.real {ω | ∑ i, X i ω ∈ A} - Po(r).real A| ≤
      min 1 (1 / (r : ℝ)) * ∑ i, (∫ ω, (X i ω : ℝ) ∂P) ^ 2 := by
  classical
  have h := abs_measureReal_sum_mem_sub_poissonMeasure_le hXm hX1 (N := fun i ↦ {i})
    (fun i ↦ Finset.mem_singleton_self i)
    (fun i ↦ (hind.indepFun_finsetSum_of_notMem hXm (by simp)).symm) hr hrX A
  simpa [sq] using h

end ProbabilityTheory
