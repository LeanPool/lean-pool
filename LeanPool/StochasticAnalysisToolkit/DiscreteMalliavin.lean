/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Abel

/-!
# Discrete Malliavin calculus on a finite product of finite probability spaces

The discrete Malliavin calculus of functionals of finitely many independent random variables,
in the elementary setting where every coordinate takes finitely many values.

Let `ι` be a finite index set and, for `i : ι`, let `p i : Ω i → ℝ` be a probability vector on a
finite type `Ω i`. The product law on `∀ i, Ω i` has weight `weight p x = ∏ i, p i (x i)`.
All conditional expectations are explicit averages:

* `condOut p I F x = ∑ y, weight p y * F (I.piecewise y x)` is the conditional expectation of `F`
  given the coordinates outside `I` (it integrates out the coordinates in `I`);
* `grad p a = id - condOut p {a}` is the discrete gradient `D_a F = F - E[F | X_b, b ≠ a]`;
* `divergence p U = ∑ a, D_a U_a` is its adjoint;
* `numberOp p = - ∑ a, grad p a` is the number (Ornstein–Uhlenbeck) operator `L = -δ D`;
* `hoeffding p S` is the Hoeffding (ANOVA, or chaos) projection on the functionals that depend
  exactly on the coordinates of `S`, and `chaos p n` is the sum of those with `|S| = n`.

The Hoeffding decomposition and the spectral theory of `L` are in
`LeanPool.StochasticAnalysisToolkit.DiscreteMalliavinChaos`.

## Main results

* `Finset.sum_powerset_sum_powerset_neg_one_pow`: Möbius inversion on the Boolean lattice.
* `ProbabilityTheory.DiscreteMalliavin.condOut_condOut`: `E_I ∘ E_J = E_{I ∪ J}`; hence
  `grad_idem` (`D_a D_a = D_a`) and `grad_comm` (`D_a D_b = D_b D_a`).
* `ProbabilityTheory.DiscreteMalliavin.expect_mul_condOut`: self-adjointness of `E_I`.
* `ProbabilityTheory.DiscreteMalliavin.integration_by_parts`:
  `∑ a, E[D_a F * U_a] = E[F * δ U]`.
* `ProbabilityTheory.DiscreteMalliavin.neg_expect_mul_numberOp`: the Dirichlet form
  `-E[F * L G] = ∑ a, E[D_a F * D_a G]`.

## References

* L. Decreusefond and H. Halconruy, *Malliavin and Dirichlet structures for independent random
  variables*, Stochastic Process. Appl. 129 (2019) 2611–2653, doi:10.1016/j.spa.2018.07.019.
* W. Hoeffding, *A class of statistics with asymptotically normal distribution*,
  Ann. Math. Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
-/

@[expose] public section

open Finset

namespace Finset

/-! ### Möbius inversion on the Boolean lattice -/

/-- Möbius inversion on the Boolean lattice of the subsets of a finite set:
`∑_{S ⊆ U} ∑_{T ⊆ S} (-1)^{|S \ T|} f(T) = f(U)`. -/
theorem sum_powerset_sum_powerset_neg_one_pow {α R M : Type*} [DecidableEq α] [Ring R]
    [AddCommGroup M] [Module R M] (U : Finset α) (f : Finset α → M) :
    ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, (-1 : R) ^ #(S \ T) • f T = f U := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a U ha ih =>
    rw [sum_powerset_insert ha]
    have key : ∀ S ∈ U.powerset, ∑ T ∈ (insert a S).powerset, (-1 : R) ^ #(insert a S \ T) • f T
        = -(∑ T ∈ S.powerset, (-1 : R) ^ #(S \ T) • f T)
          + ∑ T ∈ S.powerset, (-1 : R) ^ #(S \ T) • f (insert a T) := by
      intro S hS
      have haS : a ∉ S := fun h => ha (mem_powerset.1 hS h)
      rw [sum_powerset_insert haS, ← sum_neg_distrib]
      congr 1
      · refine sum_congr rfl fun T hT => ?_
        have haT : a ∉ S \ T := fun h => haS (mem_sdiff.1 h).1
        rw [insert_sdiff_of_notMem _ (fun h => haS (mem_powerset.1 hT h)),
          card_insert_of_notMem haT, pow_succ, mul_neg_one, neg_smul]
      · refine sum_congr rfl fun T _ => ?_
        rw [insert_sdiff_insert, sdiff_insert_of_notMem haS]
    rw [sum_congr rfl key, sum_add_distrib, sum_neg_distrib, ih, ih]
    abel

end Finset

namespace ProbabilityTheory.DiscreteMalliavin

/-! ### The product law and the averaging operators -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]

/-- `p` is a family of probability vectors: nonnegative weights summing to one. -/
structure IsProbWeights (p : ∀ i, Ω i → ℝ) : Prop where
  nonneg : ∀ i y, 0 ≤ p i y
  sum_eq_one : ∀ i, ∑ y, p i y = 1

variable (p : ∀ i, Ω i → ℝ)

/-- Weight of a configuration under the product law. -/
def weight (x : ∀ i, Ω i) : ℝ := ∏ i, p i (x i)

/-- Expectation under the product law. -/
def expect (F : (∀ i, Ω i) → ℝ) : ℝ := ∑ x, weight p x * F x

/-- Variance under the product law. -/
def variance (F : (∀ i, Ω i) → ℝ) : ℝ := expect p fun x => (F x - expect p F) ^ 2

/-- Conditional expectation given the coordinates outside `I`: the coordinates in `I` are
integrated out against the product law. -/
def condOut (I : Finset ι) : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) where
  toFun F x := ∑ y, weight p y * F (I.piecewise y x)
  map_add' F G := by ext; simp [mul_add, sum_add_distrib]
  map_smul' c F := by ext; simp [mul_sum, mul_left_comm]

theorem condOut_apply (I : Finset ι) (F : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    condOut p I F x = ∑ y, weight p y * F (I.piecewise y x) := rfl

/-- The discrete gradient `D_a F = F - E[F | X_b, b ≠ a]`. -/
def grad (a : ι) : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) := LinearMap.id - condOut p {a}

/-- The divergence `δ U = ∑ a, D_a U_a` of a process `U : ι → functional`. -/
def divergence (U : ι → (∀ i, Ω i) → ℝ) : (∀ i, Ω i) → ℝ := ∑ a, grad p a (U a)

/-- The number operator (generator of the Glauber dynamics) `L = -δ D = -∑ a, D_a`. -/
def numberOp : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) := -∑ a, grad p a

/-- The Hoeffding projection on the functionals depending exactly on the coordinates of `S`:
`π_S = ∑_{T ⊆ S} (-1)^{|S \ T|} E[· | X_T]`. -/
def hoeffding (S : Finset ι) : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) :=
  ∑ T ∈ S.powerset, ((-1 : ℝ) ^ #(S \ T)) • condOut p Tᶜ

/-- The `n`-th chaos projection `π_n = ∑_{|S| = n} π_S`. -/
def chaos (n : ℕ) : ((∀ i, Ω i) → ℝ) →ₗ[ℝ] ((∀ i, Ω i) → ℝ) :=
  ∑ S with #S = n, hoeffding p S

variable {p}

theorem sum_weight (hp : IsProbWeights p) : ∑ x, weight p x = 1 := by
  simp [weight, ← Fintype.prod_sum, hp.sum_eq_one]

omit [DecidableEq ι] in
theorem weight_nonneg (hp : IsProbWeights p) (x : ∀ i, Ω i) : 0 ≤ weight p x :=
  prod_nonneg fun i _ => hp.nonneg i (x i)

theorem expect_add (F G : (∀ i, Ω i) → ℝ) : expect p (F + G) = expect p F + expect p G := by
  simp [expect, mul_add, sum_add_distrib]

theorem expect_sub (F G : (∀ i, Ω i) → ℝ) : expect p (F - G) = expect p F - expect p G := by
  simp [expect, mul_sub, sum_sub_distrib]

theorem expect_smul (c : ℝ) (F : (∀ i, Ω i) → ℝ) : expect p (c • F) = c * expect p F := by
  simp [expect, mul_sum, mul_left_comm]

theorem expect_sum {κ : Type*} (s : Finset κ) (F : κ → (∀ i, Ω i) → ℝ) :
    expect p (∑ k ∈ s, F k) = ∑ k ∈ s, expect p (F k) := by
  simpa only [expect, Finset.sum_apply, mul_sum] using sum_comm

theorem expect_const (hp : IsProbWeights p) (c : ℝ) : expect p (fun _ => c) = c := by
  simp [expect, ← sum_mul, sum_weight hp]

theorem expect_sq_nonneg (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    0 ≤ expect p (F * F) :=
  sum_nonneg fun x _ => mul_nonneg (weight_nonneg hp x) (mul_self_nonneg (F x))

/-- Swapping the coordinates in `J` between two independent copies preserves the product law. -/
theorem sum_sum_weight_swap (J : Finset ι) (G : (∀ i, Ω i) → (∀ i, Ω i) → ℝ) :
    ∑ y, ∑ y', weight p y * weight p y' * G y y' =
      ∑ y, ∑ y', weight p y * weight p y' * G (J.piecewise y' y) (J.piecewise y y') := by
  have hinv (a b : ∀ i, Ω i) : J.piecewise (J.piecewise a b) (J.piecewise b a) = a := by
    ext i; by_cases h : i ∈ J <;> simp [h]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Function.Involutive.toPerm
    (fun q => (J.piecewise q.2 q.1, J.piecewise q.1 q.2)) fun q => by simp [hinv]) _ _ fun q => ?_
  simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, hinv, weight, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [h, mul_comm]

/-- `E_I ∘ E_J = E_{I ∪ J}`. -/
theorem condOut_condOut (hp : IsProbWeights p) (I J : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    condOut p I (condOut p J F) = condOut p (I ∪ J) F := by
  funext x
  simp only [condOut_apply, mul_sum, ← mul_assoc]
  rw [sum_sum_weight_swap J]
  have h (y y' : ∀ i, Ω i) : J.piecewise (J.piecewise y y') (I.piecewise (J.piecewise y' y) x)
      = (I ∪ J).piecewise y x := by
    ext i; by_cases hJ : i ∈ J <;> by_cases hI : i ∈ I <;> simp [hJ, hI]
  simp only [h, mul_right_comm _ _ (F _), mul_assoc, ← mul_sum, sum_weight hp, mul_one]

/-- The conditional expectations commute. -/
theorem condOut_comm (hp : IsProbWeights p) (I J : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    condOut p I (condOut p J F) = condOut p J (condOut p I F) := by
  rw [condOut_condOut hp, condOut_condOut hp, union_comm]

theorem condOut_empty (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) : condOut p ∅ F = F := by
  ext; simp [condOut_apply, ← sum_mul, sum_weight hp]

theorem condOut_univ (F : (∀ i, Ω i) → ℝ) : condOut p univ F = fun _ => expect p F := by
  ext; simp [condOut_apply, expect]

theorem condOut_const (hp : IsProbWeights p) (I : Finset ι) (c : ℝ) :
    condOut p I (fun _ => c) = fun _ => c := by
  ext; simp [condOut_apply, ← sum_mul, sum_weight hp]

theorem condOut_idem (hp : IsProbWeights p) (I : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    condOut p I (condOut p I F) = condOut p I F := by
  rw [condOut_condOut hp, union_self]

/-- With a single coordinate, `E_{{a}}` is the average over the `a`-th coordinate:
`E[F | X_b, b ≠ a](x) = ∑ y, p a y * F (x with x_a := y)`. -/
theorem condOut_singleton (hp : IsProbWeights p) (a : ι) (F : (∀ i, Ω i) → ℝ)
    (x : ∀ i, Ω i) : condOut p {a} F x = ∑ y, p a y * F (Function.update x a y) := by
  let e := Equiv.piSplitAt a Ω
  rw [condOut_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hpw (t : Ω a) (r : ∀ j : { j // j ≠ a }, Ω j) :
      ({a} : Finset ι).piecewise (e.symm (t, r)) x = Function.update x a t := by
    ext j; rcases eq_or_ne j a with rfl | h <;> simp [e, *]
  have hw (t : Ω a) (r : ∀ j : { j // j ≠ a }, Ω j) :
      weight p (e.symm (t, r)) = p a t * ∏ j : { j // j ≠ a }, p j (r j) := by
    rw [weight, Fintype.prod_eq_mul_prod_subtype_ne _ a]
    exact congr_arg₂ _ (by simp [e]) (Fintype.prod_congr _ _ fun j => by simp [e, j.property])
  simp [hpw, hw, mul_right_comm (p a _), ← mul_sum, ← Fintype.prod_sum, hp.sum_eq_one]

/-- Self-adjointness of the conditional expectation `E_I` in `L²` of the product law. -/
theorem expect_mul_condOut (I : Finset ι) (F G : (∀ i, Ω i) → ℝ) :
    expect p (F * condOut p I G) = expect p (condOut p I F * G) := by
  simp only [expect, Pi.mul_apply, condOut_apply, mul_sum, sum_mul]
  have h1 : ∀ x y : ∀ i, Ω i, weight p x * (F x * (weight p y * G (I.piecewise y x))) =
      weight p x * weight p y * (F x * G (I.piecewise y x)) := fun _ _ => by ring
  have h2 : ∀ x y : ∀ i, Ω i, weight p x * (weight p y * F (I.piecewise y x) * G x) =
      weight p x * weight p y * (F (I.piecewise y x) * G x) := fun _ _ => by ring
  simp only [h1, h2]
  rw [sum_sum_weight_swap I]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show I.piecewise (I.piecewise x y) (I.piecewise y x) = x by
    ext i; by_cases h : i ∈ I <;> simp [h]]

theorem expect_condOut (hp : IsProbWeights p) (I : Finset ι) (F : (∀ i, Ω i) → ℝ) :
    expect p (condOut p I F) = expect p F := by
  simpa [expect, condOut_const hp] using expect_mul_condOut (p := p) I (fun _ => 1) F

theorem expect_neg (F : (∀ i, Ω i) → ℝ) : expect p (-F) = -expect p F := by
  simp [expect, sum_neg_distrib]

/-! ### The gradient, the divergence and the number operator -/

theorem grad_apply (a : ι) (F : (∀ i, Ω i) → ℝ) : grad p a F = F - condOut p {a} F := rfl

theorem condOut_grad (hp : IsProbWeights p) (a : ι) (F : (∀ i, Ω i) → ℝ) :
    condOut p {a} (grad p a F) = 0 := by
  rw [grad_apply, map_sub, condOut_idem hp, sub_self]

/-- `D_a D_a = D_a`: the gradient is idempotent. -/
theorem grad_idem (hp : IsProbWeights p) (a : ι) (F : (∀ i, Ω i) → ℝ) :
    grad p a (grad p a F) = grad p a F := by
  rw [grad_apply (F := grad p a F), condOut_grad hp, sub_zero]

theorem condOut_grad_comm (hp : IsProbWeights p) (I : Finset ι) (a : ι)
    (F : (∀ i, Ω i) → ℝ) : condOut p I (grad p a F) = grad p a (condOut p I F) := by
  simp only [grad_apply, map_sub, condOut_comm hp I {a}]

/-- `D_a D_b = D_b D_a`: the gradients commute. -/
theorem grad_comm (hp : IsProbWeights p) (a b : ι) (F : (∀ i, Ω i) → ℝ) :
    grad p a (grad p b F) = grad p b (grad p a F) := by
  simp only [grad_apply, map_sub, condOut_comm hp {a} {b}]
  abel

/-- `D_a` is self-adjoint. -/
theorem expect_mul_grad (a : ι) (F G : (∀ i, Ω i) → ℝ) :
    expect p (F * grad p a G) = expect p (grad p a F * G) := by
  simp only [grad_apply, mul_sub, sub_mul, expect_sub, expect_mul_condOut]

theorem expect_grad_mul_grad (hp : IsProbWeights p) (a : ι) (F G : (∀ i, Ω i) → ℝ) :
    expect p (grad p a F * grad p a G) = expect p (F * grad p a G) := by
  rw [← expect_mul_grad, grad_idem hp]

/-- **Integration by parts**:
`⟨D F, U⟩ = ∑ a, E[D_a F * U_a] = E[F * δ U]`. -/
theorem integration_by_parts (F : (∀ i, Ω i) → ℝ) (U : ι → (∀ i, Ω i) → ℝ) :
    ∑ a, expect p (grad p a F * U a) = expect p (F * divergence p U) := by
  simp only [divergence, mul_sum, expect_sum, expect_mul_grad]

theorem numberOp_apply (F : (∀ i, Ω i) → ℝ) : numberOp p F = -∑ a, grad p a F := by
  simp [numberOp]

/-- `L = -δ D`, which uses `D_a D_a = D_a`. -/
theorem numberOp_eq_neg_divergence_grad (hp : IsProbWeights p) (F : (∀ i, Ω i) → ℝ) :
    numberOp p F = -divergence p (fun a => grad p a F) := by
  simp [numberOp_apply, divergence, grad_idem hp]

/-- The Dirichlet form: `-E[F * L G] = ∑ a, E[D_a F * D_a G]` (integration by parts II). -/
theorem neg_expect_mul_numberOp (hp : IsProbWeights p) (F G : (∀ i, Ω i) → ℝ) :
    -expect p (F * numberOp p G) = ∑ a, expect p (grad p a F * grad p a G) := by
  simp only [numberOp_apply, mul_neg, expect_neg, neg_neg, mul_sum, expect_sum,
    expect_grad_mul_grad hp]

end ProbabilityTheory.DiscreteMalliavin
