/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# The Harris inequality for product Bernoulli measures

Let `ι` be a finite set and `p : ι → [0, 1]`. The product Bernoulli measure on the subsets of `ι`
gives `s ⊆ ι` the weight `w_p(s) = ∏_{i ∈ s} p_i ∏_{i ∉ s} (1 - p_i)` (`bernoulliSetWeight`): each
`i` is in the random set independently with probability `p_i`. The **Harris inequality** says that
two increasing, or two decreasing, functions of the random set are positively correlated.

## Main results

* `bernoulliSetWeight_mul`: `w_p(s) w_p(t) = w_p(s ∩ t) w_p(s ∪ t)` (the weight is log-modular);
* `sum_bernoulliSetWeight`: the weights sum to `1`;
* `harris_monotone_bernoulli`, `harris_antitone_bernoulli`: `E[f] E[g] ≤ E[f g]` for nonnegative
  `f`, `g` that are both increasing or both decreasing;
* `prod_le_harris_antitone_bernoulli`: `∏_k E[f_k] ≤ E[∏_k f_k]` for a finite family of
  nonnegative decreasing functions;
* `prod_le_prob_forall_antitone_bernoulli`: for decreasing events, `∏_k P(A_k) ≤ P(⋂_k A_k)`.

## Implementation notes

The two-function inequality is Mathlib's FKG inequality `fkg` on the lattice `Finset ι` (for the
increasing case) and on its order dual (for the decreasing case); its hypothesis on the weight is
`bernoulliSetWeight_mul`. The file only specialises `fkg` to product Bernoulli weights and
iterates it to finite families.

## References

* T. E. Harris, *A lower bound for the critical probability in a certain percolation process*,
  Proc. Cambridge Philos. Soc. 56 (1960), 13–20, doi:10.1017/S0305004100034241.
* C. M. Fortuin, P. W. Kasteleyn, J. Ginibre, *Correlation inequalities on some partially
  ordered sets*, Comm. Math. Phys. 22 (1971), 89–103, doi:10.1007/BF01651330.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product Bernoulli weight `w_p(s) = ∏_{i ∈ s} p_i ∏_{i ∉ s} (1 - p_i)` of `s ⊆ ι`. -/
def bernoulliSetWeight (p : ι → ℝ) (s : Finset ι) : ℝ := ∏ i, if i ∈ s then p i else 1 - p i

theorem bernoulliSetWeight_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (s : Finset ι) :
    0 ≤ bernoulliSetWeight p s :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [hp i]

/-- The product Bernoulli weight is log-modular: `w_p(s) w_p(t) = w_p(s ∩ t) w_p(s ∪ t)`. -/
theorem bernoulliSetWeight_mul (p : ι → ℝ) (s t : Finset ι) :
    bernoulliSetWeight p s * bernoulliSetWeight p t =
      bernoulliSetWeight p (s ∩ t) * bernoulliSetWeight p (s ∪ t) := by
  simp only [bernoulliSetWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, mul_comm]

/-- The product Bernoulli weights sum to `1`. -/
theorem sum_bernoulliSetWeight (p : ι → ℝ) : ∑ s, bernoulliSetWeight p s = 1 := by
  have h := Fintype.prod_add p (fun i => 1 - p i)
  simp only [add_sub_cancel, prod_const_one] at h
  rw [h]
  refine sum_congr rfl fun s _ => ?_
  rw [bernoulliSetWeight, prod_ite]
  congr 1 <;> refine prod_congr ?_ fun _ _ => rfl <;> ext i <;> simp

variable {p : ι → ℝ}

/-- **Harris inequality**, increasing case: for nonnegative increasing functions `f`, `g` of the
product Bernoulli random set, `E[f] E[g] ≤ E[f g]`. -/
theorem harris_monotone_bernoulli (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f g : Finset ι → ℝ} (hf₀ : 0 ≤ f)
    (hg₀ : 0 ≤ g) (hf : Monotone f) (hg : Monotone g) :
    (∑ s, bernoulliSetWeight p s * f s) * ∑ s, bernoulliSetWeight p s * g s ≤
      ∑ s, bernoulliSetWeight p s * (f s * g s) := by
  have h := fkg f g (bernoulliSetWeight p) (fun s => bernoulliSetWeight_nonneg hp s) hf₀ hg₀ hf hg
    fun a b => (bernoulliSetWeight_mul p a b).le
  rwa [sum_bernoulliSetWeight, one_mul] at h

/-- **Harris inequality**, decreasing case: for nonnegative decreasing functions `f`, `g` of the
product Bernoulli random set, `E[f] E[g] ≤ E[f g]`. -/
theorem harris_antitone_bernoulli (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {f g : Finset ι → ℝ} (hf₀ : 0 ≤ f)
    (hg₀ : 0 ≤ g) (hf : Antitone f) (hg : Antitone g) :
    (∑ s, bernoulliSetWeight p s * f s) * ∑ s, bernoulliSetWeight p s * g s ≤
      ∑ s, bernoulliSetWeight p s * (f s * g s) := by
  have h := fkg (α := (Finset ι)ᵒᵈ) (fun s => f (OrderDual.ofDual s))
    (fun s => g (OrderDual.ofDual s)) (fun s => bernoulliSetWeight p (OrderDual.ofDual s))
    (fun s => bernoulliSetWeight_nonneg hp _) (fun s => hf₀ _) (fun s => hg₀ _)
    (fun _ _ h => hf h) (fun _ _ h => hg h)
    fun a b => by
      refine le_of_eq ?_
      change _ = bernoulliSetWeight p (OrderDual.ofDual a ∪ OrderDual.ofDual b) *
        bernoulliSetWeight p (OrderDual.ofDual a ∩ OrderDual.ofDual b)
      rw [bernoulliSetWeight_mul, mul_comm]
  have h1 : ∑ s : (Finset ι)ᵒᵈ, bernoulliSetWeight p (OrderDual.ofDual s) = 1 :=
    sum_bernoulliSetWeight p
  rw [h1, one_mul] at h
  exact h

/-- **Harris inequality** for finitely many nonnegative decreasing functions:
`∏_k E[f_k] ≤ E[∏_k f_k]`. -/
theorem prod_le_harris_antitone_bernoulli {κ : Type*} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (K : Finset κ)
    {f : κ → Finset ι → ℝ} (hf₀ : ∀ k, 0 ≤ f k) (hf : ∀ k, Antitone (f k)) :
    ∏ k ∈ K, ∑ s, bernoulliSetWeight p s * f k s ≤
      ∑ s, bernoulliSetWeight p s * ∏ k ∈ K, f k s := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [sum_bernoulliSetWeight]
  | insert k K hk ih =>
    rw [prod_insert hk]
    simp only [prod_insert hk]
    have hP₀ : 0 ≤ fun s => ∏ j ∈ K, f j s := fun s => prod_nonneg fun j _ => hf₀ j s
    have hP : Antitone fun s => ∏ j ∈ K, f j s := fun s t hst =>
      prod_le_prod₀ (fun j _ => hf₀ j t) fun j _ => hf j hst
    calc (∑ s, bernoulliSetWeight p s * f k s) * ∏ j ∈ K, ∑ s, bernoulliSetWeight p s * f j s
        ≤ (∑ s, bernoulliSetWeight p s * f k s) * ∑ s, bernoulliSetWeight p s * ∏ j ∈ K, f j s :=
          mul_le_mul_of_nonneg_left ih
            (sum_nonneg fun s _ => mul_nonneg (bernoulliSetWeight_nonneg hp s) (hf₀ k s))
      _ ≤ _ := harris_antitone_bernoulli hp (hf₀ k) hP₀ (hf k) hP

/-- **Harris inequality** for decreasing events: if each `A_k` is decreasing (`s ⊆ t` and
`t ∈ A_k` imply `s ∈ A_k`), then `∏_k P(A_k) ≤ P(⋂_k A_k)` under the product Bernoulli measure. -/
theorem prod_le_prob_forall_antitone_bernoulli {κ : Type*} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (K : Finset κ)
    (A : κ → Finset ι → Prop) [∀ k s, Decidable (A k s)]
    (hA : ∀ k s t, s ⊆ t → A k t → A k s) :
    ∏ k ∈ K, ∑ s, bernoulliSetWeight p s * (if A k s then 1 else 0) ≤
      ∑ s, bernoulliSetWeight p s * (if ∀ k ∈ K, A k s then 1 else 0) := by
  have h := prod_le_harris_antitone_bernoulli hp K (f := fun k s => if A k s then (1 : ℝ) else 0)
    (fun k s => by dsimp; split_ifs <;> norm_num)
    fun k s t hst => by
      dsimp
      by_cases ht : A k t
      · simp [ht, hA k s t hst ht]
      · simp only [ht, ite_false]
        split_ifs <;> norm_num
  refine h.trans (le_of_eq (sum_congr rfl fun s _ => ?_))
  rw [prod_boole]

end ProbabilityTheory
