/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Shuffle

/-!
# Tensor bounds for finite laws

Finite Hellinger and total variation inequalities for product laws.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology
namespace C185Fine
variable {X : Type*} [Fintype X]

/-- Product mass of an ordered sample of fine cells. -/
def word (n : ℕ) (p : X → ℝ) (w : Fin n → X) : ℝ := ∏ i, p (w i)

/-- Squared difference of the square roots of two cell masses. -/
def cost (u v : ℝ) := (Real.sqrt u - Real.sqrt v)^2

/-- Sum the squared square-root differences over a finite alphabet. -/
def hsq (p q : X → ℝ) := ∑ x, cost (p x) (q x)

private def aff (p q : X → ℝ) : ℝ := ∑ x, Real.sqrt (p x) * Real.sqrt (q x)

theorem word_sum (n : ℕ) (p : X → ℝ) : ∑ w, word n p w = (∑ x, p x)^n := by
  classical
  simpa [word] using (sum_pow' univ p n).symm

private theorem expand (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (np : ∑ x, p x = 1) (nq : ∑ x, q x = 1) : hsq p q = 2 - 2 * aff p q := by
  unfold hsq cost aff
  simp_rw [sub_sq, Real.sq_sqrt (hp _),Real.sq_sqrt (hq _), mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum,np,nq]; ring

private theorem tv_sq (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (np : ∑ x, p x = 1) (nq : ∑ x, q x = 1) : C185Poisson.tv p q ^ 2 ≤ hsq p q := by
  let f x := |Real.sqrt (p x) - Real.sqrt (q x)|
  let g x := Real.sqrt (p x) + Real.sqrt (q x)
  have hfg (x) : f x * g x = |p x - q x| := by
    have h : 0 ≤ g x := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_of_nonneg h, ← abs_mul]; congr 1
    dsimp [g]; nlinarith [Real.sq_sqrt (hp x),Real.sq_sqrt (hq x)]
  have hf : ∑ x, f x ^ 2 = hsq p q := by simp [hsq,cost,f,sq_abs]
  have hg : ∑ x, g x ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ x, (2 * p x + 2 * q x) := by
        apply sum_le_sum; intro x _; dsimp [g]
        nlinarith [sq_nonneg (Real.sqrt (p x)-Real.sqrt (q x)),Real.sq_sqrt (hp x),Real.sq_sqrt
          (hq x)]
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,np,nq]; norm_num
  have cs := sum_mul_sq_le_sq_mul_sq univ f g
  simp_rw [hfg] at cs
  rw [hf] at cs
  have nn : 0 ≤ hsq p q := sum_nonneg fun _ _ => sq_nonneg _
  have hh := cs.trans (mul_le_mul_of_nonneg_left hg nn)
  rw [C185Poisson.tv,tsum_fintype]; nlinarith

private theorem aff_word (n : ℕ) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    aff (word n p) (word n q) = (aff p q)^n := by
  unfold aff
  rw [← word_sum]; apply sum_congr rfl; intro w _
  simp [word,Real.sqrt_prod _ (fun i _ => hp (w i)),Real.sqrt_prod _ (fun i _ => hq (w i)),
    prod_mul_distrib]

private theorem power_loss (n : ℕ) {a : ℝ} (hp : 0 ≤ a) (hq : a ≤ 1) :
    1 - a^n ≤ n * (1-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := n) hp hq)) (sub_nonneg.mpr hq)]

/-- Squared TV for ordered independent fine observations costs at most n times
the single-block sum of squared differences of square roots (no factor 1/2). -/
theorem word_tv_sq_le (n : ℕ) (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (np : ∑ x, p x = 1) (nq : ∑ x, q x = 1) :
    C185Poisson.tv (word n p) (word n q)^2 ≤ n * hsq p q := by
  have en := expand p q hp hq np nq
  have nonneg : 0 ≤ hsq p q := sum_nonneg fun _ _ => sq_nonneg _
  have A := power_loss n (a := aff p q) (sum_nonneg fun _ _ => by positivity) (by linarith)
  have P (w) : 0 ≤ word n p w := prod_nonneg fun _ _ => hp _
  have Q (w) : 0 ≤ word n q w := prod_nonneg fun _ _ => hq _
  have NP : ∑ w, word n p w = 1 := by simp [word_sum,np]
  have NQ : ∑ w, word n q w = 1 := by simp [word_sum,nq]
  apply (tv_sq _ _ P Q NP NQ).trans
  rw [expand _ _ P Q NP NQ,aff_word n p q hp hq,en]
  linarith

end C185Fine
