/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.BoseHubbardRootIdentification.C143MarkedCutoffTransfer
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# Positive-duration corner limits for chronological sandwiches

The normalized Boolean-corner sum factors into the chronological product of
one-variable difference quotients. The limit is obtained from their actual
derivatives and continuity of multiplication.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

noncomputable section
namespace C143FiniteCorner

open C143MarkedCutoffTransfer

/-- The sign attached to a single Boolean corner coordinate. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The product of the signs at a Boolean corner. -/
def signProduct {n : ℕ} (b : Fin n → Bool) : ℝ := ∏ j, sign (b j)

private theorem signProduct_cast {n : ℕ} (b : Fin n → Bool) :
    (signProduct b : ℂ) = cornerSign b := by
  have hc := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
    (fun j => b j = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have heq : (Finset.univ.filter fun j : Fin n => ¬ b j = true).card =
      n - (Finset.univ.filter fun j : Fin n => b j = true).card := by omega
  simp only [signProduct, sign, Finset.prod_ite, Finset.prod_const,
    one_pow, one_mul, heq, cornerSign, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]

/-- The signed sum of values at the Boolean corners with side length `h`. -/
def cornerSum {A : Type*} [AddCommGroup A] [Module ℝ A] {n : ℕ}
    (F : (Fin n → ℝ) → A) (h : ℝ) : A :=
  ∑ b : Fin n → Bool, signProduct b • F (corner h b)

/-- Real-normalized rectangular differences for values in a real vector space. -/
def difference {A : Type*} [AddCommGroup A] [Module ℝ A] {n : ℕ}
    (F : (Fin n → ℝ) → A) (h : ℝ) : A := (h ^ n)⁻¹ • cornerSum F h

theorem difference_complex {n : ℕ} (F : (Fin n → ℝ) → ℂ) (h : ℝ) :
    difference F h = rectangularDifference F h := by
  simp only [difference, rectangularDifference, cornerSum, Complex.real_smul, signProduct_cast]

private theorem difference_zero {A : Type*} [AddCommGroup A] [Module ℝ A]
    (F : (Fin 0 → ℝ) → A) (h : ℝ) : difference F h = F Fin.elim0 := by
  calc
    difference F h = F (corner h (Fin.elim0 : Fin 0 → Bool)) := by
      rw [difference, pow_zero, inv_one, one_smul, cornerSum,
        Fintype.sum_subsingleton _ (Fin.elim0 : Fin 0 → Bool),
        signProduct, Fin.prod_univ_zero, one_smul]
    _ = F Fin.elim0 := congrArg F (Subsingleton.elim _ _)

private theorem corner_cons {n : ℕ} (h : ℝ) (a : Bool) (b : Fin n → Bool) :
    corner h (Fin.cons a b) = Fin.cons (if a then h else 0) (corner h b) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [corner]
  · simp [corner]

private theorem cornerSum_succ {A : Type*} [AddCommGroup A] [Module ℝ A] {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → A) (h : ℝ) :
    cornerSum F h = cornerSum (fun s => F (Fin.cons h s)) h -
      cornerSum (fun s => F (Fin.cons 0 s)) h := by
  unfold cornerSum
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  calc
    (∑ b : Fin (n + 1) → Bool, signProduct b • F (corner h b)) =
        ∑ p : Bool × (Fin n → Bool), signProduct (Fin.cons p.1 p.2) •
          F (corner h (Fin.cons p.1 p.2)) :=
      (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [signProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        corner_cons, ← smul_smul, Fintype.univ_bool]
      simp [sign, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem difference_succ {A : Type*} [AddCommGroup A] [Module ℝ A] {n : ℕ}
    (F : (Fin (n + 1) → ℝ) → A) (h : ℝ) :
    difference F h = h⁻¹ • (difference (fun s => F (Fin.cons h s)) h -
      difference (fun s => F (Fin.cons 0 s)) h) := by
  simp only [difference, cornerSum_succ, pow_succ, mul_inv_rev, smul_sub, mul_smul]

theorem difference_map {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] {n : ℕ} (L : A →ₗ[ℝ] B)
    (F : (Fin n → ℝ) → A) (h : ℝ) :
    difference (fun t => L (F t)) h = L (difference F h) := by
  simp only [difference, cornerSum, map_smul, map_sum]

section Algebra

variable {A K : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The chronological observable, with the head acting as the outer sandwich. -/
def sandwich (L R : K → ℝ → A) (a : A) : (w : List K) → (Fin w.length → ℝ) → A
  | [], _ => a
  | k :: w, t => L k (t 0) * sandwich L R a w (fun j => t j.succ) * R k (t 0)

/-- The normalized one-segment change in the observable. -/
def step (L R : ℝ → A) (h : ℝ) (b : A) : A :=
  h⁻¹ • (L h * b * R h - b)

/-- Iterated change at a common step, in exactly the chronological order. -/
def wordDifference (L R : K → ℝ → A) (a : A) (h : ℝ) : List K → A
  | [] => a
  | k :: w => step (L k) (R k) h (wordDifference L R a h w)

/-- Iteration of the true one-segment derivatives. -/
def wordDerivative (l r : K → A) (a : A) : List K → A
  | [] => a
  | k :: w => l k * wordDerivative l r a w + wordDerivative l r a w * r k

theorem difference_sandwich (L R : K → ℝ → A)
    (hL : ∀ k, L k 0 = 1) (hR : ∀ k, R k 0 = 1) (a : A) (h : ℝ) (w : List K) :
    difference (sandwich L R a w) h = wordDifference L R a h w := by
  induction w with
  | nil => simp [difference_zero, sandwich, wordDifference]
  | cons k w ih =>
      rw [difference_succ]
      simp only [sandwich, Fin.cons_zero, Fin.cons_succ, hL, hR, one_mul, mul_one,
        wordDifference, step]
      let M : A →ₗ[ℝ] A := (LinearMap.mulRight ℝ (R k h)).comp (LinearMap.mulLeft ℝ (L k h))
      rw [show (fun s => L k h * sandwich L R a w s * R k h) =
        (fun s => M (sandwich L R a w s)) by rfl, difference_map, ih]
      rfl

theorem tendsto_step {L R : ℝ → A} {l r b : A} {B : ℝ → A}
    (hL : L 0 = 1) (hR : R 0 = 1) (dl : HasDerivAt L l 0)
    (dr : HasDerivAt R r 0) (dB : Tendsto B (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun h => step L R h (B h)) (𝓝[>] 0) (𝓝 (l * b + b * r)) := by
  have dl' : Tendsto (fun h => h⁻¹ • (L h - 1)) (𝓝[>] 0) (𝓝 l) := by
    simpa only [zero_add, hL] using dl.tendsto_slope_zero_right
  have dr' : Tendsto (fun h => h⁻¹ • (R h - 1)) (𝓝[>] 0) (𝓝 r) := by
    simpa only [zero_add, hR] using dr.tendsto_slope_zero_right
  have dR : Tendsto R (𝓝[>] 0) (𝓝 (1 : A)) := by
    have hCont : ContinuousWithinAt R (Ioi 0) 0 := dr.continuousAt.continuousWithinAt
    change Tendsto R (𝓝[>] 0) (𝓝 (R 0)) at hCont
    simpa only [hR] using hCont
  have heq (h : ℝ) :
      step L R h (B h) =
        (h⁻¹ • (L h - 1)) * B h * R h + B h * (h⁻¹ • (R h - 1)) := by
    calc
      _ = h⁻¹ • ((L h - 1) * B h * R h + B h * (R h - 1)) := by
        unfold step
        congr 1
        noncomm_ring
      _ = _ := by rw [smul_add, ← smul_mul_assoc, ← smul_mul_assoc, mul_smul_comm]
  simp only [heq]
  simpa only [mul_one] using ((dl'.mul dB).mul dR).add (dB.mul dr')

/-- This limit evaluates measured corner values using genuine real derivatives. -/
theorem tendsto_difference (L R : K → ℝ → A) (l r : K → A)
    (hL : ∀ k, L k 0 = 1) (hR : ∀ k, R k 0 = 1)
    (dl : ∀ k, HasDerivAt (L k) (l k) 0) (dr : ∀ k, HasDerivAt (R k) (r k) 0)
    (a : A) (w : List K) :
    Tendsto (difference (sandwich L R a w)) (𝓝[>] 0) (𝓝 (wordDerivative l r a w)) := by
  rw [show difference (sandwich L R a w) = (fun h => wordDifference L R a h w) from
    funext fun h => difference_sandwich L R hL hR a h w]
  induction w with
  | nil => exact tendsto_const_nhds
  | cons k w ih => exact tendsto_step (hL k) (hR k) (dl k) (dr k) ih

end Algebra

end C143FiniteCorner
