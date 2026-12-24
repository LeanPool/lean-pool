/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Steps
import Mathlib.Tactic.FieldSimp

/-! # Comparing the product of local roots with the falling factorial -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Finset Real

/-- The product of the nonnegative floor factors with its common denominator. -/
@[expose] def dropCost (q s r : ℕ) : ℕ × ℕ :=
  (product (fun j => s*r-q*(j+1)) r, (1000*r)^r)

variable {p q s r N : ℕ}

theorem dropCost_eq (hq : q < s) (r : ℕ) :
    ratio (dropCost q s r) =
      ∏ j ∈ range r, floorRate (fraction q) (fraction s) r j := by
  unfold dropCost ratio
  simp only [product_eq, Nat.cast_pow]
  rw [← show ∏ _ ∈ range r, ((1000*r:ℕ):ℝ) = ((1000*r:ℕ):ℝ)^r by simp,
    ← prod_div_distrib]
  apply prod_congr rfl
  intro j hj
  have h := mem_range.mp hj
  have hr : 0 < r := by omega
  have he := Nat.mul_le_mul hq.le (show j+1 ≤ r by omega)
  rw [Nat.cast_sub he]
  unfold floorRate fraction
  push_cast
  field_simp

/-- Checks the rational cost inequality associated with a line of the infinite-order mesh. -/
@[expose] def costTest (b : Line) (N p q r X : ℕ) (D : ℕ × ℕ) : Bool :=
  let a := (3*X + 44000000*p + 264000*b.cost)*r
  let d := 660000000*p
  decide (0 < D.2) && decide (a < d*2^30) &&
    decide (product (root b N q r) r * upperExp scale a d * D.2 ≤
      D.1 * precision^r * scale)

theorem costTest_sound {b : Line} {X : ℕ} {D : ℕ × ℕ} {G : ℝ}
    (hp : 0 < p) (hG : G = (X : ℝ) / (220000000 * p))
    (h : costTest b N p q r X D = true) :
    (∏ j ∈ range r, (root b N q r j:ℝ)/precision) *
      exp ((G+1/15+2*cost b/fraction p)*r) ≤ ratio D := by
  simp only [costTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := Nat.cast_le (α := ℝ) |>.mpr h.2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, product_eq] at he
  have hd : 0 < 660000000*p := by positivity
  have hu := upperExp_ge scale_pos hd h.1.2
  have ha : (((3*X + 44000000*p + 264000*b.cost)*r:ℕ):ℝ) / ((660000000*p:ℕ):ℝ) =
      (G+1/15+2*cost b/fraction p)*r := by
    rw [hG]
    unfold fraction cost denominator
    push_cast
    field_simp
    ring
  rw [ha] at hu
  have hs := scale_pos
  have hk := precision_pos
  have hD := h.1.1
  rw [prod_div_distrib, prod_const, card_range, ratio]
  have hnn : 0 ≤ ∏ j ∈ range r, (root b N q r j:ℝ) :=
    prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hm := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hnn)
    (Nat.cast_nonneg _)).trans he
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hs : (0:ℝ) < scale)
  linarith only [hm]

theorem paid_checked {n l : ℕ} {b : Line} {X : ℕ} {D : ℕ × ℕ} {G : ℝ}
    (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 220 ≤ l)
    (hn : 961 ≤ n) (hN : 0 < N) (hNn : N ≤ n)
    (hp : 0 < p) (hpl : fraction p * n ≤ l) (hq : (l : ℝ) ≤ fraction q * n)
    (hr : 0 < r) (hD : 0 < ratio D)
    (hs : (supportMass μ hl * n ^ l) ^ r * (ratio D) ^ l ≤ exp (G * l * r))
    (hG : G = (X : ℝ) / (220000000 * p))
    (h : costTest b N p q r X D = true) :
    Paid μ hl (slope b) (cost b) := by
  have hk := precision_pos
  exact paid_of_interval μ hl (by omega) hn (Nat.cast_pos.mpr hN) (by exact_mod_cast hNn)
    (by unfold fraction; positivity) hpl hq hr (slope_pos b) (by unfold cost; positivity)
    (fun j => (root b N q r j:ℝ)/precision) (fun _ _ => by positivity)
    (fun j _ => root_ge b hN q hr j) hD hs (costTest_sound hp hG h)

end LiebAll.Cycles.Mesh
