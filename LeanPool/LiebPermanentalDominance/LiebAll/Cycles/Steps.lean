/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Growth
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Roots
import Mathlib.Tactic.FieldSimp

/-! # Checking the product of tableau growth rates -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Finset Real

/-- The finite product over the initial segment of natural indices. -/
@[expose] def product (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => product f j * f j

theorem product_eq (f : ℕ → ℕ) (r : ℕ) : (product f r : ℝ) = ∏ i ∈ range r, (f i:ℝ) := by
  induction r with
  | zero => simp [product]
  | succ j ih => rw [product, Nat.cast_mul, ih, prod_range_succ]

/-- The support index used to bound one moment-product factor on a strip. -/
@[expose] def index (s N r j : ℕ) := ceilDiv ((s*N+1000)*(j+1)) (1000*r)

/-- The numerator and denominator of the bounded factor at one position of the strip. -/
@[expose] def step (A U s N r j : ℕ) : ℕ × ℕ :=
  let x := rateNat N N 1000000 A U 0 (index s N r j)
  (x.2 + x.1, x.2)

/-- Checks the product estimate used when the strip admits the moment bound. -/
@[expose] def stepTest (A U s N r g : ℕ) : Bool :=
  decide (s * N + 1000 ≤ (N - 1) * 1000) &&
  decide (product (fun j => (step A U s N r j).1) r * scale ≤
    product (fun j => (step A U s N r j).2) r * lower (g*r) 1000000)

variable {n l A U s N r g : ℕ} {p q : ℝ}

private theorem index_bounds (hN : 0 < N) (hs : s * N + 1000 ≤ (N - 1) * 1000) {j : ℕ}
    (hj : j < r) :
    (fraction s*N+1)*(j+1) ≤ index s N r j*(r:ℝ) ∧ index s N r j < N := by
  have hr : 0 < r := by omega
  have h₁ : (((s*N+1000)*(j+1):ℕ):ℝ) / ((1000*r:ℕ):ℝ) ≤ index s N r j :=
    ceilDiv_ge _ _ (by positivity)
  rw [div_le_iff₀ (by positivity)] at h₁
  push_cast at h₁
  constructor
  · unfold fraction
    linarith only [h₁]
  unfold index ceilDiv
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h₂ := Nat.mul_le_mul hs (show j+1 ≤ r by omega)
  have h₃ : (N - 1) * 1000*r + 1000*r = N*(1000*r) := by
    rw [← Nat.add_mul, show (N - 1) * 1000+1000 = N*1000 by omega, Nat.mul_assoc]
  omega

private theorem step_ge (hN : 0 < N) (hs : s * N + 1000 ≤ (N - 1) * 1000) {j : ℕ}
    (hj : j < r) (A U : ℕ) :
    0 < (step A U s N r j).2 ∧
    1+intervalRate N N (coeff A) (coeff U) 0 (index s N r j) ≤ ratio (step A U s N r j) := by
  have hk := (index_bounds hN hs hj).2
  have hp := rateNat_pos le_rfl hk (by decide : 0 < 1000000) A U 0
  refine ⟨hp, ?_⟩
  have he := intervalRate_le_rateNat le_rfl hk (by decide : 0 < 1000000) A U 0
  rw [Nat.cast_zero, zero_div, Nat.cast_ofNat] at he
  apply le_trans (add_le_add_right he 1)
  unfold step ratio
  simp only [Nat.cast_add, add_div, div_self (Nat.cast_pos (α := ℝ) |>.mpr hp).ne', le_refl]

private theorem step_product (hN : 0 < N) (h : stepTest A U s N r g = true) :
    ∏ j ∈ range r, ratio (step A U s N r j) ≤ exp (coeff g*r) := by
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd : 0 < ∏ j ∈ range r, ((step A U s N r j).2:ℝ) :=
    prod_pos fun j hj => Nat.cast_pos.mpr (step_ge hN h.1 (mem_range.mp hj) A U).1
  have he := Nat.cast_le (α := ℝ) |>.mpr h.2
  rw [Nat.cast_mul, Nat.cast_mul, product_eq, product_eq] at he
  unfold ratio
  rw [prod_div_distrib, div_le_iff₀ hd]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr scale_pos : (0:ℝ) < scale)
  apply he.trans
  apply le_trans (mul_le_mul_of_nonneg_left (lower_le _ _ (by decide)) hd.le)
  rw [Nat.cast_mul, Nat.cast_ofNat, show (g:ℝ)*r/1000000 = coeff g*r by unfold coeff; ring]
  exact le_of_eq (by ring)

theorem growth_checked (μ : Nat.Partition n) (hl : l ≤ n) (hl' : 220 ≤ l)
    (hN : 0 < N) (hNn : N ≤ n)
    (hp : 0 < p) (hpl : p * n ≤ l) (hq : (l : ℝ) ≤ q * n)
    (hq' : 0 ≤ q) (hs : q < fraction s) (hs' : fraction s ≤ 1)
    (hr : 0 < r) (hU : 1 / 6 ≤ coeff U)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ coeff A * n)
    (hu : contentSq μ ≤ coeff U * (n : ℝ) ^ 2)
    (h : stepTest A U s N r g = true) :
    (supportMass μ hl * n^l)^r * (∏ j ∈ range r, floorRate q (fraction s) r j)^l ≤
      exp (coeff g*(fraction s/p+1/220)*l*r) := by
  have hi := step_product hN h
  simp only [stepTest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact growth_interval μ hl hl' hN hNn hp hpl hq hq' hs hs' hr (by unfold coeff; positivity)
    hU hcap hu (index s N r) (fun _ hj => index_bounds hN h.1 hj)
    (fun j => ratio (step A U s N r j)) (fun _ hj => (step_ge hN h.1 hj A U).2)
    (by unfold coeff; positivity) hi

end LiebAll.Cycles.Mesh
