/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Budget
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Fast
import Mathlib.Tactic.FieldSimp

/-! # Computing upper bounds on the local roots -/

public section

namespace LiebAll.Cycles.Mesh

open Finset

/-- Fixed-point denominator for the comparison of mesh rates. -/
@[expose] def precision : ℕ := 10^12

theorem precision_pos : 0 < precision := by decide

/-- Decodes mesh parameters recorded in thousandths. -/
@[expose] noncomputable def fraction (x : ℕ) : ℝ := (x:ℝ)/1000

/-- Decodes mesh coefficients recorded in millionths. -/
@[expose] noncomputable def coeff (x : ℕ) : ℝ := (x:ℝ)/1000000

/-- The real slope of a comparison line used for the mesh estimate. -/
@[expose] noncomputable def slope (b : Line) : ℝ := (b.slope:ℝ)/denominator

/-- The real cost coefficient of a comparison line used for the mesh estimate. -/
@[expose] noncomputable def cost (b : Line) : ℝ := (b.cost:ℝ)/denominator

theorem slope_pos (b : Line) : 0 < slope b := by
  have h : 0 < b.slope := by cases b <;> decide
  have : 0 < denominator := by decide
  unfold slope
  positivity

/-- An integer upper bound for the positive root of the monic quadratic with linear coefficient −a
and constant −b. -/
@[expose] def quadratic (a b : ℕ) := ceilDiv (a + rootBound (a^2 + 4*b) 1) 2

theorem quadratic_ge (a b : ℕ) :
    (a:ℝ) * quadratic a b + b ≤ (quadratic a b : ℝ)^2 := by
  have h := (rootUp_sq_ge (a^2+4*b) 1 (by decide)).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le (α := ℝ) |>.mpr (rootUp_le_rootBound _ _)) 2)
  rw [Nat.cast_one, div_one, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have hx : ((a+rootBound (a^2+4*b) 1:ℕ):ℝ) / ((2:ℕ):ℝ) ≤ quadratic a b :=
    ceilDiv_ge _ _ (by decide)
  rw [Nat.cast_add, Nat.cast_ofNat] at hx
  have he := mul_self_le_mul_self (Nat.cast_nonneg _)
    (show (rootBound (a^2+4*b) 1:ℝ) ≤ 2 * quadratic a b - a by linarith only [hx])
  linarith only [h, he]

/-- The upward-rounded linear-rate coefficient in fixed-point units. -/
@[expose] def first (N : ℕ) := ceilDiv (precision*225) (16*N)

/-- The upward-rounded pairing coefficient in squared fixed-point units. -/
@[expose] def second (b : Line) (N q r j : ℕ) :=
  let v := min ((q*(j+1)*N + 2000*r)*20) (3000*r*N)
  ceilDiv (precision^2*v*denominator^2) (20000*r*N*4*b.slope^2*N)

/-- The explicit upper bound on the quadratic comparison root for a mesh cell. -/
@[expose] def root (b : Line) (N q r j : ℕ) := quadratic (first N) (second b N q r j)

variable {N q r : ℕ}

theorem first_ge (hN : 0 < N) : linearRate N * precision ≤ (first N:ℝ) := by
  apply le_trans _ (ceilDiv_ge _ _ (show 0 < 16*N by positivity))
  unfold linearRate
  push_cast
  exact le_of_eq (by ring)

theorem second_ge (b : Line) (hN : 0 < N) (q : ℕ) (hr : 0 < r) (j : ℕ) :
    pairRate (slope b) N (fraction q) r j * (precision:ℝ)^2 ≤ (second b N q r j:ℝ) := by
  have hb : 0 < b.slope := by cases b <;> decide
  have hd : 0 < denominator := by decide
  unfold second
  apply le_trans _ (ceilDiv_ge _ _ (by positivity))
  unfold pairRate fraction slope
  push_cast
  have hh : 0 < (20000:ℝ)*r*N := by positivity
  have hc : min ((q:ℝ)/1000*(j+1)/r+2/N) (3/20) =
      min (((q:ℝ)*(j+1)*N + 2000*r)*20) (3000*r*N) / (20000*r*N) := by
    rw [← min_div_div_right hh.le]
    congr 1 <;> field_simp <;> ring
  rw [hc]
  exact le_of_eq (by field_simp)

theorem root_ge (b : Line) (hN : 0 < N) (q : ℕ) (hr : 0 < r) (j : ℕ) :
    linearRate N * ((root b N q r j:ℝ)/precision) + pairRate (slope b) N (fraction q) r j ≤
      ((root b N q r j:ℝ)/precision)^2 := by
  have h := precision_pos
  have he : (first N:ℝ)*root b N q r j + second b N q r j ≤ (root b N q r j:ℝ)^2 :=
    quadratic_ge _ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (first_ge hN) (Nat.cast_nonneg (α := ℝ)
    (root b N q r j)), second_ge b hN q hr j, he]

end LiebAll.Cycles.Mesh
