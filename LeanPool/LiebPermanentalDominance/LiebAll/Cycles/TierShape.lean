/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.FrontProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeCubic
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.SquareMoment
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.ShapeBounds
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.General
import Mathlib.Tactic.FieldSimp

/-! # Uniform estimates for peeled shapes above order 960 -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb YoungDiagram Real Tableau Bands

/-- The numerical inequalities needed to derive the width, moment and hook estimates of a tier. -/
structure Tier.Valid (t : Tier) : Prop where
  width : 0 < fraction t.w
  cap : (fraction t.w)^2 ≤ coeff t.A
  bound : coeff t.A ≤ 17
  square : ((fraction t.w)^2+fraction t.w+1)/12+1/6 ≤ coeff t.U
  linear : 4*(fraction t.w+1)^2 ≤ 27*(fraction t.c)^2
  hook : (fraction t.w+2)^3 ≤ 27*fraction t.w*exp (coeff t.Z-1)

theorem hook_check {w Z : ℕ} (hz : 1000000 ≤ Z)
    (h : (w + 2000) ^ 3 * scale ≤ 27000000 * w * lower (Z - 1000000) 1000000) :
    (fraction w+2)^3 ≤ 27*fraction w*exp (coeff Z-1) := by
  have he := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left (lower_le _ _ (by decide)) (by positivity))
  rw [Nat.cast_sub hz] at hh
  push_cast at hh
  unfold fraction coeff
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr scale_pos : (0:ℝ) < scale)
  rw [show (Z:ℝ)/1000000-1 = (Z-1000000:ℝ)/1000000 by ring]
  linarith only [hh]

variable {n h : ℕ} {p : Nat.Partition n} {t : Tier}

/-- The tier bounds together with the normalized width, content and row conditions of a shape. -/
structure Tier.Shape (t : Tier) (p : Nat.Partition n) : Prop extends t.Bounds p where
  width : (((ofPartition p).rowLen 0 - 1 : ℕ) : ℝ) ≤ fraction t.w * sqrt n
  linear : 2 * (contentSum p : ℝ) ≤ fraction t.c * n * sqrt n
  nonneg : 0 ≤ 2 * (contentSum p : ℝ)
  rows : ∀ i < (ofPartition p).colLen 0, (ofPartition p).colLen 0 ≤ (ofPartition p).rowLen i

theorem Tier.Valid.shape (ht : t.Valid) (p : Nat.Partition n)
    (he : (ofPartition p).colLen 0 = h) (hn : 961 ≤ n) (hlo : t.lo ≤ n)
    (hrow : ∀ i < h, h ≤ (ofPartition p).rowLen i)
    (hw : 1000 * (ofPartition p).rowLen 0 ≤ t.w * h) :
    t.Shape p := by
  have hn₀ : 0 < n := by omega
  obtain ⟨hs,hw'⟩ := Shape.area_bounds p he hrow le_rfl
  have hh : 0 < h := Nat.pos_of_mul_pos_right (hn₀.trans_le hw')
  have h₁ : ((ofPartition p).rowLen 0:ℝ) ≤ fraction t.w*h := by
    rw [fraction, div_mul_eq_mul_div, le_div_iff₀ (by norm_num), mul_comm]
    exact_mod_cast hw
  have hw₂ : ((ofPartition p).rowLen 0:ℝ) ≤ fraction t.w*sqrt n := by
    apply h₁.trans
    apply mul_le_mul_of_nonneg_left _ ht.width.le
    apply le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast hs
  have h₂ : 1/6 ≤ coeff t.U := by
    have := ht.width
    exact (le_add_of_nonneg_left (by positivity)).trans ht.square
  refine ⟨⟨hn,hlo,ht.bound,h₂,?_,Shape.square_upper p he hrow h₁ ht.width.le hs ht.square,?_⟩,
    (Nat.cast_le.mpr (Nat.sub_le _ 1)).trans hw₂,
    Shape.linear_upper p he hrow h₁ hs (by unfold fraction; positivity) ht.linear,?_,
    by simpa only [he] using hrow⟩
  · intro x hx
    have hcol : x.1 < (ofPartition p).rowLen 0 := by
      have h₃ := (ofPartition p).mem_iff_lt_colLen.mp
        ((ofPartition p).up_left_mem le_rfl (Nat.zero_le x.2) hx)
      rw [he] at h₃
      exact h₃.trans_le (hrow 0 hh)
    have hwidth : x.2 < (ofPartition p).rowLen 0 :=
      (ofPartition p).mem_iff_lt_rowLen.mp
        ((ofPartition p).up_left_mem (Nat.zero_le x.1) le_rfl hx)
    have ha : |(x.2:ℝ)-x.1| ≤ fraction t.w * sqrt n := by
      apply le_trans _ hw₂
      rw [abs_sub_le_iff]
      exact ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hwidth.le),
        (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr hcol.le)⟩
    rw [← sq_abs]
    apply (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right ht.cap (Nat.cast_nonneg _)
  · rw [moment_self]
    exact Shape.hook_exp_bound _ (card_ofPartition p) hn₀ he hrow h₁ ht.width hs ht.hook
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hh : (0:ℝ) < h)
  rw [mul_zero]
  have hs' : (h:ℝ)*h ≤ n := by exact_mod_cast hs
  linarith only [Shape.moments_lower p he.le, mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg n)]

theorem Tier.Shape.data (hs : t.Shape p) {z : Cell} {u : Targets}
    (hmin : 220 ≤ z.lo) (hlo : z.lo ≤ n) (hhi : z.hi ≠ 0 → n ≤ z.hi)
    (ht : z.hi ≠ 0 →
      (Machine.Data.generalTest
        ⟨z.lo, z.hi, (t.w, 1000), (t.U, 1000000), (t.c, 1000), (0, 1)⟩ z u = true)) :
    FrontData p t z u := by
  refine ⟨hs.toBounds,hmin,hlo,hhi,fun h => ?_⟩
  apply Machine.Data.Spec.generalEstimates _ (ht h) hs.rows
  refine ⟨hlo,hhi h,?_,?_,?_,?_⟩
  · simpa only [ratio, Nat.cast_ofNat, fraction] using hs.width
  · simpa only [ratio, Nat.cast_ofNat, coeff] using hs.square
  · simpa only [ratio, Nat.cast_ofNat, fraction] using hs.linear
  · simpa only [ratio, Nat.cast_zero, zero_div, zero_mul] using hs.nonneg

end LiebAll.Cycles.Mesh
