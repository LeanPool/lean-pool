/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Pooling
import Mathlib.Tactic.FieldSimp

/-! # Ratios of products under weak majorization -/

public section

namespace LiebAll.Cycles.Width

open Finset

variable {n i j : ℕ} {x y : ℕ → ℚ} {t : ℚ}

theorem prod_two {α : Type*} [CommMonoid α] (f : ℕ → α) (hi : i < j) (hj : j < n) :
    (∏ a ∈ range n, f a) = (f i * f j) * ∏ a ∈ ((range n).erase i).erase j, f a := by
  rw [← mul_prod_erase _ f (mem_range.mpr (hi.trans hj)),
    ← mul_prod_erase _ f (mem_erase.mpr ⟨hi.ne',mem_range.mpr hj⟩), mul_assoc]

private theorem pair_le {a b d : ℚ} (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hs : b + d ≤ a - d) :
    a/(a+t) * (b/(b+t)) ≤ (a-d)/(a-d+t) * ((b+d)/(b+d+t)) := by
  have ha' := (add_pos_of_pos_of_nonneg hb hd).trans_le hs
  have hx : 0 ≤ a-b-d := by linarith only [hd,hs]
  field_simp
  linarith only [show 0 ≤ d*t*(a+b+t)*(a-b-d) by positivity]

theorem ratioProd_le (ht : 0 ≤ t) (hx : Positive n x) (hy : AntitoneOn y (Set.Iio n))
    (h : Below n x y) :
    (∏ j ∈ range n, x j / (x j+t)) ≤ ∏ j ∈ range n, y j / (y j+t) := by
  apply pooling (fun z => ∏ j ∈ range n, z j / (z j+t)) _ _ hx hy h
  · intro u v hu huv
    apply prod_le_prod₀
    · intro i hi
      have := hu i (mem_range.mp hi)
      positivity
    intro i hi
    have hu' := hu i (mem_range.mp hi)
    have hv := hu'.trans_le (huv i (mem_range.mp hi))
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (huv i (mem_range.mp hi)) ht]
  intro u hu i j hij hj d hd hs
  rw [prod_two _ hij hj, prod_two (fun a => moved u i j d a / (moved u i j d a+t)) hij hj,
    moved_i _ hij, moved_j _ hij]
  have he : (∏ a ∈ ((range n).erase i).erase j, moved u i j d a / (moved u i j d a+t)) =
      ∏ a ∈ ((range n).erase i).erase j, u a / (u a+t) := by
    apply prod_congr rfl
    intro a ha
    obtain ⟨hj,hi⟩ := mem_erase.mp ha
    rw [moved_other _ (mem_erase.mp hi).1.symm hj.symm]
  rw [he]
  apply mul_le_mul_of_nonneg_right (pair_le ht (hu i (hij.trans hj)) (hu j hj) hd hs)
  apply prod_nonneg
  intro a ha
  have := hu a (mem_range.mp (mem_of_mem_erase (mem_of_mem_erase ha)))
  positivity

end LiebAll.Cycles.Width
