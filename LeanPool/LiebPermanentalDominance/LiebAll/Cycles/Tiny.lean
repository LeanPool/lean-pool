/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Budget
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.UpperExp
import Mathlib.Tactic.FieldSimp

/-! # The range of supports below one part in 200 of the order -/

public section

namespace LiebAll.Cycles.Mesh

open Lieb Tableau Finset Real

variable {n l : ℕ} {t N A U : ℝ}

private theorem rate_tiny (hN : 0 < N) (ht : 220 ≤ t * N) :
    linearRate N * (2/3*t) + pairRate (279849/5000000) N t 1 0 ≤ (2/3*t)^2 := by
  rw [linearRate, pairRate]
  apply le_trans (add_le_add_right (div_le_div_of_nonneg_right (min_le_left _ _)
    (by positivity)) _)
  norm_num
  field_simp
  nlinarith only [ht, sq_nonneg (t*N-220)]

private theorem moment_tiny (μ : Nat.Partition n) (hkn : 3 * l ≤ n)
    (hl : 220 ≤ l) (ht : 200 * l ≤ n) (hA : 0 ≤ A) (hA' : A ≤ 17)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hu : contentSq μ ≤ U * (n : ℝ) ^ 2) :
    moment μ hkn ≤ exp l := by
  have hn : 0 < n := by omega
  have hg (i : ℕ) (hi : i < 3*l) (j : ℕ) (_ : j < 1) (_ : i*1 < (j+1)*(3*l)) :
      1+intervalRate n n A U 0 i ≤ 13/10 := by
    have he : (i:ℝ)/n ≤ 3/200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact_mod_cast (show i*200 ≤ 3*n by omega)
    refine le_trans (add_le_add_right (min_le_left _ _) 1) ?_
    have hg : 0 < 1-(i:ℝ)/n := by linarith only [he]
    have hb : (i:ℝ)/n * A / (1-i/n)^2 ≤ 3/200*17/(1-3/200)^2 := by gcongr
    linarith only [hb]
  have hm := moment_mesh μ hkn (show 0 < 1 by decide) hA hcap hu (fun _ => 13/10) hg
  simp only [pow_one, prod_range_one, pow_mul] at hm
  apply hm.trans
  rw [← mul_one (l:ℝ), exp_natCast_mul]
  apply pow_le_pow_left₀ (by positivity)
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  exact le_trans (by norm_num) hexp

private theorem exp_tiny : exp (1+1/15) ≤ 3 := by
  have h : upperExp scale 16 15 ≤ 3*scale := by decide +kernel
  have hb := (upperExp_ge scale_pos (by decide : 0 < 15) (by decide : 16 < 15*2^30)).trans
    (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_mul] at hb
  norm_num at hb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr scale_pos : (0:ℝ) < scale)
  rw [show (1:ℝ)+1/15 = 16/15 by norm_num, mul_comm _ (3:ℝ)]
  exact hb

theorem paid_tiny (μ : Nat.Partition n) (hl : l ≤ n) (hn : 961 ≤ n) (hl' : 220 ≤ l)
    (ht : 200 * l ≤ n) (hA : 0 ≤ A) (hA' : A ≤ 17)
    (hcap : ∀ x ∈ (YoungDiagram.ofPartition μ).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ A * n)
    (hu : contentSq μ ≤ U * (n : ℝ) ^ 2) :
    Paid μ hl (279849/5000000) 0 := by
  have hn₀ : 0 < n := by omega
  have hl₀ : 0 < l := by omega
  let t : ℝ := l/(n:ℝ)
  have ht₀ : 0 < t := by unfold t; positivity
  have he : t*n = l := div_mul_cancel₀ _ (by positivity)
  have hkn : 3*l ≤ n := by omega
  have hm := moment_tiny μ hkn hl' ht hA hA' hcap hu
  have hs : (supportMass μ hl * n^l)^1 * (2*t)^l ≤ exp (1*l*1) := by
    have h := normalized_support μ hl hl₀ hkn (by omega) (by decide : 0 < 1)
      he.ge ht₀.le (by linarith : t < 3*t) (by rw [mul_assoc, he]; norm_num)
    simp only [pow_one, prod_range_one, floorRate, Nat.cast_zero, zero_add,
      Nat.cast_one, mul_one, div_one] at h
    rw [show 3*t-t = 2*t by ring] at h
    rw [one_mul, mul_one, pow_one]
    exact h.trans hm
  apply paid_of_interval (r := 1) (D := 2 * t) (G := 1) μ hl hl₀ hn
    (Nat.cast_pos.mpr hn₀) le_rfl ht₀ he.le he.ge
    (by decide) (by norm_num) le_rfl (fun _ => 2/3*t) (fun _ _ => by positivity)
    _ (by positivity) (by simpa only [Nat.cast_one] using hs)
  · simp only [prod_range_one, mul_zero, zero_div, add_zero, Nat.cast_one, mul_one]
    linarith only [mul_le_mul_of_nonneg_left exp_tiny ht₀.le]
  intro j hj
  have : j = 0 := by omega
  subst j
  exact rate_tiny (by positivity) (by rw [he]; exact_mod_cast hl')

end LiebAll.Cycles.Mesh
