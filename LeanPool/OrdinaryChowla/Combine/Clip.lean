/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Combine.Algebra
public import LeanPool.OrdinaryChowla.Combine.Score
public import LeanPool.OrdinaryChowla.Combine.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Clipping only the unfavorable side

An unexpectedly large negative coefficient is harmful only when its
prime is absent. Replacing it by the clipping threshold therefore costs
at most the lost coefficient, without an additional prime mark.
-/

@[expose] public section
open Finset
open scoped BigOperators
noncomputable section
namespace Chowla.Combine
open Law Erase

variable {P H p : ℕ} {w B K : ℝ} {a : ℕ → ℝ}

theorem coefficient_bound (hs : (primes P).Nonempty) (hw : 0 ≤ w) (hw' : w ≤ B)
    (ha : ∀ p ∈ primes P, |a p| ≤ 1) (hp : p ∈ primes P) (z : ℕ) :
    -(8 * B * (1 + markMean P 0 z)) ≤ coefficient P p z w a ∧
      coefficient P p z w a ≤ 4 * B := by
  have hB := hw.trans hw'
  have h (q : ℕ) (hq : q ∈ primes P) :
      0 ≤ w * (a p - a q) ^ 2 ∧ w * (a p - a q) ^ 2 ≤ 4 * B := by
    have hb : |a p - a q| ≤ 2 :=
      (abs_sub _ _).trans (by linarith only [ha p hp, ha q hq])
    have hb' : (a p - a q) ^ 2 ≤ 4 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans (by norm_num)
    rw [mul_comm (4 : ℝ)]
    exact ⟨mul_nonneg hw (sq_nonneg _), mul_le_mul hw' hb' (sq_nonneg _) hB⟩
  constructor
  · calc
      _ = 𝔼 q ∈ primes P, -(8 * B * (1 + mark q z)) := by
        rw [expect_neg_distrib, ← mul_expect, expect_add_distrib, expect_const hs]
        rfl
      _ ≤ _ := by
        refine expect_le_expect fun q hq => ?_
        have hq' := mark_nonneg q z
        have hlo : -(1 + 2 * mark q z) ≤
            (if q < p then 1 - 2 * mark q z else -1) := by split <;> linarith
        obtain ⟨h₀, h₁⟩ := h q hq
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hlo h₀)
        rw [neg_mul, neg_le_neg_iff]
        refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
        linarith only [hB]
  · refine expect_le hs fun q hq => ?_
    obtain ⟨h₀, h₁⟩ := h q hq
    refine (mul_le_of_le_one_left h₀ ?_).trans h₁
    have := mark_nonneg q z
    split <;> linarith

/-- If x is clipped upwards to −K, the one-sided loss after multiplying
by m−1 is at most A²/K whenever m is nonnegative and x is at least −A. -/
private theorem clip_cost {x A m : ℝ} (hx : -A ≤ x) (hm : 0 ≤ m) (hK : 0 < K) :
    (m - 1) * x ≤ (m - 1) * max (-K) x + A ^ 2 / K := by
  rcases le_total (-K) x with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_left h]
  have ha : K ≤ A := by linarith
  have he : A ≤ A ^ 2 / K := (le_div_iff₀ hK).mpr (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left ha (hK.le.trans ha))
  linarith only [mul_le_mul_of_nonneg_left h hm, hx, he, hK]

/-- The bounded test used in the exposure estimate. -/
def clipped (P H : ℕ) (K : ℝ) (W : Fin (P * H) → ℝ) (A : ℕ → Fin (P * H) → ℝ) : Test P H :=
  fun p v z => max (-K) (coefficient P p z (W v) (fun q => A q v))

variable {W : Fin (P * H) → ℝ} {A : ℕ → Fin (P * H) → ℝ}

theorem clipped_earlier (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K) (hBK : 4 * B ≤ K) :
    Earlier P H K (clipped P H K W A) := by
  constructor
  · intro p hp v z
    have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
      (fun q hq => hA q hq v) hp z
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (hh.2.trans hBK)⟩
  · intro p hp r hr v z
    unfold clipped coefficient
    congr 1
    refine expect_congr rfl fun q hq => ?_
    by_cases h : q < p
    · rw [mark_add_dvd (hr q hq h)]
    rw [ite_eq_right h, ite_eq_right h]

theorem point_clipped (hs : (primes P).Nonempty) (hW : ∀ v, 0 ≤ W v ∧ W v ≤ B)
    (hA : ∀ p ∈ primes P, ∀ v, |A p v| ≤ 1) (hK : 0 < K)
    (v : Fin (P * H)) (z : ℕ) (y : ℝ) :
    newError P z (W v) (fun p => A p v) y ≤
      8 * oldError P z (W v) (fun p => A p v) y +
      2 * ((𝔼 p ∈ primes P, (mark p z - 1) * clipped P H K W A p v z) + tail P B K z) := by
  refine (point_le hs z (hW v).1 _ _).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← expect_const hs (tail P B K z), ← expect_add_distrib]
  refine expect_le_expect fun p hp => ?_
  have hh := coefficient_bound (a := fun q => A q v) hs (hW v).1 (hW v).2
    (fun q hq => hA q hq v) hp z
  refine (clip_cost hh.1 (mark_nonneg p z) hK).trans_eq ?_
  unfold clipped tail
  ring

end Chowla.Combine
