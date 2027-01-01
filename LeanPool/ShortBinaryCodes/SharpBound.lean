/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ShortBinaryCodes.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Excluding the critical dimension

For a subcode with 2t³ words choose the consecutive integers t/4 − 1 and t/4.
The resulting lower bound contradicts the paired moment identity even when columns repeat.
-/

@[expose] public section

namespace LeanPool.ShortBinaryCodes.General.Pairs

lemma sharp_shortfall {t n N h M p Q : ℤ} (lo : 8 ≤ t) (len : n = t * (t - 1))
    (rank : N = 2 * t ^ 3) (cut : 4 * (h + 1) = t) (pos : 0 < N) (mass : 2 * M = n ^ 2 - n)
    (hp : 0 ≤ p)
    (fourth : 4 * N * Q = n ^ 4 + t ^ 2 * (N * (n + 2 * p) - n ^ 2) - N * (n + 2 * p) ^ 2)
    (gap : 0 ≤ Q - (2 * h + 1) * (M - p) + h * (h + 1) * (N - 1)) : False := by
  have norm : 2 * (n ^ 4 - t ^ 2 * n ^ 2) = N * (t ^ 2 * (t - 1) ^ 2 * (t - 2)) := by
    rw [len, rank]
    ring
  have force : 8 * Q = t ^ 2 * (t - 1) ^ 2 * (t - 2) +
      2 * t ^ 2 * (n + 2 * p) - 2 * (n + 2 * p) ^ 2 := by
    apply mul_left_cancel₀ (ne_of_gt pos)
    linarith only [norm, fourth]
  have h1 : 0 < t * (2 * t ^ 2 + 13 * t - 12) :=
    mul_pos (by omega) (by linarith only [lo, sq_nonneg t])
  have h2 : 0 ≤ p * ((t - 1) * (t - 2)) :=
    mul_nonneg hp (mul_nonneg (by omega) (by omega))
  have eq : 16 * (Q - (2 * h + 1) * (M - p) + h * (h + 1) * (N - 1)) =
      -(t * (2 * t ^ 2 + 13 * t - 12)) - 8 * p * ((t - 1) * (t - 2)) - 16 * p ^ 2 := by
    rw [len] at force mass
    rw [rank]
    rw [← cut] at force mass ⊢
    have scaled := congrArg (fun z : ℤ => h * z) mass
    linarith only [force, mass, scaled]
  linarith only [eq, gap, h1, h2, sq_nonneg p]

theorem sharp_upper {n : ℕ} (C : Space n) (k : ℕ) (t : ℤ)
    (lo : 8 ≤ t) (len : (n : ℤ) = t * (t - 1)) (rank : (2 : ℤ) ^ k = 2 * t ^ 3)
    (h : ℤ) (cut : 4 * (h + 1) = t)
    (hw : ∀ x : C, x ≠ 0 → (n : ℤ) - 2 * (wt x.val : ℤ) = 0 ∨
        ((n : ℤ) - 2 * (wt x.val : ℤ)) ^ 2 = t ^ 2) :
    Module.finrank (ZMod 2) C < k := by
  by_contra! high
  obtain ⟨D, inc, dim⟩ := critical_subcode C k high
  have mass : 2 * (((n : ℤ) ^ 2 - n) / 2) = (n : ℤ) ^ 2 - n := by
    have e : 2 ∣ (n : ℤ) ^ 2 - n := by
      rw [sq, show (n : ℤ) * n - n = (n : ℤ) * (n - 1) by ring]
      have he : 2 ∣ (n : ℤ) ∨ 2 ∣ (n : ℤ) - 1 := by omega
      exact he.elim (fun a => dvd_mul_of_dvd_left a _) (fun a => dvd_mul_of_dvd_right a _)
    exact Int.mul_ediv_cancel' e
  obtain ⟨Q, eq, gap⟩ := moments D k t h _ dim mass (by
    intro x hx
    exact hw ⟨x.val, inc x.property⟩ fun e => hx (Subtype.ext (congrArg (fun y : C => y.val) e)))
  exact sharp_shortfall lo len rank cut (pow_pos (by decide) k) mass (pair_min D) eq gap

end LeanPool.ShortBinaryCodes.General.Pairs
