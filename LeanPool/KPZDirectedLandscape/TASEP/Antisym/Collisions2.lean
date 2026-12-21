/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Antisym.SwapTails
public import Mathlib.Basic.Real.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Antisym.Collisions
import Mathlib.Algebra.Ring.CharZero

/-!
# Antisymmetric weights at terminal collisions

A transposition reverses the weight. Equal terminal entries make the
transposition fix its argument, forcing the real weight to vanish.
-/

public section

namespace KPZDirectedLandscape.TASEP

theorem arraySwapTails_weight_eq_neg {N : ℕ} (s : ArrayCrossingSite N)
    (A : ParticleArray N) (f : (Fin N → ℤ) → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z) :
    f (arrayTop (arraySwapTails s A)) = -f (arrayTop A) := by
  obtain ⟨i, j, hij, ht⟩ := arrayTop_arraySwapTails s A
  rw [ht, hf i j hij]

private theorem arrayTop_weight_eq_zero_of_collision {N : ℕ} (z : Fin N → ℤ)
    (f : (Fin N → ℤ) → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z)
    {i j : Fin N} (hij : i ≠ j) (h : z i = z j) : f z = 0 := by
  have hz : z ∘ Equiv.swap i j = z := by
    funext k
    change z (Equiv.swap i j k) = z k
    by_cases hi : k = i
    · subst k
      rw [Equiv.swap_apply_left, h]
    · by_cases hj : k = j
      · subst k
        rw [Equiv.swap_apply_right, h]
      · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hw := hf i j hij z
  rw [hz] at hw
  exact CharZero.eq_neg_self_iff.mp hw

theorem arraySwapTails_weight_eq_zero_of_fixed {N : ℕ} (s : ArrayCrossingSite N)
    (A : ParticleArray N) (f : (Fin N → ℤ) → ℝ)
    (hf : ∀ (i j : Fin N), i ≠ j → ∀ z, f (z ∘ Equiv.swap i j) = -f z)
    (h : arraySwapTails s A = A) : f (arrayTop A) = 0 := by
  obtain ⟨i, j, hij, heq⟩ := exists_arrayTop_collision_of_arraySwapTails_eq s A h
  exact arrayTop_weight_eq_zero_of_collision (arrayTop A) f hf hij heq

end KPZDirectedLandscape.TASEP
