/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.FieldSimp

/-!
# Small facts about the house.
-/

@[expose] public section

open NumberField

namespace ExpAlpha
variable {K : Type*} [Field K] [NumberField K]

theorem house_natCast' (n : ℕ) : house ((n : ℕ) : K) = (n : ℝ) := by
  have e : ((n : ℕ) : K) = (((n : ℤ)) : K) := by simp
  rw [e, house_intCast]
  simp

theorem house_zero' : house (0 : K) = 0 := by
  have h := house_natCast' (K := K) 0
  simpa using h

theorem house_one' : house (1 : K) = 1 := by
  have h := house_natCast' (K := K) 1
  simpa using h

theorem house_natCast_mul_le (n : ℕ) (x : K) : house ((n : K) * x) ≤ (n : ℝ) * house x := by
  have h := house_mul_le (n : K) x
  rw [house_natCast'] at h
  exact h

theorem house_div_natCast_le (x : K) (n : ℕ) (hn : 0 < n) : house (x / (n : K)) ≤ house x := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : x = (n : K) * (x / (n : K)) := by field_simp
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- house (x / n) = house x / n, by the definition through embeddings
  have h1 : ∀ σ : K →+* ℂ, ‖σ (x / (n : K))‖ ≤ house x := by
    intro σ
    rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast]
    have h2 := norm_embedding_le_house x σ
    have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact (div_le_self (norm_nonneg _) h3).trans h2
  rw [house_eq_sup']
  have h4 : (Finset.univ.sup' Finset.univ_nonempty fun φ : K →+* ℂ => ‖φ (x / (n : K))‖₊)
      ≤ ⟨house x, house_nonneg x⟩ := by
    apply Finset.sup'_le
    intro σ _
    exact h1 σ
  exact_mod_cast h4

end ExpAlpha
