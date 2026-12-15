/-
Copyright (c) 2026 Guilherme Ferreira da Silva. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guilherme Ferreira da Silva, Claude (AI)
-/
module

-- Upstream MIT notice and permission terms: see LeanPool/Gieseking.lean.

public import LeanPool.Gieseking.CharacterSeries
public import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.LinearCombination

/-! # Algebraicity and rationality criteria for Gieseking’s constant -/

@[expose] public section

namespace SerieDoTres

lemma sqrt3_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma fator_algebrico : IsAlgebraic ℤ (3 * √3 / 4 : ℝ) := by
  have h3 : IsAlgebraic ℤ (3 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 3
  have h4 : IsAlgebraic ℤ (4 : ℝ) := by simpa using isAlgebraic_natCast (R := ℤ) (A := ℝ) 4
  have hs : IsAlgebraic ℤ (√3 : ℝ) := IsAlgebraic.of_pow two_pos (by rw [sqrt3_sq]; exact h3)
  rw [div_eq_mul_inv]
  exact (h3.mul hs).mul h4.inv

/-- **G é transcendental se e só se a série do 3 é.** -/
theorem G_transcendental_iff : Transcendental ℤ G ↔ Transcendental ℤ L3 := by
  constructor
  · intro hG hL
    exact hG (fator_algebrico.mul hL)
  · intro hL hG
    apply hL
    have h0 : (3 * √3 / 4 : ℝ) ≠ 0 := by positivity
    have e : L3 = (3 * √3 / 4)⁻¹ * G := by rw [G, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [e]
    exact fator_algebrico.inv.mul hG

/-- **G é racional se e só se a série do 3 é um racional vezes √3.** -/
theorem G_racional_iff : (∃ q : ℚ, G = q) ↔ ∃ q : ℚ, L3 = q * √3 := by
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨4 * q / 9, ?_⟩
    unfold G at hq
    push_cast
    linear_combination (4 / 9 * √3) * hq - (L3 / 3) * sqrt3_sq
  · rintro ⟨q, hq⟩
    refine ⟨9 * q / 4, ?_⟩
    unfold G
    rw [hq]
    push_cast
    linear_combination (3 / 4 * (q : ℝ)) * sqrt3_sq

end SerieDoTres
