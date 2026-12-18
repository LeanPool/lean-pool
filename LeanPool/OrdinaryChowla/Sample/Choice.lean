/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixing the lower predictor and balancing the exponents -/

@[expose] public section
open Filter Real Finset Chowla.Divisors Chowla.Law
noncomputable section
namespace Chowla.Sample

variable {ε β : ℝ} {k : ℕ}

theorem exists_fixed (u : Cut) (b : ℕ) (hε : 0 < ε) :
    ∃ (g : Obs) (J : Finset ℚ) (r D : ℕ), Fit u b g (ε / 32) ∧
      Public J g r ∧ 0 ∉ J ∧ J.Nonempty ∧ 0 < D ∧ Clears J D := by
  obtain ⟨g, hg⟩ := exists_fit u b (show 0 < ε / 32 by positivity)
  obtain ⟨K, hK, hread⟩ := hg.ext
  let J := insert (1 : ℚ) K
  have hJ : 0 ∉ J := by simpa [J] using disjoint_singleton_right.mp hK
  obtain ⟨r, hr⟩ := public_of_reads (hread.mono (subset_insert (1 : ℚ) K))
  let D := ∏ s ∈ J, s.den
  have hD : 0 < D := prod_pos fun s _ => s.den_pos
  refine ⟨g, J, r, D, hg, hr, hJ, insert_nonempty .., hD, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := dvd_prod_of_mem Rat.den hs
  have e : (D : ℚ) * s = (((a : ℤ) * s.num : ℤ) : ℚ) := by
    rw [show D = s.den * a from ha, Nat.cast_mul, mul_comm (s.den : ℚ), mul_assoc,
      Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]
  unfold offset
  rw [e, Int.floor_intCast]

theorem sites_eventually (J : Finset ℚ) :
    ∀ᶠ Q : ℕ in atTop, ∀ d : ℕ, d < 2 * Q → ∀ s ∈ J, |(d : ℚ) * s| ≤ ((Q ^ 2 : ℕ) : ℚ) := by
  have hs : ∀ᶠ Q : ℕ in atTop, ∀ s ∈ J, 2*|s| ≤ (Q : ℚ) :=
    J.eventually_all.mpr fun s _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hs] with Q h
  intro d hd s hsj
  have he : (d : ℚ) ≤ 2 * Q := by exact_mod_cast hd.le
  rw [abs_mul, Nat.abs_cast, Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right he (abs_nonneg s)).trans
  linarith only [mul_le_mul_of_nonneg_left (h s hsj) (Nat.cast_nonneg Q)]

theorem exponents (hβ : 0 < β) (hk : 0 < k) :
    ∃ γ τ c : ℝ, 0 < γ ∧ γ < β ∧ 0 < τ ∧ 0 < c ∧
      0 < τ + (β - γ) - (β + γ) - c ∧ 0 < β - γ - k * τ := by
  let τ := β / (4 * k)
  have ht : 0 < τ := by unfold τ; positivity
  have h₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have e : (k : ℝ) * τ = β / 4 := by unfold τ; field_simp
  have h₂ := mul_le_mul_of_nonneg_right h₁ ht.le
  refine ⟨τ / 8, τ, τ / 4, by positivity, ?_, ht, by positivity, ?_, ?_⟩ <;>
    linarith only [ht, hβ, e, h₂]

/-- Share of the error budget for a sample on the enlarged interval. -/
def tolerance (ε : ℝ) (b : ℕ) : ℝ := ε / (8 * (b + 1))

theorem tolerance_pos (hε : 0 < ε) (b : ℕ) : 0 < tolerance ε b := by
  unfold tolerance
  positivity

private theorem tolerance_mul (hε : 0 < ε) (b : ℕ) : tolerance ε b * b ≤ ε / 8 := by
  apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (tolerance_pos hε b).le).trans_eq
  unfold tolerance
  field_simp

theorem finish_numeric {δ x μ y : ℝ} {b Q H : ℕ} (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hm : 0 < μ) (he : 8 * (b : ℝ) * y ≤ ε / 2)
    (hx : x ≤ tolerance ε b * b * Q * μ) :
    2 * H * (4 * Q * (δ + ε / 32) + x / μ) + Q * b * (8 * H * y) ≤
      (16 * δ + ε) * Q * H := by
  have hQ := Nat.cast_nonneg (α := ℝ) Q
  have hH := Nat.cast_nonneg (α := ℝ) H
  have hs := ((div_le_iff₀ hm).mpr hx).trans
    (mul_le_mul_of_nonneg_right (tolerance_mul hε b) hQ)
  have hQH := mul_nonneg hQ hH
  linarith only [mul_le_mul_of_nonneg_right hs hH, mul_le_mul_of_nonneg_right he hQH,
    mul_nonneg hδ hQH]

end Chowla.Sample
