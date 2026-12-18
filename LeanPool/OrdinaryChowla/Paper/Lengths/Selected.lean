/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Lengths.Nil

/-! # Independent interval and nilsequence choices at each start -/

@[expose] public section
open Finset

namespace Chowla
open Direct

theorem interval_le_nilPeak {s t u H a b : ℕ} {q : ℝ} {v : ℤ → ℂ}
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ u + H) (ht : t ≤ s) (hv : NativeWord t q v) :
    ‖∑ n ∈ Ico a b, (L n : ℂ) * v n‖ / (H : ℝ) ≤ nilPeak s q u H := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg H)
  refine le_csSup ?_ (Set.mem_insert_of_mem _ ⟨a, b, t, ha, hab, hb, ht, v, hv, rfl⟩)
  refine ⟨(H : ℝ), ?_⟩
  rintro _ (rfl | ⟨a, b, t, ha, _, hb, _, v, hv, rfl⟩)
  · exact Nat.cast_nonneg _
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ => ?_).trans ?_
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv.bound n)).trans
      (by simpa using Law.abs_L n)
  · rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
    exact_mod_cast (show b - a ≤ H by omega)

/-- For each start the endpoints, degree, model, orbit, and observable
may be chosen afresh. The complexity bounds are fixed in advance. -/
theorem NilLengths.selected (hn : NilLengths) (s : ℕ) (q ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ X H : ℕ, K ≤ H → H ≤ X →
      ∀ (a b t : ℕ → ℕ) (v : ℕ → ℤ → ℂ),
      (∀ u ∈ Ico X (2 * X), u ≤ a u ∧ a u ≤ b u ∧ b u ≤ u + H ∧ t u ≤ s ∧
        NativeWord (t u) q (v u)) →
      (∑ u ∈ Ico X (2 * X),
        ‖∑ n ∈ Ico (a u) (b u), (L n : ℂ) * v u n‖ / (H : ℝ)) / (X : ℝ) < ε := by
  obtain ⟨K, hK⟩ := hn s q ε hε
  refine ⟨K, ?_⟩
  intro X H hH hx a b t v hv
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg X))
    (hK X H hH hx)
  intro u hu
  obtain ⟨ha, hab, hb, ht, hw⟩ := hv u hu
  exact interval_le_nilPeak ha hab hb ht hw

end Chowla
