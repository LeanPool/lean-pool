/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Arcs

/-! # Simultaneous averaging of the two edge losses and one vertex loss -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Clusters
noncomputable section

variable {P A : Finset ℕ} {a N d Y θ w c : ℝ}

/-- One member of A simultaneously controls all three nonnegative functions. -/
theorem three_costs (f g h : ℕ → ℝ) (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N)
    (hs : a * N ≤ (A.card : ℝ))
    (h₀ : ∀ r, 0 ≤ f r ∧ 0 ≤ g r ∧ 0 ≤ h r)
    (hf : ∑ r ∈ P, f r ≤ d * N) (hg : ∑ r ∈ P, g r ≤ d * N) (hh : ∑ r ∈ P, h r ≤ d * N) :
    ∃ r ∈ A, f r ≤ 3 * d / a ∧ g r ≤ 3 * d / a ∧ h r ≤ 3 * d / a := by
  let cost := fun r => f r + g r + h r
  have hnn : ∀ r, 0 ≤ cost r := fun r =>
    add_nonneg (add_nonneg (h₀ r).1 (h₀ r).2.1) (h₀ r).2.2
  have hex := card_pos.mp (Nat.cast_pos.mp ((mul_pos ha hn).trans_le hs))
  obtain ⟨r, hr, hmin⟩ := exists_min_image A cost hex
  have hbd : cost r ≤ 3 * d / a := by
    rw [le_div_iff₀ ha]
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (a * N) * cost r := by ring
      _ ≤ (A.card : ℝ) * cost r := mul_le_mul_of_nonneg_right hs (hnn r)
      _ = ∑ _ ∈ A, cost r := by simp
      _ ≤ ∑ i ∈ A, cost i := sum_le_sum hmin
      _ ≤ ∑ i ∈ P, cost i := sum_le_sum_of_subset_of_nonneg hA fun i _ _ => hnn i
      _ ≤ _ := by unfold cost; rw [sum_add_distrib, sum_add_distrib]; linarith
  unfold cost at hbd
  obtain ⟨h1, h2, h3⟩ := h₀ r
  exact ⟨r, hr, by linarith, by linarith, by linarith⟩

theorem normalized_count (f : ℕ → ℝ) (hθ : 0 < θ) (hn : 0 < N)
    (hs : ∑ r ∈ P, f r ≤ c * θ * d * N ^ 3) :
    ∑ r ∈ P, f r / (θ * N ^ 2) ≤ (c * d) * N := by
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact hs.trans (le_of_eq (by ring))

variable {α : Type*} [Fintype α]

/-- Choose one available prime with simultaneous loss bounds. The same proof
works for a grouped collection of supply sets by changing c. -/
theorem choose_label (Ds Dw : ℕ → Finset (Arc α)) (B : ℕ → Finset α)
    (hA : A ⊆ P) (ha : 0 < a) (hn : 0 < N) (hθ : 0 < θ) (hw : 0 < w) (hc : 0 ≤ c)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hs : a * N ≤ (A.card : ℝ))
    (hst : ∑ r ∈ P, ((Ds r).card : ℝ) ≤ c * θ * Fintype.card α * N ^ 3)
    (hwk : ∑ r ∈ P, ((Dw r).card : ℝ) ≤ c * w * Fintype.card α * N ^ 3)
    (hb : ∑ r ∈ P, ((B r).card : ℝ) ≤ c * w * Fintype.card α * N) :
    ∃ r ∈ A, 2 * ((Ds r).card : ℝ) ≤ (12 * c * θ / a) * (Y * N ^ 2) ∧
      2 * ((Dw r).card : ℝ) ≤ (12 * c * w / a) * (Y * N ^ 2) ∧
      2 * ((B r).card : ℝ) ≤ (12 * c * w / a) * Y := by
  have hb' : ∑ r ∈ P, ((B r).card : ℝ) / w ≤ c * Fintype.card α * N := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ hw]
    exact hb.trans (le_of_eq (by ring))
  obtain ⟨r, hr, h1, h2, h3⟩ := three_costs _ _ _ hA ha hn hs (fun _ => by
    exact ⟨by positivity, by positivity, by positivity⟩)
    (normalized_count _ hθ hn hst) (normalized_count _ hw hn hwk) hb'
  have hle : 3 * (c * Fintype.card α) / a ≤ 6 * c * Y / a :=
    div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hc)
        (by norm_num : (0 : ℝ) ≤ 3)).trans (le_of_eq (by ring))) ha.le
  have h1' := (div_le_iff₀ (mul_pos hθ (pow_pos hn 2))).mp (h1.trans hle)
  have h2' := (div_le_iff₀ (mul_pos hw (pow_pos hn 2))).mp (h2.trans hle)
  have h3' := (div_le_iff₀ hw).mp (h3.trans hle)
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))
  · exact (mul_le_mul_of_nonneg_left h3' (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))

end
end Chowla.Lift
