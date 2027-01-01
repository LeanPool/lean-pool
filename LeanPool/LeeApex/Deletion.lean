/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Palette
public import LeanPool.LeeApex.Geometry.CutTrace

/-! Averaging over the marked bases and deleting one edge for each bad mark. -/

@[expose] public section

noncomputable section
open Finset Thresholds.Clean

namespace Apex

variable {K Ω : Type} [Fintype Ω] [Nonempty Ω] {n q : ℕ}

open scoped Classical in
private theorem five_sets (hn : 3376 ≤ n) : n ^ 5 ≤ 150 * n.choose 5 := by
  have h := Nat.pow_le_pow_left (show 24 * n ≤ 25 * (n + 1 - 5) by omega) 5
  rw [mul_pow, mul_pow] at h
  have h' := h.trans (Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial 5))
  rw [Nat.descFactorial_eq_factorial_mul_choose, show Nat.factorial 5 = 120 by decide] at h'
  norm_num at h'
  omega

open scoped Classical in
private theorem mark_budget (hn : 3376 ≤ n) (hq : 27 * n ≤ q ^ 3) :
    (Fintype.card (Mark n) : ℝ) * (10125 / (q : ℝ) ^ 15) ≤ (n : ℝ) ^ 5 / 1000 := by
  have hm : Fintype.card (Mark n) ≤ n ^ 10 := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_fin, pow_succ n 9]
    exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow ..)
  have hq' : 27 * (n : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h => by subst q; simp at hq; omega
  refine (mul_le_mul_of_nonneg_right (show (Fintype.card (Mark n) : ℝ) ≤ (n : ℝ) ^ 10
    by exact_mod_cast hm) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ ≤ (n : ℝ) ^ 5 * (27 * n) ^ 5 := by
      linarith only [sq_nonneg ((n : ℝ) ^ 5)]
    _ ≤ _ := by
      rw [show (15 : ℕ) = 3 * 5 by decide, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq' 5) (by positivity)

omit [Nonempty Ω] in
open scoped Classical in
private theorem mark_average (χ : Ω → Colouring n K) :
    (∑ ω, ((badMarks (χ ω)).card : ℝ)) / Nat.card Ω =
      ∑ p : Mark n, prob {ω : Ω | bad (χ ω) p} := by
  simp_rw [badMarks, ← sum_boole]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun p _ => ?_
  rw [prob, ← Thresholds.Geo.sum_mark]
  rfl

omit [Fintype Ω] in
open scoped Classical in
theorem clean_exists [Finite Ω] (χ : Ω → Colouring n K) (hn : 3376 ≤ n) (hq : 27 * n ≤ q ^ 3)
    (hprob : ∀ p : Mark n, prob {ω : Ω | bad (χ ω) p} ≤ 10125 / (q : ℝ) ^ 15) :
    ∃ ω, n ^ 5 ≤ 200 * (clean (χ ω)).card := by
  let _ := Fintype.ofFinite Ω
  have havg : (∑ ω, ((badMarks (χ ω)).card : ℝ)) / Nat.card Ω ≤ (n : ℝ) ^ 5 / 1000 := by
    rw [mark_average]
    refine (sum_le_sum fun p _ => hprob p).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mark_budget hn hq
  have hsum : (∑ ω, ((badMarks (χ ω)).card : ℝ)) ≤ ∑ _ω : Ω, (n : ℝ) ^ 5 / 1000 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, mul_comm]
    exact (div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)).mp havg
  obtain ⟨ω, _, hω⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨ω, ?_⟩
  have hb : (badMarks (χ ω)).card * 1000 ≤ n ^ 5 := by
    exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)).mp hω
  have hc : n.choose 5 ≤ (clean (χ ω)).card + (badMarks (χ ω)).card := by
    have h := card_le_card_sdiff_add_card (s := powersetCard 5 (univ : Finset (Fin n)))
      (t := (badMarks (χ ω)).image markEdge)
    rw [card_powersetCard, card_univ, Fintype.card_fin] at h
    exact h.trans (Nat.add_le_add_left card_image_le _)
  have := five_sets hn
  omega

end Apex
