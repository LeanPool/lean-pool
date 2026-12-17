/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.ShapeGrowth

/-!
# Product and support bounds from the three growth estimates

These bounds use the squared content cap and both content moments. The support
can be extracted at any later order up to and including the full diagram size.
-/

public section

namespace Lieb.Tableau

open Equiv Finset

variable {n k l : ℕ}

theorem moment_succ_le_crossSq (p : Nat.Partition n) (hk : k < n) :
    moment p hk ≤
      (1 + state (embedHom hk.le) p (crossSq (headLabels n k) (tailLabels n k)) /
        ((n - k : ℕ) : ℝ) ^ 2) * moment p hk.le := by
  apply le_of_mul_le_mul_left _ (coeff_idem_one_pos p)
  rw [mul_left_comm _ (1 + _), ← pairing_eq_moment, ← pairing_eq_moment, pairing_succ,
    add_mul, one_mul, div_mul_eq_mul_div, state_apply, div_mul_cancel₀ _ (pairing_idem_pos _ _).ne',
    crossSq, headLabels_eq_map hk.le, sum_map, sum_mul, pairing_sum]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (sq_nonneg _))
  exact pairing_starSum_le_sq _ _ _ _

/-- The best of the three upper bounds on the cross sum, before dividing by
the squared size of the unseen set. The parameter `C` bounds squared contents. -/
@[expose] noncomputable def crossBound (p : Nat.Partition n) (C : ℝ) (k : ℕ) : ℝ :=
  min (k * C) (min (((n : ℝ) - k) * (k + C)) (shapeBound p k))

theorem state_crossSq_le (p : Nat.Partition n) (hk : k < n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    state (embedHom hk.le) p (crossSq (headLabels n k) (tailLabels n k)) ≤ crossBound p C k :=
  le_min (state_crossSq_le_head _ _ hk.le hC)
    (le_min (state_crossSq_le_tail _ _ hk.le hC) (state_crossSq_le_shapeBound _ _ hk))

theorem crossBound_nonneg (p : Nat.Partition n) (hk : k < n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    0 ≤ crossBound p C k := by
  refine le_trans ?_ (state_crossSq_le p hk hC)
  rw [crossSq, map_sum]
  exact sum_nonneg fun i _ => state_sq_nonneg _ _ (isSA_starSum _ _)

/-- The shape-dependent version of the one-step character bound. -/
theorem moment_succ_le_shape (p : Nat.Partition n) (hk : k < n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    moment p hk ≤ (1 + crossBound p C k / ((n - k : ℕ) : ℝ) ^ 2) * moment p hk.le :=
  (moment_succ_le_crossSq p hk).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (state_crossSq_le p hk hC) (sq_nonneg _)))
    (moment_nonneg _ _))

theorem moment_le_shape_prod (p : Nat.Partition n) (hk : k ≤ n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    moment p hk ≤ ∏ j ∈ range k, (1 + crossBound p C j / ((n - j : ℕ) : ℝ) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm]
    exact (moment_succ_le_shape p hk hC).trans (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hk))
      (add_nonneg zero_le_one (div_nonneg (crossBound_nonneg p hk hC) (sq_nonneg _))))

theorem supportMass_le_shape_prod (p : Nat.Partition n) (hk : k ≤ n) (hl : l ≤ k)
    (hpos : 0 < l) {C : ℝ}
    (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    supportMass p (hl.trans hk) ≤
      ((∏ j ∈ range k, (1 + crossBound p C j / ((n - j : ℕ) : ℝ) ^ 2)) - 1) /
        (k.descFactorial l : ℝ) :=
  (supportMass_le p hk hl hpos).trans (div_le_div_of_nonneg_right
    (sub_le_sub (moment_le_shape_prod p hk hC) le_rfl) (by positivity))

end Lieb.Tableau
