/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtMin
public import LeanPool.SparseCirculantTwists.SqrtProb

/-! # Sqrt Loss -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset
variable {n : ℕ} [NeZero n]

/-- Sum of the logarithmic mode weights after clipping each loss at the scale cap. -/
def loss (J : Finset (ZMod n)) (k : ZMod n) (l : ℕ) : ℝ :=
  ∑ a ∈ J, min (-Real.log (modeWeight k a)) (cap l)

omit [NeZero n] in
theorem support_nested {l t : ℕ} (hlt : l ≤ t) (s : Finset (ZMod n)) (k : ZMod n) :
    support (support s (cutoff t) k) (cutoff l) k = support s (cutoff l) k := by
  ext a
  simp only [support, mem_filter]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (cutoff_anti hlt).trans h.2⟩, h.2⟩⟩

theorem loss_step (J : Finset (ZMod n)) (k : ZMod n) (l : ℕ) :
    loss J k (l + 1) - loss J k l ≤
      (cap (l + 1) - cap l) * (J.card - ((support J (cutoff l) k).card: ℝ)) := by
  let b := cap (l + 1) - cap l
  unfold loss
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ J, (b - if cutoff l ≤ rho (k * a) then b else 0) := by
      apply sum_le_sum
      intro a _
      split_ifs with ha
      · have h := loss_le ha (modeWeight_quad k a)
        rw [min_eq_left (h.trans (cap_growth l)), min_eq_left h, sub_self, sub_self]
      · have h := cap_growth l
        unfold b
        simp only [sub_zero, min_def]
        split_ifs <;> linarith
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      unfold b support
      ring

theorem loss_partial (H : Mixing n) (s : Finset (ZMod n)) (t : ℕ)
    (k : ZMod n) (l : ℕ) (hl : l ≤ t) :
    let J := support s (cutoff t) k
    let j : ℝ := J.card
    let h : ℝ := best s t k
    loss J k l ≤ cap l * (j - 2 * h) + (15000 - spare l) * j := by
  let J := support s (cutoff t) k
  let j : ℝ := J.card
  let h : ℝ := best s t k
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have hh : h ≤ j := Nat.cast_le.mpr (best_spec s t k).2
  change loss J k l ≤ cap l * (j - 2 * h) + (15000 - spare l) * j
  induction l with
  | zero =>
    have hu : loss J k 0 ≤ j * cap 0 := by
      unfold loss
      exact (sum_le_sum fun _ _ => min_le_right _ _).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    norm_num [spare, cap] at hu ⊢
    linarith
  | succ l ih =>
    have hlt : l ≤ t := Nat.le_of_succ_le hl
    have hb := best_bound H s t k l hlt
    have he : support J (cutoff l) k = support s (cutoff l) k := support_nested hlt s k
    rw [← he] at hb
    have hj' : ((support J (cutoff l) k).card: ℝ) ≤ j := Nat.cast_le.mpr (card_filter_le _ _)
    have hnum : j - (support J (cutoff l) k).card ≤ j - 2 * h + 2 * err l * j := by
      change h ≤ _ at hb
      nlinarith only [hb, mul_le_mul_of_nonneg_left hj' (err_nonneg l)]
    have hstep := (loss_step J k l).trans
      (mul_le_mul_of_nonneg_left hnum (sub_nonneg.mpr (cap_growth l)))
    linarith only [ih hlt, hstep, mul_le_mul_of_nonneg_right (amortize l) hj]

theorem loss_total (H : Mixing n) (s : Finset (ZMod n)) {t : ℕ}
    (ht : 20 ≤ t) (hlo : (2 : ℝ) ^ t ≤ Real.log s.card)
    (hhi : Real.log s.card < 2 ^ (t + 1)) (k : ZMod n) :
    let J := support s (cutoff t) k
    let j : ℝ := J.card
    let h : ℝ := best s t k
    (∑ a ∈ J, -Real.log (modeWeight k a)) ≤
      (j / 2 - h) * Real.log s.card + 15001 * j := by
  let J := support s (cutoff t) k
  let j : ℝ := J.card
  let h : ℝ := best s t k
  let D := Real.log s.card
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have hb : h ≤ (1 / 2 + err t) * j := best_bound H s t k t le_rfl
  have hsp : 0 ≤ spare t := by unfold spare; positivity
  have hc : 0 ≤ cap t := by unfold cap; positivity
  have hc' : 0 ≤ D / 2 - cap t := by
    change (2 : ℝ) ^ t ≤ D at hlo
    linarith [cap_large t ht]
  have errD : err t * D ≤ 1 := by
    change D < (2 : ℝ) ^ (t + 1) at hhi
    rw [pow_succ] at hhi
    unfold err
    rw [pow_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [show 0 < (2 : ℝ) ^ t by positivity]
  have ht' : (D / 2 - cap t) * (2 * h - j) ≤ j := by
    have ha : 2 * h - j ≤ 2 * err t * j := by linarith only [hb]
    refine (mul_le_mul_of_nonneg_left ha hc').trans ?_
    have hx : 0 ≤ err t * j := mul_nonneg (err_nonneg t) hj
    linarith only [mul_le_mul_of_nonneg_right errD hj, mul_nonneg hc hx]
  have hg : loss J k t ≤ cap t * (j - 2 * h) + (15000 - spare t) * j :=
    loss_partial H s t k t le_rfl
  change (∑ a ∈ J, -Real.log (modeWeight k a)) ≤ (j / 2 - h) * D + 15001 * j
  calc
    _ = loss J k t := by
      apply sum_congr rfl
      intro a ha
      exact (min_eq_left (loss_le (mem_filter.mp ha).2 (modeWeight_quad k a))).symm
    _ ≤ _ := by linarith only [ht', hg, mul_nonneg hsp hj]

end Twist.RootGap
