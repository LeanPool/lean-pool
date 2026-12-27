/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Budget
public import LeanPool.LeeApex.Special

/-! Each of the three leaf sums dominates the corresponding minimum capacity. -/

@[expose] public section

noncomputable section
open Finset

namespace Apex

variable {n : ℕ} {G : Host n} {a x y z w : Fin n}

open scoped Classical in
private theorem weighted_step {ι : Type} [Fintype ι] {f g : ι → ℝ} {u v : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hu : u ≤ ∑ i, f i) (hv : 0 ≤ v) (hg : ∀ i, v ≤ g i) :
    u * v ≤ ∑ i, f i * g i := by
  refine (mul_le_mul_of_nonneg_right hu hv).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hf i)

open scoped Classical in
private theorem veto_capacity (G : Host n) (j : ℕ) (a x y : Fin n)
    (S : Finset (Fin n)) {k : ℕ} (hs : S.card ≤ k) :
    C G (k * j) a x y ≤ ∑ p, leaf G a x y (veto j S) p := by
  have h : (veto j S).card ≤ k * j := by
    unfold veto
    split
    · simp
    · rename_i hj
      exact hs.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hj))
  refine (C_le G (k * j) a x y _ h).trans_eq ?_
  rw [capacity, avail, fibre, filter_filter, sum_filter]
  rfl

open scoped Classical in
private theorem score_min (G : Host n) (j : ℕ) (a x y z : Fin n) :
    C G j a x y * (C G (3 * j) a x z * C G (5 * j) a y z) ≤ score G j a x y z := by
  have h := veto_capacity G j a x y {z} (card_singleton z).le
  rw [one_mul] at h
  unfold score
  refine weighted_step (fun _ => leaf_nonneg ..) h
    (mul_nonneg (C_nonneg ..) (C_nonneg ..)) fun p => ?_
  refine weighted_step (fun _ => leaf_nonneg ..) (veto_capacity G j a x z _ card_le_three)
    (C_nonneg ..) fun q => ?_
  exact veto_capacity G j a y z _ card_le_five

open scoped Classical in
theorem extension (j : ℕ) (he : E G a x y (z, w)) (ho : loss G j a x y z w < 1) :
    (rootWt G x y (z, w) * D G a x y) * (rootWt G x z (y, w) * D G a x z) *
      (rootWt G y z (x, w) * D G a y z) ≤ score G j a x y z * toll G j a x y z w *
      toll G (3 * j) a x z y w * toll G (5 * j) a y z x w := by
  have fresh : Fresh (worst G j a x y) (z, w) ∧ Fresh (worst G (3 * j) a x z) (y, w) ∧
      Fresh (worst G (5 * j) a y z) (x, w) := by
    unfold loss miss at ho
    split_ifs at ho with h₁ h₂ h₃
    · exact ⟨h₁, h₂, h₃⟩
    all_goals norm_num at ho
  have hx : E G a x z (y, w) := by
    change ({a, x, z, y, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z y]
    exact he
  have hy : E G a y z (x, w) := by
    change ({a, y, z, x, w} : Finset (Fin n)) ∈ G
    rw [insert_comm z x, insert_comm y x]
    exact he
  rw [← toll_exact he fresh.1, ← toll_exact hx fresh.2.1, ← toll_exact hy fresh.2.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (score_min G j a x y z)
      (toll_nonneg ..)) (toll_nonneg ..)) (toll_nonneg ..))
  ring

end Apex
