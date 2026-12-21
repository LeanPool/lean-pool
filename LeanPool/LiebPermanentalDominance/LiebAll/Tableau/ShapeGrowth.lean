/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.State

/-!
# Shape-dependent character growth

We obtain the three growth bounds directly on restricted
coefficients. In the third bound, completing squares simultaneously for the two
internal star families and the reverse cross stars retains the correction from
the first content moment.
-/

public section

namespace Lieb.Tableau

open Equiv Finset

variable {n k : ℕ} {H : Type*} [Group H] [Fintype H]

private theorem state_two (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) : state S p (2 * a) = 2 * state S p a := by
  simpa using state_nat_mul S p 2 a

private theorem state_three (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) : state S p (3 * a) = 3 * state S p a := by
  simpa using state_nat_mul S p 3 a

private theorem state_four (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) : state S p (4 * a) = 4 * state S p a := by
  simpa using state_nat_mul S p 4 a

theorem state_starSq_split (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hu : A ∪ B = univ) :
    state S p (starSq univ) = state S p (starSq A) + state S p (starSq B) +
      3 * (state S p (crossSq A B) + state S p (crossSq B A)) - 4 * (A.card * (B.card : ℝ)) := by
  have h := congrArg (state S p) (starSq_union A B hd)
  rw [hu, map_sub, map_add, map_add, state_three, state_four,
    map_add, show (A.card : ℂ) * B.card = ((A.card * (B.card : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    state_smul, state_one, mul_one] at h
  exact h

theorem state_starTotal_split (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hu : A ∪ B = univ) :
    2 * (contentSum p : ℝ) = state S p (starTotal A) + state S p (starTotal B) +
      2 * state S p (∑ j ∈ B, starSum A j) := by
  have h := congrArg (state S p) (starTotal_union A B hd)
  rw [hu, state_starTotal, map_add, map_add, state_two] at h
  exact h

theorem state_crossSq_le_shift (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hu : A ∪ B = univ) (t : ℝ) :
    3 * state S p (crossSq A B) ≤ starSqValue p + 4 * (A.card * (B.card : ℝ)) -
      4 * t * contentSum p + (A.card + 7 / 3 * (B.card : ℝ)) * t ^ 2 := by
  have hs := state_starSq_split S p A B hd hu
  rw [state_starSq] at hs
  have ht := congrArg (fun x : ℝ => 2 * t * x) (state_starTotal_split S p A B hd hu)
  linarith only [hs, ht, state_starSq_lower S p A t, state_starSq_lower S p B t,
    state_crossSq_lower S p B A (2 * t / 3)]

/-- The third growth bound in unscaled coordinates. -/
@[expose] noncomputable def shapeBound (p : Nat.Partition n) (k : ℕ) : ℝ :=
  contentSq p - n * ((n : ℝ) - 1) / 6 + 4 * k * ((n : ℝ) - k) / 3 -
    4 * (contentSum p : ℝ) ^ 2 / (7 * n - 4 * k)

theorem state_crossSq_le_shapeBound (S : H →* Perm (Fin n)) (p : Nat.Partition n) (hk : k < n) :
    state S p (crossSq (headLabels n k) (tailLabels n k)) ≤ shapeBound p k := by
  have hk' : (k : ℝ) < n := Nat.cast_lt.2 hk
  have hpos : (0 : ℝ) < 7 * n - 4 * k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := state_crossSq_le_shift S p _ _ (headLabels_disjoint_tail n k)
    (headLabels_union_tail n k) (6 * contentSum p / (7 * n - 4 * k))
  rw [starSqValue, card_headLabels hk.le, card_tailLabels, Nat.cast_sub hk.le] at h
  unfold shapeBound
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 3 by norm_num)
  apply h.trans_eq
  rw [show (k : ℝ) + 7 / 3 * (n - k : ℝ) = (7 * n - 4 * k) / 3 by ring]
  generalize 7 * (n : ℝ) - 4 * k = d at hpos ⊢
  field_simp
  ring

theorem state_starSq_steps_le (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C)
    {m : ℕ} (hm : k ≤ m) (hmn : m ≤ n) :
    state S p (starSq (headLabels n m)) - state S p (starSq (headLabels n k)) ≤
      ((m : ℝ) - k) * (3 * C - k) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hm : m < n := hmn
    have hJ : state S p (jucysMurphy n ⟨m, hm⟩ ^ 2) ≤ C := by
      rw [state_apply, div_le_iff₀ (pairing_idem_pos S p)]
      exact pairing_jucysMurphy_sq_le S p hC _
    rw [starSq_headLabels_succ hm, map_sub, map_add, state_three,
      ← Complex.ofReal_natCast, state_smul, state_one]
    push_cast
    linarith only [ih hm.le, hJ, Nat.cast_le (α := ℝ) |>.mpr hkm]

theorem state_crossSq_le_tail (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (hk : k ≤ n) {C : ℝ}
    (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    state S p (crossSq (headLabels n k) (tailLabels n k)) ≤ ((n : ℝ) - k) * (k + C) := by
  have h := state_starSq_split S p _ _ (headLabels_disjoint_tail n k) (headLabels_union_tail n k)
  rw [card_headLabels hk, card_tailLabels, Nat.cast_sub hk] at h
  have hs := state_starSq_steps_le S p hC hk le_rfl
  rw [headLabels_self] at hs
  have hb := state_starSq_lower S p (tailLabels n k) 0
  have hr := state_crossSq_lower S p (tailLabels n k) (headLabels n k) 0
  linarith only [h, hs, hb, hr]

theorem state_crossSq_le_head (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    (hk : k ≤ n) {C : ℝ}
    (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C) :
    state S p (crossSq (headLabels n k) (tailLabels n k)) ≤ k * C := by
  rw [crossSq, map_sum]
  conv_rhs => rw [← card_headLabels hk, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  rw [state_apply, div_le_iff₀ (pairing_idem_pos S p)]
  exact pairing_starSum_sq_le S p hC _ _ (disjoint_left.1 (headLabels_disjoint_tail _ _) hi)

end Lieb.Tableau
