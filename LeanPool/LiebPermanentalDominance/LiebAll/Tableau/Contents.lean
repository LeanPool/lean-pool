/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Pairing
import LeanPool.LiebPermanentalDominance.Lieb.BoundedBox.WidthDropTwentyFinal

/-!
# Jucys–Murphy bounds on a fixed Specht module

Resolve the identity at two consecutive levels of the Young graph. Each surviving
summand contributes the squared content of a box of the final diagram.
-/

public section

namespace Lieb.Tableau

open Equiv Finset GZ

variable {k n : ℕ}

/-- Central projection from the subgroup on the first `k` letters. -/
@[expose] noncomputable def proj (hk : k ≤ n) (q : Nat.Partition k) :
    MonoidAlgebra ℂ (Perm (Fin n)) := blockLeftAlg hk (centralIdempotent q)

theorem proj_self (hk : k ≤ n) (q : Nat.Partition k) :
    proj hk q * proj hk q = proj hk q := by
  rw [proj, ← map_mul, centralIdempotent_mul_self]

theorem sum_proj (hk : k ≤ n) : ∑ q : Nat.Partition k, proj hk q = 1 := by
  simp only [proj, ← map_sum, sum_centralIdempotent, map_one]

theorem proj_comm (hk : k < n) (q : Nat.Partition k) (r : Nat.Partition (k + 1)) :
    proj hk.le q * proj hk r = proj hk r * proj hk.le q :=
  blockLeftAlg_mul_comm_centralIdempotent (Nat.le_succ k) hk _ _

theorem le_of_proj_mul_ne_zero (hk : k ≤ n) (q : Nat.Partition k) (p : Nat.Partition n)
    (h : proj hk q * centralIdempotent p ≠ 0) :
    YoungDiagram.ofPartition q ≤ YoungDiagram.ofPartition p := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hk
  apply (jmPartial_mul_centralIdempotent (p := b) q 0 b le_rfl p).2
  rw [blockLeftAlg_refl]
  exact h

theorem exists_added_box (hk : k < n) (q : Nat.Partition k) (r : Nat.Partition (k + 1))
    (h : proj hk.le q * proj hk r ≠ 0) :
    ∃ x, x ∉ (YoungDiagram.ofPartition q).cells ∧
      (YoungDiagram.ofPartition r).cells = insert x (YoungDiagram.ofPartition q).cells := by
  apply exists_cells_eq_insert_of_mem_removable
  by_contra hnot
  apply h
  rw [proj, proj, ← blockLeftAlg_blockLeftAlg (Nat.le_succ k) hk, ← map_mul,
    blockLeftAlg_centralIdempotent_mul_eq_zero q r hnot, map_zero]

theorem isSA_jucysMurphy (j : Fin n) : IsSA (jucysMurphy n j) := by
  intro σ
  simp only [jucysMurphy, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, star_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [← inv_eq_iff_eq_inv, swap_inv]
  split <;> simp

variable {H : Type*} [Group H] [Fintype H]

theorem pairing_proj_nonneg (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {a : MonoidAlgebra ℂ (Perm (Fin n))} (ha : IsSA a) (haa : a * a = a) :
    0 ≤ pairing S (a * centralIdempotent p) (centralIdempotent p) := by
  have he := isSA_centralIdempotent p
  have h := pairing_sq_nonneg S (ha.mul he (centralIdempotent_mul_comm p a)) he
  rw [← mul_assoc, mul_assoc a (centralIdempotent p), ← centralIdempotent_mul_comm p a,
    ← mul_assoc, haa, mul_assoc, centralIdempotent_mul_self] at h
  exact h

private theorem pairing_jm_term (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C)
    (hk : k < n) (q : Nat.Partition k) (r : Nat.Partition (k + 1)) :
    pairing S (jucysMurphy n ⟨k, hk⟩ ^ 2 * (proj hk.le q * proj hk r * centralIdempotent p))
      (centralIdempotent p) ≤
      C * pairing S (proj hk.le q * proj hk r * centralIdempotent p) (centralIdempotent p) := by
  set v := proj hk.le q * proj hk r * centralIdempotent p
  by_cases hv : v = 0
  · simp [hv]
  have hq : proj hk.le q * v = v := by
    unfold v
    rw [← mul_assoc, ← mul_assoc, proj_self]
  have hr : proj hk r * v = v := by
    unfold v
    rw [← mul_assoc, ← mul_assoc, ← proj_comm hk q r, mul_assoc (proj hk.le q), proj_self]
  have hpair : 0 ≤ pairing S v (centralIdempotent p) := by
    apply pairing_proj_nonneg
    · exact (isSA_blockLeftAlg_centralIdempotent hk.le q).mul
        (isSA_blockLeftAlg_centralIdempotent hk r) (proj_comm hk q r)
    · rw [← mul_assoc, mul_assoc (proj hk.le q) (proj hk r), ← proj_comm hk q r,
        ← mul_assoc, proj_self, mul_assoc, proj_self]
  obtain ⟨x, hx, hxr⟩ := exists_added_box hk q r (fun h => hv (by unfold v; rw [h, zero_mul]))
  have hrp := le_of_proj_mul_ne_zero hk r p fun h => hv (by unfold v; rw [mul_assoc, h, mul_zero])
  have hxp := YoungDiagram.cells_subset_iff.2 hrp (show x ∈ (YoungDiagram.ofPartition r).cells
    from hxr.symm ▸ mem_insert_self _ _)
  have hJ := jucysMurphy_mul_eq_smul hk q r hq hr
  have hcast : (contentSum r : ℂ) - contentSum q = (((x.2 : ℝ) - x.1 : ℝ) : ℂ) := by
    rw [← Int.cast_sub, contentSum_sub_contentSum_of_cells_eq_insert q r hx hxr]
    push_cast
    rfl
  rw [hcast] at hJ
  rw [sq, mul_assoc, hJ, mul_smul_comm, hJ, smul_smul, ← sq, ← Complex.ofReal_pow, pairing_smul]
  exact mul_le_mul_of_nonneg_right (hC x hxp) hpair

theorem pairing_jucysMurphy_sq_le (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C)
    (j : Fin n) :
    pairing S (jucysMurphy n j ^ 2 * centralIdempotent p) (centralIdempotent p) ≤
      C * pairing S (centralIdempotent p) (centralIdempotent p) := by
  obtain ⟨k, hk⟩ := j
  have hs : centralIdempotent p =
      ∑ q : Nat.Partition k, ∑ r : Nat.Partition (k + 1),
        proj hk.le q * proj hk r * centralIdempotent p := by
    simp only [← sum_mul, ← mul_sum, sum_proj, mul_one, one_mul]
  conv_lhs => arg 2; rw [hs]
  conv_rhs => arg 2; arg 2; rw [hs]
  simp only [mul_sum, pairing_sum]
  exact sum_le_sum fun q _ => sum_le_sum fun r _ => pairing_jm_term S p hC hk q r

theorem pairing_jucysMurphy_le (S : H →* Perm (Fin n)) (p : Nat.Partition n)
    {C : ℝ} (hC : ∀ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2 ≤ C)
    (j : Fin n) :
    pairing S (jucysMurphy n j * centralIdempotent p) (jucysMurphy n j * centralIdempotent p) ≤
      C * pairing S (centralIdempotent p) (centralIdempotent p) := by
  have he := isSA_centralIdempotent p
  have hee := centralIdempotent_mul_self p
  have hc := centralIdempotent_mul_comm p (jucysMurphy n j)
  refine (pairing_self_le S ((isSA_jucysMurphy j).mul he hc) he hee
    (by rw [mul_assoc, hee]) (by rw [← mul_assoc, ← hc, mul_assoc, hee])).trans ?_
  rw [← mul_assoc, mul_assoc (jucysMurphy n j) (centralIdempotent p), ← hc, ← mul_assoc,
    mul_assoc _ (centralIdempotent p), hee, ← sq]
  exact pairing_jucysMurphy_sq_le S p hC j

end Lieb.Tableau
