/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Derangement.DerangementBound
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.Field

/-!
# Character second moments by support

In the support decomposition the factor counting embeddings is
the falling factorial, so a moment at any later order bounds the mass at small support.
-/

public section

namespace Lieb.Tableau

open Equiv Finset

variable {n k l : ℕ}

/-- Sum of the squared contents of the boxes of a partition. -/
@[expose] noncomputable def contentSq (p : Nat.Partition n) : ℝ :=
  ∑ x ∈ (YoungDiagram.ofPartition p).cells, ((x.2 : ℝ) - x.1) ^ 2

/-- The sum of the squared normalized character on the first `k` letters. -/
@[expose] noncomputable def moment (p : Nat.Partition n) (hk : k ≤ n) : ℝ :=
  ∑ σ : Perm (Fin k), ‖spechtChar p (embedPerm hk σ) / spechtChar p 1‖ ^ 2

/-- The contribution of derangements to the normalized character second moment
on the first `l` letters, divided by `l!`. -/
@[expose] noncomputable def supportMass (p : Nat.Partition n) (hl : l ≤ n) : ℝ :=
  (l.factorial : ℝ)⁻¹ *
    ∑ σ ∈ fpfPerms l, ‖spechtChar p (embedPerm hl σ) / spechtChar p 1‖ ^ 2

theorem moment_nonneg (p : Nat.Partition n) (hk : k ≤ n) : 0 ≤ moment p hk :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem supportMass_nonneg (p : Nat.Partition n) (hl : l ≤ n) : 0 ≤ supportMass p hl :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem moment_zero (p : Nat.Partition n) : moment p (Nat.zero_le n) = 1 := by
  rw [moment, Fintype.sum_unique, show (default : Perm (Fin 0)) = 1 from Subsingleton.elim _ _,
    embedPerm_one, div_self (spechtChar_one_ne_zero' p), norm_one, one_pow]

theorem moment_eq_skew (p : Nat.Partition n) (hk : k ≤ n) :
    moment p hk = (k.factorial : ℝ) *
      ∑ q : Nat.Partition k, ((skewSYTCount (YoungDiagram.ofPartition p)
        (YoungDiagram.ofPartition q) : ℝ) / sytCount (YoungDiagram.ofPartition p)) ^ 2 := by
  simp only [moment, norm_div, norm_spechtChar_one, div_pow, ← Finset.sum_div]
  rw [← sum_norm_sq_spechtChar_embedPerm hk p, ← mul_div_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)), one_mul]

theorem moment_self (p : Nat.Partition n) :
    moment p le_rfl = (n.factorial : ℝ) / (sytCount (YoungDiagram.ofPartition p) : ℝ) ^ 2 := by
  simp only [moment, embedPerm_refl, norm_div, norm_spechtChar_one, div_pow, ← Finset.sum_div]
  congr 1
  have h := sum_spechtChar_mul_spechtChar_inv p p
  rw [ite_eq_left rfl] at h
  have hsq : ∀ σ, spechtChar p σ * spechtChar p σ⁻¹ =
      ((‖spechtChar p σ‖ ^ 2 : ℝ) : ℂ) := by
    intro σ
    rw [spechtChar_inv, ← Complex.re_add_im (spechtChar p σ), spechtChar_im_eq_zero]
    simp [Complex.norm_real, sq]
  simp_rw [hsq] at h
  exact_mod_cast h

theorem sum_support_eq (p : Nat.Partition n) (hk : k ≤ n) (hl : l ≤ k) :
    ∑ σ ∈ suppPerms k l, ‖spechtChar p (embedPerm hk σ) / spechtChar p 1‖ ^ 2 =
      (k.descFactorial l : ℝ) * supportMass p (hl.trans hk) := by
  have h := sum_embedding_fpf_eq (k := l) (n := k)
    (fun σ => ‖spechtChar p (embedPerm hk σ) / spechtChar p 1‖ ^ 2)
  have hχ : ∀ (f : Fin l ↪ Fin k) (π : Perm (Fin l)),
      spechtChar p (embedPerm hk (π.viaFintypeEmbedding f)) =
        spechtChar p (embedPerm (hl.trans hk) π) := by
    intro f π
    obtain ⟨c, hc⟩ := isConj_iff.1 (isConj_viaFintypeEmbedding_embedPerm hl π f)
    rw [← embedPerm_embedPerm hl hk, ← hc, spechtChar_embedPerm_conj]
  simp only [hχ, Finset.sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [supportMass, mul_left_comm, h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2
    (Nat.factorial_ne_zero l))]

theorem moment_eq_sum_supportMass (p : Nat.Partition n) (hk : k ≤ n) :
    moment p hk = ∑ i : Fin (k + 1), (k.descFactorial i : ℝ) *
      supportMass p ((Nat.le_of_lt_succ i.isLt).trans hk) := by
  let f : Perm (Fin k) → Fin (k + 1) := fun σ => ⟨σ.support.card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩
  unfold moment
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_support_eq p hk (Nat.le_of_lt_succ i.isLt)]
  congr 1
  ext σ
  simp only [mem_filter, f, Fin.ext_iff]

theorem supportMass_le (p : Nat.Partition n) (hk : k ≤ n) (hl : l ≤ k) (hpos : 0 < l) :
    supportMass p (hl.trans hk) ≤ (moment p hk - 1) / (k.descFactorial l : ℝ) := by
  let f := fun σ : Perm (Fin k) => ‖spechtChar p (embedPerm hk σ) / spechtChar p 1‖ ^ 2
  have h1 : (1 : Perm (Fin k)) ∉ suppPerms k l := by simp [suppPerms, hpos.ne]
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert (1 : Perm (Fin k)) (suppPerms k l)))
    (f := f) (fun _ _ _ => sq_nonneg _)
  rw [sum_insert h1, show f 1 = 1 by
    unfold f
    rw [embedPerm_one, div_self (spechtChar_one_ne_zero' p),
      norm_one, one_pow]] at h
  rw [le_div_iff₀ (Nat.cast_pos.2 (Nat.descFactorial_pos.2 hl)), mul_comm, ← sum_support_eq p hk hl,
    le_sub_iff_add_le', moment]
  exact h

end Lieb.Tableau
