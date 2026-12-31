/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Weyl
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddCompare
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddMass
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness.TensorContractions

/-! # The mass available to a family of marks -/


namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix
open scoped ComplexOrder

open scoped Classical in
/-- The size-k subsets of a candidate strip that are legal horizontal removals. -/
public noncomputable def marks (γ : YoungDiagram) (T : Finset (ℕ × ℕ)) (k : ℕ) :=
  (T.powersetCard k).filter (IsLegalRemoval γ)

open scoped Classical in
public theorem marks_mem {γ : YoungDiagram} {J T : Finset (ℕ × ℕ)} {k : ℕ} :
    J ∈ marks γ T k ↔ (J ⊆ T ∧ J.card = k) ∧ IsLegalRemoval γ J := by
  simp only [marks,mem_filter,mem_powersetCard]

variable {s n k : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}
    {J T : Finset (ℕ × ℕ)}

open scoped Classical in
/-- The sector mass pooled over the legal removals contributing to a fixed mark. -/
public noncomputable def pool (γ : Nat.Partition s) (a : (Fin s → Fin (n + 2)) → ℂ)
    (w : (Fin (n + 2) → Fin (n + 2)) → ℂ) (J : Finset (ℕ × ℕ)) : ℝ :=
  (∏ x ∈ J, (((n + 2 : ℕ) : ℝ) + boxContent x)) * sectorMass γ a w (markedContractionFactor (n +
    2) J)

open scoped Classical in
public theorem marks_shape (γ : Nat.Partition s) (T : Finset (ℕ × ℕ)) (k : ℕ) :
    ∃ μ : (marks (YoungDiagram.ofPartition γ) T k) → Nat.Partition (s - k),
      Function.Injective μ ∧ ∀ j, YoungDiagram.ofPartition (μ j) =
        removeDiag (YoungDiagram.ofPartition γ) j := by
  let L := marks (YoungDiagram.ofPartition γ) T k
  have hm (j : L) : (removeDiag (YoungDiagram.ofPartition γ) j).card = s-k := by
    obtain ⟨⟨_,hj⟩,hJ⟩ := marks_mem.mp j.property
    have hh := removeDiag_card hJ
    rw [YoungDiagram.card_ofPartition,hj] at hh
    omega
  let μ := fun j : L => (removeDiag (YoungDiagram.ofPartition γ) j).toPartition (hm j)
  have he (j : L) : YoungDiagram.ofPartition (μ j) = removeDiag (YoungDiagram.ofPartition γ) j :=
    YoungDiagram.ofPartition_toPartition (hm j)
  refine ⟨μ,?_,he⟩
  intro j u hu
  apply Subtype.ext
  have hh := congrArg YoungDiagram.ofPartition hu
  rw [he,he] at hh
  rw [← sdiff_removeDiag_cells (marks_mem.mp j.property).2,← sdiff_removeDiag_cells
    (marks_mem.mp u.property).2,hh]

open scoped Classical in
theorem marked_value
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymT w)
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hk : J.card = k)
    (hs : k ≤ s) (hq : k ≤ n + 2) (μ : Nat.Partition (s - k))
    (hμ : YoungDiagram.ofPartition μ = removeDiag (YoungDiagram.ofPartition γ) J) :
    (s.descFactorial k : ℂ) * ((n + 2).choose k : ℂ) * markedNormSq k hs hq μ a w =
      (((n+1).factorial : ℂ)^s)⁻¹ * (pool γ a w J : ℂ) := by
  subst k
  rw [mass_marked γ hc hw a ha w hp hJ hs hq μ hμ]
  simp [pool,mul_assoc]

open scoped Classical in
theorem paid_value
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymT w)
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hk : J.card = k)
    (hs : k ≤ s) (hq : k ≤ n + 2) (μ : Nat.Partition (s - k))
    (hμ : YoungDiagram.ofPartition μ = removeDiag (YoungDiagram.ofPartition γ) J) :
    markedNormSq k hs hq μ a w =
      (((((n+1).factorial : ℝ)^s)⁻¹ * pool γ a w J /
        ((s.descFactorial k : ℝ) * (n + 2).choose k) : ℝ) : ℂ) := by
  push_cast
  rw [eq_div_iff (by exact_mod_cast (mul_ne_zero (Nat.descFactorial_pos.mpr hs).ne'
    (Nat.choose_pos hq).ne')),mul_comm]
  exact marked_value hc hw ha hp hJ hk hs hq μ hμ

open scoped Classical in
public theorem pool_nonneg
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymT w)
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) : 0 ≤ pool γ a w J := by
  have hs : J.card ≤ s := by
    have hh := removeDiag_card hJ
    rw [YoungDiagram.card_ofPartition] at hh
    omega
  have hq := (card_le_rowLen_of_isLegalRemoval hJ).trans hw
  have hd : (removeDiag (YoungDiagram.ofPartition γ) J).card = s-J.card := by
    have hh := removeDiag_card hJ
    rw [YoungDiagram.card_ofPartition] at hh
    omega
  let μ := (removeDiag (YoungDiagram.ofPartition γ) J).toPartition hd
  have hh := markedNormSq_nonneg _ hs hq μ a w
  rw [paid_value hc hw ha hp hJ rfl hs hq μ (YoungDiagram.ofPartition_toPartition hd),
    Complex.zero_le_real] at hh
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hs))
    (Nat.cast_pos.mpr (Nat.choose_pos hq))),zero_mul] at hh
  exact nonneg_of_mul_nonneg_right hh (by positivity)

open scoped Classical in
public theorem sum_pool
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymT w)
    (T : Finset (ℕ × ℕ)) (hs : k ≤ s) (hq : k ≤ n + 2) :
    (∑ J ∈ marks (YoungDiagram.ofPartition γ) T k, pool γ a w J) ≤
      sectorMass γ a w (newtonCoeff (n + 2) k) := by
  obtain ⟨μ,hi,he⟩ := marks_shape γ T k
  have hh : mSumK k a w = (((n+1).factorial : ℂ)^s)⁻¹ *
      (sectorMass γ a w (newtonCoeff (n + 2) k) : ℂ) := by
    rw [mass_cast]
    exact mSumK_eq_sum_eigenW_newtonCoeff γ hc hw a ha w hp k hq
  apply le_of_mul_le_mul_left _ (show 0 < (((n+1).factorial : ℝ)^s)⁻¹ by positivity)
  apply Complex.real_le_real.mp
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_natCast, ← hh, mSumK_eq_mul_sum_markedNormSq hs hq a w hp,Nat.cast_mul,
    ← Finset.sum_attach,Complex.ofReal_sum,mul_sum]
  conv_rhs => rw [mul_sum]
  let f := fun u => (s.descFactorial k : ℂ) * ((n + 2).choose k : ℂ) * markedNormSq k hs hq u a w
  refine le_trans (b := ∑ u ∈ univ.image μ, f u) ?_ ?_
  · rw [sum_image hi.injOn]
    exact le_of_eq (sum_congr (by ext; simp) fun j _ =>
      (marked_value hc hw ha hp (marks_mem.mp j.property).2 (marks_mem.mp j.property).1.2 hs hq
          (μ j)
        (he j)).symm)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (markedNormSq_nonneg _ hs hq u a w)

end LiebAll.Rank
