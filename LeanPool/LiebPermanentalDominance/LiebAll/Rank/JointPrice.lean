/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointMass
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Jensen
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.JointSpectator
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddCompare
import all LeanPool.LiebPermanentalDominance.Lieb.Durfee.ProductInputSoundness

/-! # Cancelling the Specht dimensions in the joint comparison -/
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee Lieb.SWD Lieb.Durfee.HD7 Matrix
open scoped ComplexOrder

variable {s n i k : ℕ} {γ : Nat.Partition s}
    {a : (Fin s → Fin (n + 2)) → ℂ} {w : (Fin (n + 2) → Fin (n + 2)) → ℂ}
    {J S : Finset (ℕ × ℕ)}

/-- The tip weight of a mark inside the full strip at the diagram's width. -/
public def stripPrice (α : YoungDiagram) (J : Finset (ℕ × ℕ)) : ℚ :=
  tipWeight (α.rowLen 0) J (fullStrip α)

private theorem price_char
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hk : J.card = k)
    (μ : Nat.Partition (s - k)) (hμ : YoungDiagram.ofPartition μ =
      removeDiag (YoungDiagram.ofPartition γ) J) :
    spechtChar μ 1 = (stripPrice (YoungDiagram.ofPartition γ) J : ℂ) / s.descFactorial k *
      spechtChar γ 1 := by
  rw [sliceWeight_spechtChar γ μ rfl hJ hk hμ]
  simp only [stripPrice, tipWeight, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
    Rat.cast_natCast, Rat.cast_intCast]

public theorem price_pos (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) :
    0 < stripPrice (YoungDiagram.ofPartition γ) J := by
  obtain ⟨μ,hμ⟩ := shape_from_strip (YoungDiagram.card_ofPartition γ) hJ rfl
  have hh := price_char hJ rfl μ hμ
  have hn : stripPrice (YoungDiagram.ofPartition γ) J ≠ 0 := by
    intro he
    rw [he,Rat.cast_zero,zero_div,zero_mul] at hh
    exact spechtChar_one_ne_zero' μ hh
  apply lt_of_le_of_ne _ hn.symm
  have hz := isLegalRemoval_fullStrip (YoungDiagram.ofPartition γ)
  apply mul_nonneg (Rat.cast_nonneg.mp
    (slice_nonneg (boxContent_injOn_of_isLegalRemoval hz) (subset_fullStrip_of_isLegalRemoval hJ)))
  refine prod_nonneg fun x hx => ?_
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (subset_fullStrip_of_isLegalRemoval hJ hx)
  have := mem_range.mp hj
  exact_mod_cast (by unfold boxContent; omega :
    (0 : ℤ) ≤ ((YoungDiagram.ofPartition γ).rowLen 0 : ℤ) -
      boxContent ((YoungDiagram.ofPartition γ).colLen j - 1,j))

private theorem price_ratio
    (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S) (hi : S.card = i)
    (δ : Nat.Partition (s - i)) (hδ : YoungDiagram.ofPartition δ =
      removeDiag (YoungDiagram.ofPartition γ) S)
    (hJ : IsLegalRemoval (YoungDiagram.ofPartition γ) J) (hk : J.card = k)
    (μ : Nat.Partition (s - k)) (hμ : YoungDiagram.ofPartition μ =
      removeDiag (YoungDiagram.ofPartition γ) J)
    :
    spechtChar δ 1 / spechtChar μ 1 =
      ((((stripPrice (YoungDiagram.ofPartition γ) S : ℝ) / s.descFactorial i /
          ((stripPrice (YoungDiagram.ofPartition γ) J : ℝ) / s.descFactorial k)) : ℝ) : ℂ) := by
  rw [price_char hS hi δ hδ,price_char hJ hk μ hμ, mul_div_mul_right _ _
    (spechtChar_one_ne_zero' γ)]
  push_cast
  rfl

private theorem real_payment {ι : Type} [Fintype ι] {B X P d e c u v : ℝ} (J Y g : ι → ℝ)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (he : 0 < e)
    (hJ : ∀ j, 0 < J j)
    (h : B * B * (c * X / (d * u)) ≤
      v * ∑ j, g j * (P / d / (J j / e)) * (c * Y j / (e * v))) :
    B^2 * X ≤ u * ∑ j, g j * (P/J j) * Y j := by
  apply le_of_mul_le_mul_left _ (show 0 < c / (d*u) by positivity)
  refine le_trans (le_of_eq (by ring : c/(d*u) * (B^2*X) = B*B*(c*X/(d*u)))) (h.trans_eq ?_)
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := hJ j
  field_simp

public theorem joint_price
    (hc : (YoungDiagram.ofPartition γ).colLen 0 < n + 2)
    (hw : (YoungDiagram.ofPartition γ).rowLen 0 ≤ n + 2)
    (ha : centralProj (d := n + 2) γ *ᵥ a = a) (hp : IsSymProd w)
    (hS : IsLegalRemoval (YoungDiagram.ofPartition γ) S) (hk : k ≤ S.card)
    (β : Finset (ℕ × ℕ) → ℝ) :
    let α := YoungDiagram.ofPartition γ
    let L := marks α S k
    let p := fun J => (sliceWeight J S : ℝ) / S.card.choose k
    (∑ J ∈ L, β J * p J)^2 * pool γ a w S ≤
      ((n+2).choose S.card : ℝ) * ∑ J ∈ L, β J ^ 2 * p J *
        ((stripPrice α S : ℝ) / stripPrice α J) * pool γ a w J := by
  intro α L p
  have hs : S.card ≤ s := by
    have := removeDiag_card hS
    rw [YoungDiagram.card_ofPartition] at this
    omega
  have hq := (card_le_rowLen_of_isLegalRemoval hS).trans hw
  obtain ⟨δ,hδ⟩ := shape_from_strip (YoungDiagram.card_ofPartition γ) hS rfl
  obtain ⟨μ,hi,hμ⟩ := marks_shape γ S k
  have hh : IsHorizStripOver (YoungDiagram.ofPartition δ) α := by
    rw [hδ]; exact isHorizStripOver_removeDiag hS
  have hb (j : L) : YoungDiagram.ofPartition δ ≤ YoungDiagram.ofPartition (μ j) := by
    rw [hδ,hμ,← YoungDiagram.cells_subset_iff,removeDiag_cells hS,removeDiag_cells
      (marks_mem.mp j.property).2]
    exact sdiff_subset_sdiff Subset.rfl (marks_mem.mp j.property).1.1
  have hm (j : L) : YoungDiagram.ofPartition (μ j) ≤ α := by
    rw [hμ]; exact (isHorizStripOver_removeDiag (marks_mem.mp j.property).2).1
  have h := joint_spectator hk hs hq γ δ μ hi hh hb hm a ha w hp (fun j => β j)
  dsimp only at h
  have e (j : L) := (marks_mem.mp j.property).2
  have ej (j : L) := (marks_mem.mp j.property).1.2
  have ep (j : L) := price_ratio hS rfl δ hδ (e j) (ej j) (μ j) (hμ j)
  have ev (j : L) := paid_value hc hw ha (isSymT_of_isSymProd hp) (e j) (ej j)
    (hk.trans hs) (hk.trans hq) (μ j) (hμ j)
  have es (j : L) : α.cells \ (YoungDiagram.ofPartition (μ j)).cells = j := by
    rw [hμ]; exact sdiff_removeDiag_cells (e j)
  unfold α at es
  rw [paid_value hc hw ha (isSymT_of_isSymProd hp) hS rfl hs hq δ hδ] at h
  have et : α.cells \ (YoungDiagram.ofPartition δ).cells = S := by
    rw [hδ]; exact sdiff_removeDiag_cells hS
  unfold α at et
  simp only [es,et,ep,ev,Rat.cast_div,Rat.cast_natCast,← Complex.ofReal_ratCast,
    ← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.star_def,Complex.conj_ofReal,Complex.real_le_real] at h
  conv_lhs => rw [← sum_attach,Finset.attach_eq_univ]
  conv_rhs => rw [← sum_attach,Finset.attach_eq_univ]
  refine real_payment (fun j : L => (stripPrice α j : ℝ)) (fun j => pool γ a w j)
    (fun j => β j ^ 2 * p j) (c := (((n+1).factorial : ℝ)^s)⁻¹)
    (d := s.descFactorial S.card) (e := s.descFactorial k) (v := (n+2).choose k)
    (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hq))
    (Nat.cast_pos.mpr (Nat.choose_pos (hk.trans hq))) (Nat.cast_pos.mpr
      (Nat.descFactorial_pos.mpr hs))
    (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (hk.trans hs)))
    (fun j => Rat.cast_pos.mpr (price_pos (e j))) ?_
  simpa only [p,α,L,pow_two,mul_assoc,Finset.attach_eq_univ] using h

end LiebAll.Rank
