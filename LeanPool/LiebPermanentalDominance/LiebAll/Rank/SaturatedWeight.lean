/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedMass
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.SaturatedDimension

/-! # Computing the cost of conditioning on a full row -/
open Finset Lieb Lieb.SWD Lieb.Durfee
namespace LiebAll.Rank

/-- The cost of a strip after the filtered adjustment of its reflected factors. -/
@[expose] public def filteredCost (q : ℕ) (S : Finset (ℕ × ℕ)) : ℚ :=
  1 / ((3*q-1-S.card : ℕ) : ℚ) *
    ∏ x ∈ S, (((q : ℚ) - 1 - boxContent x) / ((q : ℚ) - boxContent x))

private noncomputable def cellFactor (q : ℕ) (x : ℕ × ℕ) : ℝ :=
  if x.1 = 0 then 1 else ((q : ℝ) - boxContent x) / ((q : ℝ) - 1 - boxContent x)

private noncomputable def shapeFactor (q : ℕ) (γ : YoungDiagram) :=
  ∏ x ∈ γ.cells, cellFactor q x

private theorem shapeFactor_pos {q : ℕ} {γ : YoungDiagram} (hw : γ.rowLen 0 = q) :
    0 < shapeFactor q γ := by
  refine prod_pos fun x hx => ?_
  obtain ⟨i,j⟩ := x
  have h := (YoungDiagram.mem_iff_lt_rowLen.mp hx).trans_le
    ((γ.rowLen_anti 0 i (Nat.zero_le _)).trans hw.le)
  unfold cellFactor
  split
  · exact one_pos
  next hi =>
    simp only [boxContent] at *
    apply div_pos
    · exact_mod_cast (by omega : (0 : ℤ) < q - ((j : ℤ)-i))
    exact_mod_cast (by omega : (0 : ℤ) < q - 1 - ((j : ℤ)-i))

private theorem rowFactor (q i k : ℕ) (hk : k ≤ q) :
    ∏ j ∈ range k, cellFactor q (i+1,j) =
      ((q+i+1 : ℕ) : ℝ) / ((q+i+1-k : ℕ) : ℝ) := by
  induction k with
  | zero => simp only [range_zero, prod_empty, Nat.sub_zero]; exact (div_self (by positivity)).symm
  | succ k ih =>
    rw [prod_range_succ, ih (by omega)]
    have he : cellFactor q (i+1,k) =
        ((q+i+1-k : ℕ) : ℝ) / ((q+i+1-(k+1) : ℕ) : ℝ) := by
      simp only [cellFactor, Nat.succ_ne_zero, ↓reduceIte, boxContent]
      rw [Nat.cast_sub (by omega : k ≤ q+i+1), Nat.cast_sub (by omega : k+1 ≤ q+i+1)]
      push_cast
      congr 1 <;> ring
    rw [he, div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

private theorem shapeFactor_rows {n q : ℕ} {γ : YoungDiagram}
    (hc : γ.colLen 0 ≤ n + 1) (hw : γ.rowLen 0 = q) :
    shapeFactor q γ =
      ∏ i : Fin n, ((q+i.val+1 : ℕ) : ℝ) / ((q+i.val+1-γ.rowLen (i.val+1) : ℕ) : ℝ) := by
  rw [shapeFactor, YoungAux.prod_cells γ hc, prod_range_succ']
  simp only [show ∀ j, cellFactor q (0,j) = 1 by simp [cellFactor], prod_const_one, mul_one]
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun i _ => rowFactor q i _ ?_
  exact (γ.rowLen_anti 0 _ (Nat.zero_le _)).trans hw.le

private theorem shapeFactor_remove {q : ℕ} {γ : YoungDiagram}
    (hw : γ.rowLen 0 = q) (hw' : γ.rowLen 1 = q)
    {S : Finset (ℕ × ℕ)} (hs : IsLegalRemoval γ S) :
    shapeFactor q (removeDiag γ S) = shapeFactor q γ *
      ∏ x ∈ S, (((q : ℝ) - 1 - boxContent x) / ((q : ℝ) - boxContent x)) := by
  let δ := removeDiag γ S
  have hsub := YoungDiagram.cells_subset_iff.mpr (isHorizStripOver_removeDiag hs).1
  have he : (∏ x ∈ S, cellFactor q x) * shapeFactor q δ = shapeFactor q γ := by
    unfold shapeFactor δ
    rw [← prod_sdiff hsub, sdiff_removeDiag_cells hs]
  have hp : (∏ x ∈ S, cellFactor q x) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact (shapeFactor_pos hw).ne he
  rw [← he]
  have hinv : (∏ x ∈ S, (((q : ℝ)-1-boxContent x) / ((q : ℝ)-boxContent x))) =
      (∏ x ∈ S, cellFactor q x)⁻¹ := by
    rw [← prod_inv_distrib]
    refine prod_congr rfl fun x hx => ?_
    obtain ⟨i,j⟩ := x
    rw [← sdiff_removeDiag_cells hs, mem_sdiff, YoungDiagram.mem_cells,
      YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen] at hx
    have hi : i ≠ 0 := by
      rintro rfl
      rw [removeDiag_width hw hw' hs, hw] at hx
      exact hx.2 hx.1
    simp [cellFactor, hi]
  rw [hinv, mul_comm (_ * _) _, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

/-- The shape-dependent real scale for the filtered cost estimate. -/
public noncomputable def costScale (n : ℕ) (γ : YoungDiagram) :=
  ((n+1 : ℕ) : ℝ) * (∏ i : Fin n, ((i.val+1 : ℕ) : ℝ) / ((n+2+i.val+1 : ℕ) : ℝ)) *
    shapeFactor (n+2) γ

public theorem conditioned_cost {n s : ℕ} {γ : YoungDiagram} (hsize : γ.card = s)
    (hc : γ.colLen 0 < n + 2) (hw : γ.rowLen 0 = n + 2) (hw' : γ.rowLen 1 = n + 2)
    {S : Finset (ℕ × ℕ)} (hs : IsLegalRemoval γ S) :
    minFraction (dualStripDiag γ s (n+2) S) (n+1) =
      costScale n γ * (filteredCost (n+2) S : ℝ) := by
  let δ := removeDiag γ S
  let ν := dualStripDiag γ s (n+2) S
  have hqs : n+2 ≤ s := by
    have := removeDiag_card (isLegalRemoval_fullStrip γ)
    rw [card_fullStrip, hw, hsize] at this
    omega
  have hδ := removeDiag_width hw hw' hs
  have hδc : δ.colLen 0 ≤ n+1 := by
    rw [← YoungAux.rowLen_eq_zero_iff]
    exact Nat.eq_zero_of_le_zero ((YoungAux.rowLen_le_of_le
      (isHorizStripOver_removeDiag hs).1 _).trans
      ((YoungAux.rowLen_eq_zero_iff _ _).mpr (by omega)).le)
  have hi := (card_le_rowLen_of_isLegalRemoval hs).trans hw.le
  have hlast : ν.rowLen (n+1) = s-(n+2) := by simp [ν,dualStripDiag_rowLen,hδ]
  have hfirst : ν.rowLen 0 + (n+1) - ν.rowLen (n+1) = 3*(n+2)-1-S.card := by
    rw [hlast]
    simp only [ν, dualStripDiag_rowLen, Nat.zero_lt_succ, ↓reduceIte]
    omega
  have hmid : ∀ i : Fin n, ν.rowLen i.rev.succ + (n+1-i.rev.succ.val) - ν.rowLen (n+1) =
      n+2+i.val+1-δ.rowLen (i.val+1) := by
    intro i
    have hrev : n+1-i.rev.succ.val = i.val+1 := by simp [Fin.val_rev]; omega
    rw [Fin.val_succ] at hrev
    have hle := (δ.rowLen_anti 0 (i.val+1) (Nat.zero_le _)).trans hδ.le
    rw [hlast]
    simp only [ν,dualStripDiag_rowLen, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
    rw [ite_eq_left (by omega), show n+2-1-(i.rev.val+1) = i.val+1 by omega]
    change s - δ.rowLen (i.val+1) + _ - _ = _
    omega
  change minFraction ν (n+1) = _
  have he : minFraction ν (n+1) = ((n+1 : ℕ) : ℝ) / ((3*(n+2)-1-S.card : ℕ) : ℝ) *
      ((∏ i : Fin n, ((i.val+1 : ℕ) : ℝ) / ((n+2+i.val+1 : ℕ) : ℝ)) *
        shapeFactor (n+2) δ) := by
    rw [minFraction, Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, hfirst]
    congr 1
    rw [shapeFactor_rows hδc hδ, ← prod_mul_distrib]
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    have he' := hmid i.rev
    rw [Fin.rev_rev] at he'
    change _ = ((i.rev.val+1 : ℕ) : ℝ) / _ * _
    rw [he', div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      show n+1-i.succ.val = i.rev.val+1 by simp [Fin.val_rev]; omega]
    rfl
  rw [he, shapeFactor_remove hw hw' hs]
  simp only [costScale,filteredCost,Rat.cast_mul,Rat.cast_prod,Rat.cast_div,Rat.cast_sub,
    Rat.cast_one,Rat.cast_natCast,Rat.cast_intCast]
  ring

public theorem costScale_pos {n : ℕ} {γ : YoungDiagram} (hw : γ.rowLen 0 = n + 2) :
    0 < costScale n γ := by
  refine mul_pos (mul_pos (by positivity) (prod_pos fun i _ => ?_)) (shapeFactor_pos hw)
  positivity

end LiebAll.Rank
