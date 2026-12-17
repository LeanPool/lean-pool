/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddShift

/-! # Every positive deficit is paid for by one omitted content -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

/-- The unpaid part of the first Newton charge relative to six times the mixed gap. -/
@[expose] def deficit (q : ℕ) (Y : Finset (ℕ × ℕ)) : ℚ :=
  newtonCoeff q 1 Y - 6 * mixedGap q 10 Y

variable {q : ℕ} {γ : YoungDiagram} {Y : Finset (ℕ × ℕ)}

theorem odd_bad (hq : q = 11 ∨ q = 13) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hd : 0 < deficit q Y) :
    Y.card = q-1 ∧ deficit q Y ≤ badCost q (Y.image (shift q)) ∧
      oddLeaf q (Y.image (shift q)) = true := by
  have hr : 10 < q := by omega
  let S := Y.image (shift q)
  have hs : S.card = Y.card := card_image_of_injOn (shift_inj hr hc hw hy)
  have hi : S.card ≤ q := hs.le.trans ((card_le_rowLen_of_isLegalRemoval hy).trans hw)
  have hb := shift_bounds hr hc hw hy
  have ha := newton_le_sum hr hc hw hy
  have hg := mixedGap_shift hr hc hw hy
  have hk : S.card = q-1 := by
    by_contra h
    have h' := List.all_eq_true.mp (other_odd hq) S.card (List.mem_range.mpr (by omega))
    simp only [h, decide_false, Bool.false_or] at h'
    have hm := corner_bound h' (by decide) (by decide) hi hb
    rw [← hg] at hm
    unfold deficit at hd
    push_cast at hm
    linarith only [ha,hm,hd]
  have hgap : mixedGap q 10 Y = evals S (10+q) / up 10 S.card -
      evals S 0 / down q S.card := by
    have he : Even S.card := Nat.even_iff.mpr (by omega)
    rw [hg, he.neg_one_pow, one_mul]
    simp only [evals, S, Nat.cast_zero, zero_add]
  have hbd : deficit q Y ≤ badCost q S := by
    rw [deficit, badCost, hgap]
    exact sub_le_sub ha le_rfl
  refine ⟨hs.symm.trans hk,hbd,?_⟩
  have ht : oddTree q (oddLeaf q) = true := by
    rcases hq with rfl | rfl
    · exact tree_eleven
    exact tree_thirteen
  apply (odd_tree_bound hk hb ht).resolve_left
  intro h
  rw [← hgap] at h
  unfold deficit at hd
  linarith only [ha,h,hd]

theorem odd_bound (hq : q = 11 ∨ q = 13) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q)
    (hy : IsLegalRemoval γ Y) (hd : 0 < deficit q Y) :
    let Z := fullStrip γ
    let T := Z.image (shift q)
    γ.rowLen 0 = q ∧ Y.card = q-1 ∧
    ∃ (u : ℕ × ℕ) (X : Finset (ℕ × ℕ)),
      Z \ Y = {u} ∧ IsLegalRemoval γ X ∧ X.card = 1 ∧ X ⊆ Y ∧
      0 < sliceWeight X Y ∧ 0 ≤ stripGain q X Y Z ∧
      deficit q Y ≤ share (position T (shift q u)) * stripGain q X Y Z *
        markedContractionFactor q Y Y := by
  intro Z T
  obtain ⟨hk,hbd,hleaf⟩ := odd_bad hq hc hw hy hd
  have hr : 10 < q := by omega
  have hz := isLegalRemoval_fullStrip γ
  have hs : Y ⊆ Z := subset_fullStrip_of_isLegalRemoval hy
  have hi := shift_inj hr hc hw hz
  let S := Y.image (shift q)
  rw [oddLeaf, Bool.or_eq_true] at hleaf
  have hc' := (hleaf.resolve_left fun h => (hd.trans_le hbd).not_ge (of_decide_eq_true h))
  rw [Bool.and_eq_true] at hc'
  obtain ⟨hh,ht⟩ := hc'
  obtain ⟨hmem,hpos⟩ := of_decide_eq_true hh
  obtain ⟨x,hx,hxe⟩ := mem_image.mp hmem
  have hX : ({x} : Finset _).image (shift q) = {2*q-2} := by rw [image_singleton, hxe]
  have heq : γ.rowLen 0 = q := by
    have hspec := shift_spec hr hc hw hy x hx
    obtain ⟨j,hj,hje⟩ := mem_image.mp (hs hx)
    have hrow := mem_range.mp hj
    rw [hxe] at hspec
    rw [← hje] at hspec
    unfold boxContent at hspec
    omega
  have hcard : (Z \ Y).card = 1 := by
    rw [card_sdiff_of_subset hs, card_fullStrip, heq, hk]
    omega
  obtain ⟨u,hu⟩ := card_eq_one.mp hcard
  have hmu : u ∈ Z \ Y := by rw [hu]; simp
  obtain ⟨huz,huy⟩ := mem_sdiff.mp hmu
  have hu' : shift q u ∉ S := by
    intro h
    obtain ⟨v,hv,hvu⟩ := mem_image.mp h
    exact huy (hi (hs hv) huz hvu ▸ hv)
  have htu := shift_spec hr hc hw hz u huz
  have hts : insert (shift q u) S = T := by
    have hzu : insert u Y = Z := by
      rw [← singleton_union, ← hu, sdiff_union_of_subset hs]
    unfold S T
    rw [← image_insert, hzu]
  have hall := of_decide_eq_true (List.all_eq_true.mp ht (shift q u)
    (List.mem_range.mpr (by omega)))
  rw [hts] at hall
  have ho := ((hall.resolve_left (by omega)).resolve_left hu').resolve_left
    (sw_ne_zero hr hc heq hy)
  have hxy := singleton_subset_iff.mpr hx
  rw [← hX, sw_shift hr hc hw hy hxy] at hpos
  refine ⟨heq,hk,u,{x},hu,singleton_legal hy hxy hpos,card_singleton _,hxy,hpos,?_⟩
  rw [oddGain_shift hr hc hw hy hxy hX, ownFactor_shift hr hc hw hy hk] at ho
  exact ⟨ho.1,hbd.trans ho.2⟩

end LiebAll.Rank
