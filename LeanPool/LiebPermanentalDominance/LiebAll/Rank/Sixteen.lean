/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Classes

/-! # Product certificates at width sixteen and height eleven -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem pair_payment {γ : YoungDiagram}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 16) :
    (newtonCoeff 16 3 (fullStrip γ) : ℝ) / 615 + (newtonCoeff 16 5 (fullStrip γ) : ℝ) / 125000 ≤
      (mixedGap 16 10 (fullStrip γ) : ℝ) +
        sharedSchmidtGain 16 3 (fullStrip γ) / 615 +
        sharedSchmidtGain 16 5 (fullStrip γ) / 125000 := by
  let S := fullStrip γ
  let T := S.image (shift 16)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj (by decide) hc hw.le hs
  have hS : S.card = 16 := (card_fullStrip γ).trans hw
  have hT : T.card = 16 := (card_image_of_injOn hj).trans hS
  have hsub : T ⊆ Icc 6 30 :=
    fun t ht => mem_Icc.mpr (shift_bounds (by decide) hc hw.le hs t ht)
  obtain ⟨l,h,U,c,a,b,d,e,ht,hi,hf,hc',ha,hb,hd,he,hK,hM,hcap⟩ :=
    all_classes T (empty_subset _) (sdiff_subset.trans hsub)
  let K := regionCap 16 10 3 a b U (Icc l h)
  let M := regionCap 16 10 5 d e U (Icc l h)
  let H := evals T 26 / up 10 16
  let L := (∏ x ∈ T, (x : ℚ)) / down 16 16
  let W := L^3/H^2
  have hp : 0 < H := div_pos (prod_pos fun _ _ => by positivity) (up_pos (by decide) 16)
  have hl : 0 ≤ L := by unfold L; positivity
  have hh : L - c*H ≤ ((Nat.choose 16 3 : ℚ)/K/615 + (Nat.choose 16 5 : ℚ)/M/125000) * W :=
    (quadratic_margin hl hp hc').trans (mul_le_mul_of_nonneg_right hcap (by positivity))
  have hcost := pair_full_bound (d := 615) (e := 125000) ht hi hT hf
  have hgap : mixedGap 16 10 S = H-L := by
    rw [mixedGap_shift (by decide) hc hw.le hs, hT, (by decide : Even 16).neg_one_pow, one_mul]
    rfl
  have h₁ : newtonCoeff 16 3 S / 615 + newtonCoeff 16 5 S / 125000 ≤
      mixedGap 16 10 S + (Nat.choose 16 3 : ℚ)/K*W/615 + (Nat.choose 16 5 : ℚ)/M*W/125000 := by
    rw [hgap, ← pairCost_eq 615 125000 (by decide) hc hw.le hs, hS]
    change pairCost 16 615 125000 16 (evals T) ≤ _
    change pairCost 16 615 125000 16 (evals T) ≤ (1-c)*H at hcost
    linear_combination hcost + hh
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr h₁
  have hg := region_gain (by decide) (by decide) hc hw ha hb hK ht hi
  have hg' := region_gain (by decide) (by decide) hc hw hd he hM ht hi
  change (((Nat.choose 16 3 : ℚ)/K*W : ℚ) : ℝ) ≤ _ at hg
  change (((Nat.choose 16 5 : ℚ)/M*W : ℚ) : ℝ) ≤ _ at hg'
  push_cast at h₂ hg hg'
  unfold S at h₂
  linear_combination h₂ + hg/615 + hg'/125000

theorem proper_10_16 : properCheck 16 10 10 = true := by decide +kernel

theorem sixteen (γ : YoungDiagram) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 16) :
    ∃ cert : ProductTypeCert 16, ProductTypeCertValid 16 10 γ cert := by
  rcases hw.eq_or_lt with heq | hlt
  · refine ⟨[(.sharedSchmidt 3, 1 / 615), (.sharedSchmidt 5, 1 / 125000)], ?_, ?_⟩
    · intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨by norm_num, by decide, by decide, heq⟩
    intro S hs _ hi
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      productTermEval, productPriceCol, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    rcases hi.eq_or_lt with h | h
    · rw [eq_fullStrip_of_card_eq hs (h.trans heq.symm), ite_eq_left rfl, ite_eq_left rfl]
      linear_combination pair_payment hc heq
    · have hne' : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, heq] at h; omega
      simp only [hne', ite_false, sub_zero]
      have h₂ := Rat.cast_le (K := ℝ) |>.mpr (pair_proper_bound
        (by decide) pairProper_eq hc hw hs h)
      push_cast at h₂
      linear_combination h₂
  refine ⟨[], by simp, fun S hs _ _ => ?_⟩
  simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
  exact (proper_price (by decide) hc hw hs (by decide) (by decide) proper_10_16
    ((card_le_rowLen_of_isLegalRemoval hs).trans_lt hlt)).1

end LiebAll.Rank
