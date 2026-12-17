/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TiltClasses
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TiltGain

/-! # Product certificates at width fourteen and height eleven -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem tilt_payment {γ : YoungDiagram}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 14) :
    (newtonCoeff 14 3 (fullStrip γ) : ℝ) / 608 + (newtonCoeff 14 5 (fullStrip γ) : ℝ) / 134000 ≤
      (mixedGap 14 10 (fullStrip γ) : ℝ) +
        sharedSchmidtGain 14 3 (fullStrip γ) / 608 +
        sharedSchmidtGain 14 5 (fullStrip γ) / 134000 := by
  let S := fullStrip γ
  let T := S.image (shift 14)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj (by decide) hc hw.le hs
  have hS : S.card = 14 := (card_fullStrip γ).trans hw
  have hT : T.card = 14 := (card_image_of_injOn hj).trans hS
  have hsub : T ⊆ Icc 4 26 :=
    fun t ht => mem_Icc.mpr (shift_bounds (by decide) hc hw.le hs t ht)
  obtain ⟨l,h,U,s,c,t,a,b,u,d,e,ht,hi,hf,ht',ha,hb,hu,hd,he,hK,hM,hh⟩ :=
    tilt_classes T (empty_subset _) (sdiff_subset.trans hsub) hT
  let K := tiltCap s 3 t a b U (Icc l h)
  let M := tiltCap s 5 u d e U (Icc l h)
  let H := high14 T
  let L := low14 T
  let W := slope s T
  change L - c*H ≤ ((Nat.choose 14 3 : ℚ)/K/608 + (Nat.choose 14 5 : ℚ)/M/134000) * W at hh
  have hcost := pair_full_bound (d := 608) (e := 134000) ht hi hT hf
  have hgap : mixedGap 14 10 S = H-L := by
    rw [mixedGap_shift (by decide) hc hw.le hs, hT, (by decide : Even 14).neg_one_pow, one_mul]
    rfl
  have h₁ : newtonCoeff 14 3 S / 608 + newtonCoeff 14 5 S / 134000 ≤
      mixedGap 14 10 S + (Nat.choose 14 3 : ℚ)/K*W/608 + (Nat.choose 14 5 : ℚ)/M*W/134000 := by
    rw [hgap, ← pairCost_eq 608 134000 (by decide) hc hw.le hs, hS]
    change pairCost 14 608 134000 14 (evals T) ≤ _
    change pairCost 14 608 134000 14 (evals T) ≤ (1-c)*H at hcost
    linear_combination hcost + hh
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr h₁
  have hg := tiltGain_le hc hw (Or.inl rfl) ht' ha hb ht hi hK
  have hg' := tiltGain_le hc hw (Or.inr rfl) hu hd he ht hi hM
  change (((Nat.choose 14 3 : ℚ)/K*W : ℚ) : ℝ) ≤ _ at hg
  change (((Nat.choose 14 5 : ℚ)/M*W : ℚ) : ℝ) ≤ _ at hg'
  push_cast at h₂ hg hg'
  unfold S at h₂
  linear_combination h₂ + hg/608 + hg'/134000

theorem proper_10_14 : properCheck 14 10 10 = true := by decide +kernel

theorem fourteen (γ : YoungDiagram) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 14) :
    ∃ cert : ProductTypeCert 14, ProductTypeCertValid 14 10 γ cert := by
  rcases hw.eq_or_lt with heq | hlt
  · refine ⟨[(.sharedSchmidt 3, 1 / 608), (.sharedSchmidt 5, 1 / 134000)], ?_, ?_⟩
    · intro p h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨by norm_num, by decide, by decide, heq⟩
    intro S hs _ hi
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      productTermEval, productPriceCol, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]
    rcases hi.eq_or_lt with h | h
    · rw [eq_fullStrip_of_card_eq hs (h.trans heq.symm), ite_eq_left rfl, ite_eq_left rfl]
      linear_combination tilt_payment hc heq
    · have hne' : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, heq] at h; omega
      simp only [hne', ite_false, sub_zero]
      have h₂ := Rat.cast_le (K := ℝ) |>.mpr (pair_proper_bound
        (by decide) pairProper_fourteen hc hw hs h)
      push_cast at h₂
      linear_combination h₂
  refine ⟨[], by simp, fun S hs _ _ => ?_⟩
  simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
  exact (proper_price (by decide) hc hw hs (by decide) (by decide) proper_10_14
    ((card_le_rowLen_of_isLegalRemoval hs).trans_lt hlt)).1

end LiebAll.Rank
