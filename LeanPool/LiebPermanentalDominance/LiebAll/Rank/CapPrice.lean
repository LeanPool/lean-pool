/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Cost
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Envelope

/-! # A full-strip price from the multiplicative cap -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem cap_pay {S J : Finset ℕ} {q r D : ℕ}
    (hr : 0 < r) (hrq : r ≤ q) (hq : 3 ≤ q) (hD : 0 < D)
    (hs : S ⊆ Icc (q - r) (2 * q - 2)) (hj : J ⊆ S) (hc : J.card = 3) (hi : S.card = q)
    (hcost : 60 * 32 * q ^ 6 * up r q ≤ D * up (2 * q) q)
    (hcap : (27 / 256) * (60 / 59) ^ 3 * cap q r (Icc (q - r) (2 * q - 2)) * D ≤ (q.choose 3 : ℚ)) :
    third q (poly q S) / D ≤
      (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q - (∏ x ∈ S, (x : ℚ)) / down q q +
      ((q.choose 3 : ℚ) * (∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)) *
        ∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) / D := by
  let H := (∏ x ∈ S, (((r+q : ℕ) : ℚ) + x)) / up r q
  let L := (∏ x ∈ S, (x : ℚ)) / down q q
  have hb := fun x hx => (mem_Icc.mp (hs (show x ∈ S from hx))).2
  have hu := up_pos hr q
  have hl := high_ge hrq hi (fun x hx => (mem_Icc.mp (hs hx)).1)
  have hp : 0 < H := div_pos ((up_pos (by omega : 0 < 2*q) q).trans_le hl) hu
  have hd : 0 < (D : ℚ) := by positivity
  have he : third q (poly q S) / D ≤ H / 60 := by
    apply le_trans (div_le_div_of_nonneg_right (third_le hq hi hb) hd.le)
    unfold H
    have hco := Nat.cast_le (α := ℚ) |>.mpr hcost
    push_cast at hco
    field_simp
    linarith only [hco, mul_le_mul_of_nonneg_left hl hd.le]
  have hg := cap_le (r := r) hs hj hc hi hb
  dsimp only at hg
  have h := (margin_le (L := L) hp).trans (mul_le_mul_of_nonneg_left hg (by norm_num))
  have ht := mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ (∏ x ∈ S, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
      ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ) by positivity)
  refine he.trans ?_
  change H / 60 ≤ H - L + _
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  linarith only [ht, mul_le_mul_of_nonneg_right h hd.le]

theorem cap_price {q r D : ℕ} {γ : YoungDiagram}
    (hr : 0 < r) (hrq : r < q) (hq : 3 ≤ q) (hD : 0 < D) (he : Even q)
    (hcol : γ.colLen 0 ≤ r) (hrow : γ.rowLen 0 = q)
    (hcost : 60 * 32 * q ^ 6 * up r q ≤ D * up (2 * q) q)
    (hcap : (27 / 256) * (60 / 59) ^ 3 * cap q r (Icc (q - r) (2 * q - 2)) * D ≤ (q.choose 3 : ℚ)) :
    (newtonCoeff q 3 (fullStrip γ) : ℝ) / D ≤
      (mixedGap q r (fullStrip γ) : ℝ) + sharedSchmidtGain q 3 (fullStrip γ) / D := by
  let S := fullStrip γ
  let T := S.image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj hrq hcol hrow.le hs
  have hS : S.card = q := (card_fullStrip γ).trans hrow
  have hT : T.card = q := (card_image_of_injOn hj).trans hS
  have hsub : T ⊆ Icc (q-r) (2*q-2) :=
    fun t ht => mem_Icc.mpr (shift_bounds hrq hcol hrow.le hs t ht)
  let f (J : Finset ℕ) := ∏ x ∈ J, (2*q-2+1-x)
  obtain ⟨J, hJ, hmin⟩ := exists_min_image (T.powersetCard 3) f
    (powersetCard_nonempty.mpr (by omega))
  obtain ⟨hjt,hjc⟩ := mem_powersetCard.mp hJ
  have h := cap_pay hr hrq.le hq hD hsub hjt hjc hT hcost hcap
  have hm (K : Finset (ℕ × ℕ)) (hk : K ∈ S.powersetCard 3) :
      (f J : ℝ) ≤ ∏ x ∈ K, ((q : ℝ) - boxContent x) := by
    obtain ⟨hks,hkc⟩ := mem_powersetCard.mp hk
    have hk' : Set.InjOn (shift q) K := fun _ hx _ hy => hj (hks hx) (hks hy)
    have hm := hmin (K.image (shift q))
      (mem_powersetCard.mpr ⟨image_mono _ hks, (card_image_of_injOn hk').trans hkc⟩)
    refine (Nat.cast_le (α := ℝ) |>.mpr hm).trans_eq ?_
    simp only [f, prod_image hk', Nat.cast_prod]
    refine prod_congr rfl fun x hx => ?_
    have := shift_spec hrq hcol hrow.le hs x (hks hx)
    exact_mod_cast (by omega : ((2*q-2+1-shift q x : ℕ) : ℤ) = q - boxContent x)
  have hg := gain_min hrow (hcol.trans_lt hrq) hq hm
  have Hgap := mixedGap_shift hrq hcol hrow.le hs
  dsimp only at Hgap
  rw [hT, he.neg_one_pow, one_mul] at Hgap
  have hprod :
      (∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) = ratio q S := by
    rw [show T = (fullStrip γ).image (shift q) from rfl, prod_image hj]
    refine prod_congr rfl fun x hx => ?_
    have hx' := shift_spec hrq hcol hrow.le hs x hx
    have heq : ((2*q-2+1-shift q x : ℕ) : ℤ) = (q : ℤ) - boxContent x := by omega
    rw [show ((2*q-2+1-shift q x : ℕ) : ℚ) = (q : ℚ) - boxContent x by exact_mod_cast heq,
      shift_cast hrq hcol hrow.le hs x hx]
    ring
  have hc := (get_prices hrq hcol hrow.le hs hq (by change 1 ≤ S.card; omega)).2
  rw [hS] at hc
  rw [← Hgap, ← hc, hprod, ← Nat.cast_prod] at h
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr h
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_div, Rat.cast_natCast] at h₂
  exact h₂.trans (add_le_add_right (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)) _)

end LiebAll.Rank
