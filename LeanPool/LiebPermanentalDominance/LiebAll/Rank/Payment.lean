/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Slots
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Quadratic

/-! # Single-price certificates via the quadratic bound -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem gain_witness {q r k : ℕ} {γ : YoungDiagram}
    (hrq : r < q) (hq : k ≤ q)
    (hcol : γ.colLen 0 ≤ r) (hrow : γ.rowLen 0 = q) :
    let T := (fullStrip γ).image (shift q)
    ∃ J ⊆ T, J.card = k ∧
      ((((q.choose k : ℚ) * ((∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ))) : ℚ) : ℝ) ≤
          sharedSchmidtGain q k (fullStrip γ) := by
  let S := fullStrip γ
  let T := S.image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj hrq hcol hrow.le hs
  have hS : S.card = q := (card_fullStrip γ).trans hrow
  have hT : T.card = q := (card_image_of_injOn hj).trans hS
  have hsub : T ⊆ Icc (q-r) (2*q-2) :=
    fun t ht => mem_Icc.mpr (shift_bounds hrq hcol hrow.le hs t ht)
  let f (J : Finset ℕ) := ∏ x ∈ J, (2*q-2+1-x)
  obtain ⟨J, hJ, hmin⟩ := exists_min_image (T.powersetCard k) f
    (powersetCard_nonempty.mpr (by omega))
  obtain ⟨hjt,hjc⟩ := mem_powersetCard.mp hJ
  have hm (K : Finset (ℕ × ℕ)) (hk : K ∈ S.powersetCard k) :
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
  have hprod :
      (∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) = ratio q S := by
    rw [show T = (fullStrip γ).image (shift q) from rfl, prod_image hj]
    refine prod_congr rfl fun x hx => ?_
    have hx' := shift_spec hrq hcol hrow.le hs x hx
    have heq : ((2*q-2+1-shift q x : ℕ) : ℤ) = (q : ℤ) - boxContent x := by omega
    rw [show ((2*q-2+1-shift q x : ℕ) : ℚ) = (q : ℚ) - boxContent x by exact_mod_cast heq,
      shift_cast hrq hcol hrow.le hs x hx]
    ring
  refine ⟨J, hjt, hjc, ?_⟩
  rw [hprod, ← Nat.cast_prod, mul_comm (ratio q S), ← mul_assoc]
  exact hg

theorem quadratic_pay {q r k D E : ℕ} {μ ν c : ℚ} {γ : YoungDiagram}
    (hr : 0 < r) (hrq : r < q) (hk : k ≤ q) (hD : 0 < D) (he : Even q)
    (hcol : γ.colLen 0 ≤ r) (hrow : γ.rowLen 0 = q)
    (hm : 0 < μ) (hn : 0 < ν) (hc : 0 < c) (he' : (1 - c) * E = 1)
    (ht : slots q r k D E = true)
    (hcap : 4 / (27 * c ^ 2) * quadraticCap q r k μ ν (Icc (q - r) (2 * q - 2)) * D ≤
      (q.choose k : ℚ)) :
    (newtonCoeff q k (fullStrip γ) : ℝ) / D ≤
      (mixedGap q r (fullStrip γ) : ℝ) + sharedSchmidtGain q k (fullStrip γ) / D := by
  let S := fullStrip γ
  let T := S.image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj hrq hcol hrow.le hs
  have hS : S.card = q := (card_fullStrip γ).trans hrow
  have hT : T.card = q := (card_image_of_injOn hj).trans hS
  have hsub : T ⊆ Icc (q-r) (2*q-2) :=
    fun t ht => mem_Icc.mpr (shift_bounds hrq hcol hrow.le hs t ht)
  obtain ⟨J,hjt,hjc,hg⟩ := gain_witness hrq hk hcol hrow
  let H := (∏ x ∈ T, (((r+q : ℕ) : ℚ) + x)) / up r q
  let L := (∏ x ∈ T, (x : ℚ)) / down q q
  let V := (∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) *
        ∏ x ∈ J, ((2*q-2+1-x : ℕ) : ℚ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hp : 0 < H := div_pos (prod_pos fun _ _ => by positivity) (up_pos hr q)
  have hl : 0 ≤ L := by unfold L; positivity
  have hd : 0 < (D : ℚ) := by positivity
  have hq := quadratic_cap_le (r := r) hm hn hsub hjt hjc hT
    (fun _ h => (mem_Icc.mp (hsub h)).2)
  have hl' : L - c*H ≤ (q.choose k : ℚ)*V / D := by
    apply (quadratic_margin hl hp hc).trans
    apply (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4/(27*c^2))).trans
    rw [le_div_iff₀ hd]
    change 4/(27*c^2) * (quadraticCap q r k μ ν (Icc (q-r) (2*q-2)) * V) * D ≤ _
    linarith only [mul_le_mul_of_nonneg_right hcap hv]
  have hcost : newtonCoeff q k S / D ≤ (1-c)*H := by
    have hepos : 0 < (E : ℚ) := by
      by_contra! h
      have hz := le_antisymm h (Nat.cast_nonneg _)
      rw [hz, mul_zero] at he'
      norm_num at he'
    apply le_of_mul_le_mul_left _ hepos
    rw [← mul_div_assoc, ← mul_assoc, mul_comm (E : ℚ) (1-c), he', one_mul]
    exact full_slot hrq hcol hrow.le hs hr hD hS ht
  have Hgap : mixedGap q r S = H-L := by
    rw [mixedGap_shift hrq hcol hrow.le hs, hT, he.neg_one_pow, one_mul]
  have h : newtonCoeff q k S / D ≤ mixedGap q r S + (q.choose k : ℚ)*V / D := by
    rw [Hgap]
    linarith only [hcost, hl']
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr h
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_div, Rat.cast_natCast] at h₂
  exact h₂.trans (add_le_add_right (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)) _)

end LiebAll.Rank
