/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Gain

/-!
# A gap between the two rightmost contents

If the largest content is separated from all the rest by at least two, its singleton
weight is at most (q+1)/2. At width ten this improves the degree-one gain by qV/2.
-/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

private theorem weight_product (T : Finset ℤ) (d : ℤ) (hd : 0 < d) (ht : ∀ x ∈ T, d ≤ x) :
    (∏ x ∈ T, (1 + 1 / (x : ℚ))) ≤ ((d : ℚ) + T.card) / d := by
  induction T using Finset.strongInductionOn generalizing d with
  | _ T ih =>
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp [hd'.ne']
    let x := T.min' hne
    have hx : x ∈ T := T.min'_mem _
    have hx' : (d : ℚ) ≤ x := by exact_mod_cast ht x hx
    have hmin : ∀ y ∈ T.erase x, x+1 ≤ y := by
      intro y hy
      have h : x < y := lt_of_le_of_ne (T.min'_le _ (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
      omega
    have hxpos := hd'.trans_le hx'
    have h := ih _ (erase_ssubset hx) (x+1) (by have := ht x hx; omega) hmin
    rw [← mul_prod_erase T _ hx, ← card_erase_add_one hx]
    refine (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℚ) ≤ 1 + 1 / x)).trans ?_
    push_cast
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α := ℚ) (T.erase x).card)]

private theorem singleton_weight {γ : YoungDiagram} {x : ℕ × ℕ}
    (hx : x ∈ fullStrip γ) (hrow : γ.rowLen 0 = 10)
    (hgap : ∀ y ∈ fullStrip γ, y ≠ x → 2 ≤ boxContent x - boxContent y) :
    (sliceWeight {x} (fullStrip γ) : ℝ) ≤ 11/2 := by
  let T := fullStrip γ \ {x}
  let d := fun y => boxContent x - boxContent y
  have hd : Set.InjOn d T := by
    intro u hu v hv he
    exact boxContent_injOn_fullStrip γ (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1
      (sub_right_inj.mp he)
  have hb : ∀ z ∈ T.image d, 2 ≤ z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact hgap y (mem_sdiff.mp hy).1 (fun h => (mem_sdiff.mp hy).2 (by simp [h]))
  have hcard : T.card = 9 := by
    rw [show T = (fullStrip γ).erase x by ext; simp [T, and_comm]]
    have := card_erase_add_one hx
    rw [card_fullStrip, hrow] at this
    omega
  have h := weight_product _ _ (by decide : (0 : ℤ) < 2) hb
  rw [prod_image hd, card_image_of_injOn hd, hcard] at h
  have h' := Rat.cast_le (K := ℝ) |>.mpr h
  rw [sliceWeight, prod_singleton]
  norm_num [d, T] at h' ⊢
  exact h'

private theorem sharper_sum {γ : YoungDiagram} {m : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ fullStrip γ) (hrow : γ.rowLen 0 = 10)
    (hm : m = 1 ∨ m = 2)
    (h₁ : (10 : ℤ) - boxContent x = m)
    (h₂ : ∀ y ∈ fullStrip γ, y ≠ x → (m : ℤ) + 2 ≤ 10 - boxContent y) :
    ((10 : ℝ) * (2*m+1) / 2) * 10 ≤ (rootSum 10 1 (fullStrip γ))^2 := by
  let Z := fullStrip γ
  let L := Z.powersetCard 1
  let w := fun J => (sliceWeight J Z : ℝ)
  have hx' : {x} ∈ L := mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx, card_singleton _⟩
  have hw : w {x} ≤ 11/2 :=
    singleton_weight hx hrow (fun y hy hne => by have := h₂ y hy hne; omega)
  have he : ∑ J ∈ L.erase {x}, w J = 10 - w {x} := by
    have hsum : ∑ J ∈ L, w J = 10 := by simpa using sum_weight hrow (by decide : 1 ≤ 10)
    exact eq_sub_of_add_eq ((sum_erase_add L w hx').trans hsum)
  have hle : w {x} * Real.sqrt m + (10 - w {x}) * Real.sqrt ((m : ℝ)+2) ≤
      rootSum 10 1 Z := by
    unfold rootSum
    rw [← add_sum_erase L _ hx', ← he, sum_mul]
    refine add_le_add ?_ (sum_le_sum fun J hJ => ?_)
    · rw [prod_singleton, show ((10 : ℕ) : ℝ) - (boxContent x : ℝ) = m by exact_mod_cast h₁]
    obtain ⟨hne, hJ'⟩ := mem_erase.mp hJ
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (weight_nonneg hJ')
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hJ'
    obtain ⟨y, rfl⟩ := card_eq_one.mp hc
    rw [prod_singleton]
    exact_mod_cast h₂ y (singleton_subset_iff.mp hs) (fun h => hne (by rw [h]))
  have hp : 0 ≤ w {x} := weight_nonneg hx'
  rcases hm with rfl | rfl
  · have h : 13 ≤ rootSum 10 1 Z := by
      apply le_trans _ hle
      have hl : (17:ℝ)/10 ≤ Real.sqrt ((1:ℕ)+2 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      rw [Nat.cast_one, Real.sqrt_one]
      norm_num at hl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 10-w {x} by linarith)]
    norm_num
    nlinarith
  · have h : 16 ≤ rootSum 10 1 Z := by
      apply le_trans _ hle
      have hl : (7:ℝ)/5 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      norm_num
      rw [show Real.sqrt 4 = 2 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num)
        (by norm_num)).mpr (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left hl hp]
    norm_num
    nlinarith


theorem gain_tip {q m a b : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hq : 3 ≤ q)
    (hg : Tips (2 * q - 2) m a b ((fullStrip γ).image (shift q))) :
    ((q * (twice q m a : ℚ) / 2 * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
      sharedSchmidtGain q 1 (fullStrip γ) := by
  have hspec := shift_spec hcol le_rfl hrow.le (isLegalRemoval_fullStrip γ)
  have hm (x) (hx : x ∈ fullStrip γ) : (m : ℤ) ≤ q - boxContent x := by
    have := hspec x hx
    have := hg.1 _ (mem_image_of_mem (shift q) hx)
    omega
  have basic (k : ℕ) (hk : ∀ x ∈ fullStrip γ, (k : ℤ) ≤ q - boxContent x)
      (h2 : twice q m a ≤ 2*k) :
      ((q * (twice q m a : ℚ) / 2 * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
        sharedSchmidtGain q 1 (fullStrip γ) := by
    have hs : (q : ℝ) * Real.sqrt k ≤ rootSum q 1 (fullStrip γ) := by
      have hw := sum_weight hrow (by omega : 1 ≤ q)
      rw [Nat.choose_one_right] at hw
      conv_lhs => rw [← hw, sum_mul]
      refine sum_le_sum fun J hJ =>
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (weight_nonneg hJ)
      obtain ⟨hj,hc⟩ := mem_powersetCard.mp hJ
      obtain ⟨x,rfl⟩ := card_eq_one.mp hc
      rw [prod_singleton]
      exact_mod_cast hk x (singleton_subset_iff.mp hj)
    apply gain_of_rootSum hrow hcol (by omega : 1 ≤ q)
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
    rw [Nat.choose_one_right, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    have h2' : (twice q m a : ℝ) ≤ 2 * k := by exact_mod_cast h2
    linarith only [mul_le_mul_of_nonneg_left h2' (sq_nonneg (q : ℝ))]
  by_cases h : q = 10 ∧ (m = 1 ∨ m = 2) ∧ m+2 ≤ a
  · obtain ⟨rfl, hm', ha⟩ := h
    by_cases he : ∃ x ∈ fullStrip γ, (10 : ℤ) - boxContent x = m
    · obtain ⟨x,hx,he⟩ := he
      have hy (y) (hy : y ∈ fullStrip γ) (hne : y ≠ x) : (m : ℤ)+2 ≤ 10 - boxContent y := by
        have h₁ := hspec x hx
        have h₂ := hspec y hy
        have h₃ := hm y hy
        have hne' : boxContent y ≠ boxContent x :=
          fun heq => hne (boxContent_injOn_fullStrip γ hy hx heq)
        have := hg.2.1 _ (mem_image_of_mem (shift 10) hx) _
          (mem_image_of_mem (shift 10) hy) (by omega)
        omega
      apply gain_of_rootSum hrow hcol (by decide : 1 ≤ 10)
      rw [twice, ite_eq_left ⟨rfl, hm', ha⟩, Nat.choose_one_right]
      push_cast
      exact sharper_sum hx hrow hm' he hy
    apply basic (m+1)
    · intro x hx
      have := hm x hx
      have hne : (10 : ℤ) - boxContent x ≠ m := fun heq => he ⟨x,hx,heq⟩
      omega
    rw [twice, ite_eq_left ⟨rfl, hm', ha⟩]; omega
  exact basic m hm (by rw [twice, ite_eq_right h])

end LiebAll.Rank
