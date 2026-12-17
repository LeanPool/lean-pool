/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Payment
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Fourth

/-! # Degree-four and higher single-price certificates -/
public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

theorem cert_of_slots {q r k D E : ℕ}
    (hr : r < q) (hr' : 0 < r) (hk : 1 ≤ k) (hkq : k < q) (hD : 0 < D)
    (hp : properCheck q r 10 = true) (ht : slots q r k D E = true)
    (γ : YoungDiagram) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q)
    (hfull : γ.rowLen 0 = q →
      (newtonCoeff q k (fullStrip γ) : ℝ) / D ≤
        (mixedGap q r (fullStrip γ) : ℝ) + sharedSchmidtGain q k (fullStrip γ) / D) :
    ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert := by
  rcases hw.eq_or_lt with heq | hlt
  · refine ⟨[(.sharedSchmidt k, 1 / D)], ?_, ?_⟩
    · intro p h
      rw [List.mem_singleton] at h
      subst p
      exact ⟨by dsimp; positivity, hk, hkq, heq⟩
    intro S hs _ hi
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      productTermEval, productPriceCol, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    rcases hi.eq_or_lt with h | h
    · rw [eq_fullStrip_of_card_eq hs (h.trans heq.symm), ite_eq_left rfl]
      linear_combination hfull heq
    · have hne' : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, heq] at h; omega
      rw [ite_eq_right hne', sub_zero]
      have h₂ := Rat.cast_le (K := ℝ) |>.mpr (proper_slot hr hc hw hs hr' hD h ht)
      push_cast at h₂
      linear_combination h₂
  refine ⟨[], by simp, fun S hs _ _ => ?_⟩
  simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
  exact (proper_price hr hc hw hs hr' (by decide) hp
    ((card_le_rowLen_of_isLegalRemoval hs).trans_lt hlt)).1

theorem proper_10_18 : properCheck 18 10 10 = true := by decide +kernel

theorem eighteen (γ : YoungDiagram) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 18) :
    ∃ cert : ProductTypeCert 18, ProductTypeCertValid 18 10 γ cert := by
  apply cert_of_slots (by decide) (by decide) (by decide) (by decide) (by decide)
    proper_10_18 fourth_slots γ hc hw
  intro hrow
  exact quadratic_pay (by decide) (by decide) (by decide) (by decide) (by decide)
    hc hrow (by norm_num : (0:ℚ) < 13/50) (by norm_num : (0:ℚ) < 2)
      (by norm_num : (0:ℚ) < 19/20) (by norm_num) fourth_slots fourth_cap

end LiebAll.Rank
