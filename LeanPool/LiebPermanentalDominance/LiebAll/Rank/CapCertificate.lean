/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CapPrice
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Caps

/-! # Degree-three certificates for the full width twenty and twenty-two cases -/
public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

theorem cap_cert_exists {q r D : ℕ}
    (hr : r < q) (hr' : 0 < r) (hq : 3 < q) (hD : 0 < D) (he : Even q)
    (hp : properCheck q r 10 = true)
    (ht : cubicCheck q r D 0 1 = true)
    (hcost : 60 * 32 * q ^ 6 * up r q ≤ D * up (2 * q) q)
    (hcap : (27 / 256) * (60 / 59) ^ 3 * cap q r (Icc (q - r) (2 * q - 2)) * D ≤ (q.choose 3 : ℚ))
    (γ : YoungDiagram) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) :
    ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert := by
  rcases hw.eq_or_lt with heq | hlt
  · refine ⟨[(.sharedSchmidt 3, 1 / D)], ?_, ?_⟩
    · intro p h
      rw [List.mem_singleton] at h
      subst p
      exact ⟨by dsimp; positivity, by decide, hq, heq⟩
    intro S hs hne hi
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      productTermEval, productPriceCol, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
    rcases hi.eq_or_lt with h | h
    · rw [eq_fullStrip_of_card_eq hs (h.trans heq.symm), ite_eq_left rfl]
      have hf' := cap_price hr' hr hq.le hD he hc heq hcost hcap
      linear_combination hf'
    · have hne' : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, heq] at h; omega
      rw [ite_eq_right hne', sub_zero]
      have hcard : (S.image (shift q)).card < q := by
        rwa [card_image_of_injOn (shift_inj hr hc hw hs)]
      have h₁ := cubic_bound ht hr' hD hcard (shift_bounds hr hc hw hs)
      rw [← mixedGap_shift hr hc hw hs, cost, card_image_of_injOn (shift_inj hr hc hw hs),
        Nat.cast_zero, Nat.cast_one, zero_mul, zero_add, one_mul,
        ← (get_prices hr hc hw hs hq.le (card_pos.mpr hne)).2] at h₁
      have h₂ := Rat.cast_le (K := ℝ) |>.mpr h₁
      push_cast at h₂
      linear_combination h₂
  refine ⟨[], by simp, fun S hs _ _ => ?_⟩
  simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
  exact (proper_price hr hc hw hs hr' (by decide) hp
    ((card_le_rowLen_of_isLegalRemoval hs).trans_lt hlt)).1

theorem two_caps {q : ℕ} (hq : q = 20 ∨ q = 22)
    (γ : YoungDiagram) (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ q) :
    ∃ cert : ProductTypeCert q, ProductTypeCertValid q 10 γ cert := by
  rcases hq with rfl | rfl
  · refine cap_cert_exists (by decide) (by decide) (by decide) (by decide) (by decide)
      proper_10_20 cubic_10_20 (by decide +kernel) ?_ γ hc hw
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap_20 (by norm_num : (0:ℚ) ≤ (27/256)*(60/59)^3))
      (Nat.cast_nonneg 710)) (by decide +kernel)
  · refine cap_cert_exists (by decide) (by decide) (by decide) (by decide) (by decide)
      proper_10_22 cubic_10_22 (by decide +kernel) ?_ γ hc hw
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left cap_22 (by norm_num : (0:ℚ) ≤ (27/256)*(60/59)^3))
      (Nat.cast_nonneg 760)) (by decide +kernel)

end LiebAll.Rank
