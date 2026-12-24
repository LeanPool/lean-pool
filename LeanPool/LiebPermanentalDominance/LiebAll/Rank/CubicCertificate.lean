/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicBound
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicCorners
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Sharpen

/-! # Product-input certificates using the first and third Schmidt prices -/
public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

private theorem value {q r : ℕ} {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) (hs : IsLegalRemoval γ S)
    (hq : 3 ≤ q) (hi : S.Nonempty) (u v : ℕ) :
    cost (S.image (shift q)).card u v (poly q (S.image (shift q))) =
      (u : ℚ) * newtonCoeff q 1 S + (v : ℚ) * newtonCoeff q 3 S := by
  obtain ⟨h₁,h₃⟩ := get_prices hr hc hw hs hq (card_pos.mpr hi)
  rw [cost, card_image_of_injOn (shift_inj hr hc hw hs), h₁, h₃]

private theorem total_gain {q m a b : ℕ} {γ : YoungDiagram}
    (hrow : γ.rowLen 0 = q) (hcol : γ.colLen 0 < q) (hq : 3 ≤ q)
    (hg : Tips (2 * q - 2) m a b ((fullStrip γ).image (shift q))) (u v : ℕ) :
    (((reward q u v m a b : ℚ) / 2 * ratio q (fullStrip γ) : ℚ) : ℝ) ≤
      u * sharedSchmidtGain q 1 (fullStrip γ) + v * sharedSchmidtGain q 3 (fullStrip γ) := by
  have h₁ := gain_tip hrow hcol hq hg
  have h₃ := gain_three hrow hcol hq hg
  unfold reward
  push_cast at h₁ h₃ ⊢
  linear_combination (u : ℝ) * h₁ + (v : ℝ) * h₃

theorem cubic_full_price {q r D u v : ℕ} {γ : YoungDiagram}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 = q) (hq : 3 ≤ q)
    (hr' : 0 < r) (hD : 0 < D) (ht : cubicFull q r D u v = true) (he : Even q) :
    0 ≤ mixedGap q r (fullStrip γ) ∨
      ((u : ℝ) * newtonCoeff q 1 (fullStrip γ) + (v : ℝ) * newtonCoeff q 3 (fullStrip γ)) / D ≤
        (mixedGap q r (fullStrip γ) : ℝ) +
          (u * sharedSchmidtGain q 1 (fullStrip γ) + v *
            sharedSchmidtGain q 3 (fullStrip γ)) / D := by
  let S := fullStrip γ
  let T := S.image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hcard : T.card = q := by
    rw [show T = (fullStrip γ).image (shift q) from rfl,
      card_image_of_injOn (shift_inj hr hc hw.le hs), card_fullStrip, hw]
  have H := cubic_full_bound ht hr' hD hcard (shift_bounds hr hc hw.le hs)
  have Hgap := mixedGap_shift hr hc hw.le hs
  dsimp only at H Hgap
  rw [hcard, he.neg_one_pow, one_mul] at Hgap
  rw [← Hgap] at H
  rcases H with H | ⟨m, a, b, hg, H⟩
  · exact Or.inl H
  right
  have hprod :
      (∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) = ratio q S := by
    rw [show T = (fullStrip γ).image (shift q) from rfl, prod_image (shift_inj hr hc hw.le hs)]
    refine prod_congr rfl fun x hx => ?_
    have hx' := shift_spec hr hc hw.le hs x hx
    have heq : ((2*q-2+1-shift q x : ℕ) : ℤ) = (q : ℤ) - boxContent x := by omega
    rw [show ((2*q-2+1-shift q x : ℕ) : ℚ) = (q : ℚ) - boxContent x by exact_mod_cast heq,
      shift_cast hr hc hw.le hs x hx]
    ring
  have hne : (fullStrip γ).Nonempty := card_pos.mp (by rw [card_fullStrip, hw]; omega)
  have hval := value hr hc hw.le hs hq hne u v
  rw [hcard] at hval
  rw [hprod, hval] at H
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr H
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_natCast] at h₂
  exact h₂.trans (add_le_add_right (div_le_div_of_nonneg_right
    (total_gain hw (hc.trans_lt hr) hq hg u v) (Nat.cast_nonneg _)) _)

theorem cubic_cert_exists {q r D u v : ℕ}
    (hr : r < q) (hr' : 0 < r) (hq : 3 < q) (hD : 0 < D) (he : Even q)
    (hp : properCheck q r 10 = true)
    (ht : cubicCheck q r D u v = true) (hf : cubicFull q r D u v = true)
    (γ : YoungDiagram) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) :
    ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert := by
  by_cases good : γ.rowLen 0 = q → 0 ≤ mixedGap q r (fullStrip γ)
  · refine ⟨[], by simp, fun S hs _ hi => ?_⟩
    simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
    rcases hi.eq_or_lt with h | h
    · have hq' : γ.rowLen 0 = q := by have := card_le_rowLen_of_isLegalRemoval hs; omega
      rw [eq_fullStrip_of_card_eq hs (h.trans hq'.symm)]
      exact good hq'
    exact (proper_price hr hc hw hs hr' (by decide) hp h).1
  push Not at good
  obtain ⟨hw', hbad⟩ := good
  refine ⟨[(.sharedSchmidt 1, u / (D : ℚ)), (.sharedSchmidt 3, v / (D : ℚ))], ?_, ?_⟩
  · intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by dsimp; positivity, le_rfl, by omega, hw'⟩
    exact ⟨by dsimp; positivity, by decide, hq, hw'⟩
  intro S hs hne hi
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    productTermEval, productPriceCol, Rat.cast_div, Rat.cast_natCast]
  rcases hi.eq_or_lt with h | h
  · rw [eq_fullStrip_of_card_eq hs (h.trans hw'.symm), ite_eq_left rfl, ite_eq_left rfl]
    have hf' := (cubic_full_price hr hc hw' hq.le hr' hD hf he).resolve_left hbad.not_ge
    linear_combination hf'
  · have hne' : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, hw'] at h; omega
    rw [ite_eq_right hne', ite_eq_right hne', sub_zero, sub_zero]
    have h₁ := cubic_bound ht hr' hD (by rw [card_image_of_injOn (shift_inj hr hc hw hs)]; exact h)
      (shift_bounds hr hc hw hs)
    rw [← mixedGap_shift hr hc hw hs, value hr hc hw hs hq.le hne] at h₁
    have h₂ := Rat.cast_le (K := ℝ) |>.mpr h₁
    push_cast at h₂
    linear_combination h₂

end LiebAll.Rank
