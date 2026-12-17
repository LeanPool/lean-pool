/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shift

/-! # Constructing a certificate with at most one price -/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee Finset

theorem full_price {q r D : ℕ} {γ : YoungDiagram}
    (hr : r < q) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 = q)
    (hr' : 0 < r) (hD : 0 < D) (ht : fullCheck q r D = true) (he : Even q) :
    0 ≤ mixedGap q r (fullStrip γ) ∨
      (newtonCoeff q 1 (fullStrip γ) : ℝ) / D ≤
        (mixedGap q r (fullStrip γ) : ℝ) + sharedSchmidtGain q 1 (fullStrip γ) / D := by
  let S := fullStrip γ
  let T := S.image (shift q)
  have hs := isLegalRemoval_fullStrip γ
  have hcard : T.card = q := by
    rw [show T = (fullStrip γ).image (shift q) from rfl,
      card_image_of_injOn (shift_inj hr hc hw.le hs), card_fullStrip, hw]
  have H := full_bound ht hr' hD hcard (shift_bounds hr hc hw.le hs)
  have Hgap := mixedGap_shift hr hc hw.le hs
  dsimp only at H Hgap
  rw [hcard, he.neg_one_pow, one_mul] at Hgap
  rw [← Hgap] at H
  rcases H with H | ⟨m, hm, H⟩
  · exact Or.inl H
  right
  have spec := shift_spec hr hc hw.le hs
  have hm' (x : ℕ × ℕ) (hx : x ∈ S) : (m : ℤ) ≤ (q : ℤ) - boxContent x := by
    have := hm _ (mem_image_of_mem (shift q) hx)
    have := spec x hx
    omega
  have hg := gain_one hw (hc.trans_lt hr) hm'
  have hprod :
      (∏ x ∈ T, (((x : ℚ)+1) / ((2*q-2+1-x : ℕ) : ℚ))) =
        ∏ x ∈ S, (((q : ℚ) + boxContent x) / (q - (boxContent x : ℚ))) := by
    rw [show T = (fullStrip γ).image (shift q) from rfl, prod_image (shift_inj hr hc hw.le hs)]
    refine prod_congr rfl fun x hx => ?_
    have hx' := spec x hx
    have heq : ((2*q-2+1-shift q x : ℕ) : ℤ) = (q : ℤ) - boxContent x := by omega
    rw [show ((2*q-2+1-shift q x : ℕ) : ℚ) = (q : ℚ) - boxContent x by exact_mod_cast heq,
      shift_cast hr hc hw.le hs x hx]
    ring
  rw [hprod] at H
  have h₁ := le_trans (div_le_div_of_nonneg_right (newton_le_sum hr hc hw.le hs)
    (Nat.cast_nonneg D)) H
  have h₂ := Rat.cast_le (K := ℝ) |>.mpr h₁
  rw [Rat.cast_div, Rat.cast_add, Rat.cast_div, Rat.cast_natCast] at h₂
  exact h₂.trans (add_le_add_right (div_le_div_of_nonneg_right hg (Nat.cast_nonneg _)) _)

theorem cert_exists {q r D : ℕ}
    (hr : r < q) (hr' : 0 < r) (hD : 0 < D) (he : Even q)
    (hp : properCheck q r D = true) (hf : fullCheck q r D = true)
    (γ : YoungDiagram) (hc : γ.colLen 0 ≤ r) (hw : γ.rowLen 0 ≤ q) :
    ∃ cert : ProductTypeCert q, ProductTypeCertValid q r γ cert := by
  by_cases good : γ.rowLen 0 = q → 0 ≤ mixedGap q r (fullStrip γ)
  · refine ⟨[], by simp, fun S hs _ hi => ?_⟩
    simp only [List.map_nil, List.sum_nil, add_zero, Rat.cast_nonneg]
    rcases hi.eq_or_lt with h | h
    · have hq : γ.rowLen 0 = q := by have := card_le_rowLen_of_isLegalRemoval hs; omega
      rw [eq_fullStrip_of_card_eq hs (h.trans hq.symm)]
      exact good hq
    exact (proper_price hr hc hw hs hr' hD hp h).1
  push Not at good
  obtain ⟨hq, hbad⟩ := good
  refine ⟨[(.sharedSchmidt 1, 1 / D)], ?_, ?_⟩
  · intro p h
    rw [List.mem_singleton] at h
    subst p
    exact ⟨by dsimp; positivity, le_rfl, by omega, hq⟩
  intro S hs _ hi
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    productTermEval, productPriceCol, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rcases hi.eq_or_lt with h | h
  · rw [eq_fullStrip_of_card_eq hs (h.trans hq.symm), ite_eq_left rfl]
    have hf' := (full_price hr hc hq hr' hD hf he).resolve_left hbad.not_ge
    linear_combination hf'
  · have hne : S ≠ fullStrip γ := by intro h'; rw [h', card_fullStrip, hq] at h; omega
    rw [ite_eq_right hne, sub_zero]
    have hp' := Rat.cast_le (K := ℝ) |>.mpr (proper_price hr hc hw hs hr' hD hp h).2
    rw [Rat.cast_div, Rat.cast_natCast] at hp'
    linear_combination hp'

end LiebAll.Rank
