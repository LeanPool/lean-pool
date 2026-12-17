/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TiltCap

/-! # The tilted cap as a lower bound on a Schmidt gain -/
public section
namespace LiebAll.Rank
open Finset Lieb Lieb.Durfee

theorem tiltGain_le {γ : YoungDiagram} {s k : ℕ} {t μ ν : ℚ} {T I : Finset ℕ}
    (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 = 14) (hk : k = 3 ∨ k = 5)
    (ht : 0 < t) (hm : 0 < μ) (hn : 0 < ν)
    (hT : T ⊆ (fullStrip γ).image (shift 14))
    (hi : (fullStrip γ).image (shift 14) \ T ⊆ I)
    (hK : 0 < tiltCap s k t μ ν T I) :
    (((Nat.choose 14 k : ℚ) / tiltCap s k t μ ν T I *
      slope s ((fullStrip γ).image (shift 14)) : ℚ) : ℝ) ≤
      sharedSchmidtGain 14 k (fullStrip γ) := by
  let S := (fullStrip γ).image (shift 14)
  have hs := isLegalRemoval_fullStrip γ
  have hj := shift_inj (by decide) hc hw.le hs
  have hcard : S.card = 14 := (card_image_of_injOn hj).trans ((card_fullStrip γ).trans hw)
  have hb (x : ℕ) (hx : x ∈ S) : x ≤ 26 := (shift_bounds (by decide) hc hw.le hs x hx).2
  obtain ⟨J,hJ,hmin⟩ := exists_min_image (S.powersetCard k) (tiltValue k t S)
    (powersetCard_nonempty.mpr (by omega))
  obtain ⟨hj',hk'⟩ := mem_powersetCard.mp hJ
  have hr : rate S = ratio 14 (fullStrip γ) := by
    unfold rate S
    rw [prod_image hj]
    refine prod_congr rfl fun x hx => ?_
    have := shift_spec (by decide) hc hw.le hs x hx
    rw [show ((27-shift 14 x : ℕ) : ℚ) = 14 - boxContent x by
          exact_mod_cast (by omega : ((27-shift 14 x : ℕ) : ℤ) = 14 - boxContent x),
        shift_cast (by decide) hc hw.le hs x hx]
    push_cast
    ring
  have hv : 0 ≤ tiltValue k t S J := by unfold tiltValue; positivity
  apply le_trans _ (tilt_gain hw (by omega) (by omega) hv ht _ _ (tip_center hc hw hk) ?_)
  · rw [Rat.cast_le, ← hr]
    have he := tilt_cap_le (s := s) ht hm hn hT hi hb hj' hcard hk'
    apply (mul_le_mul_of_nonneg_left he (div_nonneg (Nat.cast_nonneg
      (Nat.choose 14 k)) hK.le)).trans
    rw [← mul_assoc, div_mul_cancel₀ _ hK.ne', mul_assoc]
  intro K hK'
  obtain ⟨hks,hkc⟩ := mem_powersetCard.mp hK'
  have hjk := hj.mono (coe_subset.mpr hks)
  have hm' := hmin (K.image (shift 14))
    (mem_powersetCard.mpr ⟨image_mono _ hks, (card_image_of_injOn hjk).trans hkc⟩)
  have he := mul_le_mul_of_nonneg_right hm'
    (show 0 ≤ t^(14 * tipSum (K.image (shift 14)) + phase k) / t^(k * tipSum S) by positivity)
  conv at he => rhs; lhs; unfold tiltValue
  rw [div_mul_div_cancel₀ (by positivity),
    mul_div_cancel_right₀ _ (by positivity), prod_image hjk, ← mul_div_assoc] at he
  have he' := Rat.cast_le (K := ℝ) |>.mpr he
  rw [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_prod] at he'
  apply he'.trans_eq
  refine prod_congr rfl fun x hx => ?_
  have := shift_spec (by decide) hc hw.le hs x (hks hx)
  rw [Rat.cast_natCast]
  exact_mod_cast (by omega : ((27-shift 14 x : ℕ) : ℤ) = 14 - boxContent x)

end LiebAll.Rank
