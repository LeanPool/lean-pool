/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTree
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveLink
import all LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveTree

/-! # The integer forward differences in the width-twelve scan -/
public section
namespace LiebAll.Rank.Twelve
open Finset Lieb Lieb.Durfee

variable {γ : YoungDiagram} {S : Finset (ℕ × ℕ)}

private theorem nat_sub_eq {a b : ℕ} {r : ℚ} (hr : 0 < r) (h : r = (a : ℚ) - b) :
    ((a - b : ℕ) : ℚ) = r := by
  have hb : b ≤ a := by exact_mod_cast (show (b : ℚ) ≤ a by linarith)
  rw [Nat.cast_sub hb,h]

theorem samples_eq (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hsize : S.card = 12) :
    let v := samples (S.image (shift 12))
    (v.one : ℚ) = reflCoeff S 1 12 ∧ (v.two : ℚ) = 2 * reflCoeff S 2 12 ∧
    (v.three : ℚ) = 6 * reflCoeff S 3 12 := by
  let T := S.image (shift 12)
  have hp := fun k (hk : k ≤ 12) =>
    reflCoeff_pos (boxContent_injOn_of_isLegalRemoval hs) (small_content hc hw hs)
      (show k ≤ S.card from hsize.symm ▸ hk)
  have h : ∀ u : ℕ, reflected S ((12:ℚ) + u) = (back T (23 + u) : ℚ) :=
    reduced_moment hc hw hs
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num at h₀ h₁ h₂ h₃
  change ((back T 24 - back T 23 : ℕ) : ℚ) = _ ∧
    ((back T 25 + back T 23 - 2 * back T 24 : ℕ) : ℚ) = _ ∧
    ((back T 26 + 3 * back T 24 - (3 * back T 25 + back T 23) : ℕ) : ℚ) = _
  refine ⟨nat_sub_eq (hp 1 (by decide)) ?_,nat_sub_eq (mul_pos (by decide) (hp 2 (by decide))) ?_,
    nat_sub_eq (mul_pos (by decide) (hp 3 (by decide))) ?_⟩ <;>
    norm_num [reflCoeff,sum_range_succ,Nat.choose,Nat.factorial,h₀,h₁,h₂,h₃] <;> ring

private theorem fraction_bound {x y z a b A B U m : ℚ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b)
    (h : (B * 16500 + a * b * m) * (x * (2 * y) * (6 * z)) ≤
      A * 16500 * (x * (2 * y) * (6 * z)) +
      a * b * U * (435600 * (2 * y) * (6 * z) + 217800 * x * (6 * z) + 6388800 * x * (2 * y))) :
    m - (3025 * (12^2 / x) + 25 * (66^2 / y) + 22 * (220^2 / z)) * U ≤
      16500 * (A / (a * b) - B / (a * b)) := by
  field_simp
  linarith only [h]

theorem full_gap (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hsize : S.card = 12) :
    let T := S.image (shift 12)
    mixedGap 12 10 S = (raw 12 10 T : ℚ) / (up 10 12 * (down 12 12 : ℚ)) -
      (low 12 10 T : ℚ) / (up 10 12 * (down 12 12 : ℚ)) := by
  rw [mixedGap_shift (by decide) hc hw hs]
  dsimp only
  rw [card_image_of_injOn (shift_inj (by decide) hc hw hs), hsize,
    show (-1 : ℚ) ^ 12 = 1 by decide, one_mul, raw, low,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_add]
  have hu := up_pos (by decide : 0 < 10) 12
  have hd := down_pos (le_refl 12)
  field_simp

theorem full_prices (hc : γ.colLen 0 ≤ 10) (hw : γ.rowLen 0 ≤ 12)
    (hs : IsLegalRemoval γ S) (hsize : S.card = 12)
    {j : Jet} (hj : j.Models (poly 12 (S.image (shift 12))))
    (h : let T := S.image (shift 12)
      basePass (raw 12 10 T) (low 12 10 T) (num T) (samples T) j = true) :
    3025 * newtonCoeff 12 1 S + 25 * newtonCoeff 12 2 S + 22 * newtonCoeff 12 3 S -
      (3025 * (12^2 / reflCoeff S 1 12) + 25 * (66^2 / reflCoeff S 2 12) +
        22 * (220^2 / reflCoeff S 3 12)) * newtonCoeff 12 12 S ≤ 16500 * mixedGap 12 10 S := by
  obtain ⟨h₁,h₂,h₃⟩ := samples_eq hc hw hs hsize
  have hp := fun k (hk : k ≤ 12) =>
    reflCoeff_pos (boxContent_injOn_of_isLegalRemoval hs) (small_content hc hw hs)
      (show k ≤ S.card by omega)
  apply le_trans (sub_le_sub (price_jet hc hw hs hsize hj) le_rfl)
  rw [reduced_num hc hw hs hsize, full_gap hc hw hs hsize]
  apply fraction_bound (hp 1 (by decide)) (hp 2 (by decide)) (hp 3 (by decide))
    (up_pos (by decide) _) (down_pos le_rfl)
  dsimp only [basePass] at h
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true h)
  simp only [Samples.reward,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,h₁,h₂,h₃] at h'
  exact h'

end LiebAll.Rank.Twelve
