/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.RawCost
import Mathlib.Tactic.FieldSimp

/-! # Payment by the reserved fraction of the positive sector -/

public section

namespace LiebAll.Cycles.Width

open Finset Rank Lieb Lieb.Durfee

variable {S : Finset (ℕ × ℕ)} {a : ℕ → ℕ × ℕ} {f : ℕ → ℚ} {v : Prices} {r i j : ℕ}

/-- The indexing and height conditions for the width estimates on a legal removal. -/
structure Removal (v : Prices) (S : Finset (ℕ × ℕ))
    (a : ℕ → ℕ × ℕ) (f : ℕ → ℚ) : Prop extends Heights v S.card f where
  bij : Set.BijOn a ↑(range S.card) ↑S
  content : ∀ s < S.card, f s = ↑(v.q-S.card+s+1 : ℕ) - (boxContent (a s):ℚ)
  hR : v.R < v.q

/-- The product bound contributed by the positively shifted factors. -/
@[expose] def positivePart (q i : ℕ) (f : ℕ → ℚ) (r : ℕ) : ℚ :=
  (∏ s ∈ range i, (shifted q i f s + ↑(r+q:ℕ))) / up r i

theorem Removal.neg_eq (h : Removal v S a f) :
    negVal v.q S = (∏ s ∈ range S.card, shifted v.q S.card f s) / down v.q S.card := by
  rw [negVal]
  congr 1
  symm
  apply prod_nbij a (fun _ hj => h.bij.mapsTo hj) h.bij.injOn h.bij.surjOn
  intro s hs
  rw [shifted,h.content s (mem_range.mp hs)]
  push_cast
  ring

theorem Removal.pos_eq (h : Removal v S a f) (r : ℕ) :
    posVal v.q r S = positivePart v.q S.card f r := by
  rw [posVal,positivePart]
  congr 1
  symm
  apply prod_nbij a (fun _ hj => h.bij.mapsTo hj) h.bij.injOn h.bij.surjOn
  intro s hs
  rw [shifted,h.content s (mem_range.mp hs)]
  push_cast
  ring

theorem Removal.nonneg (h : Removal v S a f) (r : ℕ) :
    0 ≤ negVal v.q S ∧ 0 ≤ posVal v.q r S := by
  rw [h.neg_eq,h.pos_eq,positivePart]
  have hp := h.shifted_pos h.hR
  exact ⟨div_nonneg (prod_nonneg (fun j hj => (hp j (mem_range.mp hj)).le)) (Nat.cast_nonneg _),
    div_nonneg (prod_nonneg (fun j hj => add_nonneg (hp j (mem_range.mp hj)).le
      (Nat.cast_nonneg _))) (Nat.cast_nonneg _)⟩

theorem positivePart_anti (h : Heights v i f) (hR : v.R < v.q)
    (hr : 0 < r) (hrR : r ≤ v.R) : positivePart v.q i f v.R ≤ positivePart v.q i f r := by
  rw [positivePart,positivePart,up_eq,up_eq,← prod_div_distrib,← prod_div_distrib]
  have hR₀ := hr.trans_le hrR
  apply prod_le_prod₀
  · intro s hs
    have := h.shifted_pos hR s (mem_range.mp hs)
    positivity
  intro s hs
  have he := h.shifted_pos hR s (mem_range.mp hs)
  have ht := (mem_range.mp hs).trans_le h.count
  have ha : 0 ≤ (v.R:ℚ)-r := sub_nonneg.mpr (Nat.cast_le.mpr hrR)
  have hb : 0 ≤ shifted v.q i f s + v.q - s :=
    sub_nonneg.mpr (le_add_of_nonneg_of_le he.le (Nat.cast_le.mpr ht.le))
  push_cast
  field_simp
  linarith only [mul_nonneg ha hb]

private theorem reserve_cross {c d u x y z w : ℚ}
    (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) (hz : 0 < z) (hw : 0 < w)
    (h : x / z ≤ y / w) :
    c*d*w * (x/d) ≤ c*u*y * (z/u) := by
  rw [div_le_div_iff₀ hz hw] at h
  field_simp
  linarith only [h]

theorem Removal.reserve {e : Levels} (h : Removal v S a f)
    (hr : 0 < r) (hrR : r ≤ v.R) (hD : 0 < v.D)
    (ht : e.testLow v S.card j = true)
    (hlo : (↑(S.card * j : ℕ) : ℚ) ≤ (∑ s ∈ range S.card, f s) * v.D) :
    ((raw v S.card e).1:ℚ)*negVal v.q S ≤
      (raw v S.card e).2*posVal v.q r S := by
  have hb : e.basic v S.card = true := (Bool.and_eq_true_iff.mp ht).1
  have ha := h.ratio_le h.hR hD ht hlo
  dsimp only at ha
  rw [prod_div_distrib,prod_div_distrib] at ha
  rw [h.neg_eq,h.pos_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (positivePart_anti h.toHeights h.hR hr hrR) (Nat.cast_nonneg _))
  obtain ⟨c,hc,h₁,h₂⟩ := raw_eq hb h.hR h.count
  rw [h₁,h₂,positivePart]
  apply reserve_cross hc (down_pos h.count) (up_pos (hr.trans_le hrR) _) _ _ ha
  · apply prod_pos
    intro s hs
    exact add_pos_of_pos_of_nonneg (h.shifted_pos h.hR s (mem_range.mp hs)) (Nat.cast_nonneg _)
  apply prod_pos
  intro s _
  have hd := (Levels.basic_ok hb).1
  have hval : e.value (v.R+1) s ≤ (↑(v.q-S.card+v.R:ℕ):ℚ) := by
    rw [Levels.value, div_le_iff₀ (by positivity)]
    exact_mod_cast (Levels.entry_ok hb (v.R+1) s).2
  have hpos : 0 < shifted v.q S.card (e.value (v.R+1)) s := by
    apply sub_pos.mpr (hval.trans_lt _)
    exact_mod_cast (by have := h.hR; omega :
      v.q-S.card+v.R < v.q+(v.q-S.card)+s)
  exact add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg _)

end LiebAll.Cycles.Width
