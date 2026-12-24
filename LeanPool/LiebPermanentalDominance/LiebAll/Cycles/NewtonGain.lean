/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Reserve
import Mathlib.Tactic.FieldSimp

/-! # The reflected coefficient controls the price of each Newton term -/

public section

namespace LiebAll.Cycles.Width

open Finset Rank Lieb Lieb.Durfee

variable {S : Finset (ℕ × ℕ)} {a : ℕ → ℕ × ℕ} {f : ℕ → ℚ}
  {v : Prices} {r k j : ℕ} {γ : YoungDiagram} {e : Levels}

theorem Removal.sites (h : Removal v S a f) {s : ℕ} (hs : s < S.card) :
    Width.sites S.card f s = (v.q:ℚ) - boxContent (a s) := by
  have hq := h.count
  rw [Width.sites,h.content s hs,Nat.cast_sub (by omega : s ≤ S.card-1)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_sub hq]
  ring

theorem Removal.refl_eq (h : Removal v S a f) (k : ℕ) :
    reflCoeff S k v.q = diffProd (range S.card) (Width.sites S.card f) k 0 / k.factorial := by
  rw [reflCoeff,diffProd,fwdDiff_iter_eq_sum_shift]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow,Int.cast_neg, Int.cast_one,
    Int.cast_natCast,nsmul_eq_mul,mul_one,zero_add]
  congr 1
  symm
  apply prod_nbij a (fun _ hj => h.bij.mapsTo hj) h.bij.injOn h.bij.surjOn
  intro s hs
  rw [h.sites (mem_range.mp hs)]
  ring

theorem Removal.refl_pos (h : Removal v S a f) (hS : IsLegalRemoval γ S)
    (hk : k ≤ S.card) : 0 < reflCoeff S k v.q := by
  apply reflCoeff_pos (boxContent_injOn_of_isLegalRemoval hS) _ hk
  intro b hb
  obtain ⟨s,hs,rfl⟩ := h.bij.surjOn hb
  have hs' := mem_range.mp hs
  rw [← sub_pos, ← h.sites hs']
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (zero_lt_one.trans_le (h.lower _ hs'))

theorem Removal.refl_le (h : Removal v S a f)
    (hi : 0 < S.card) (hk : k ≤ S.card) (hD : 0 < v.D)
    (ht : e.testHigh v S.card j = true)
    (hhi : (∑ s ∈ range S.card, f s) * v.D ≤ (↑(S.card * (j + 1) : ℕ) : ℚ)) :
    let c := reflectedCost e (v.R+1) S.card k
    reflCoeff S k v.q * c.2 ≤ c.1 := by
  have hb : e.basic v S.card = true := (Bool.and_eq_true_iff.mp ht).1
  obtain ⟨hd,he⟩ := reflectedCost_eq hb (v.R+1) hi hk
  dsimp only
  rw [← le_div_iff₀ (Nat.cast_pos.mpr hd),he,h.refl_eq]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply diffProd_le
  · intro s hs
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (zero_lt_one.trans_le (h.lower _ hs))
  · intro s _ t _ hst
    exact add_le_add (Nat.cast_le.mpr (Nat.sub_le_sub_left hst _)) (Levels.anti hb _ hst)
  intro b hb'
  simp only [Width.sites, sum_add_distrib]
  exact add_le_add le_rfl (h.high hD ht hhi _ hb')

theorem Removal.gain_nonneg (h : Removal v S a f) (hS : IsLegalRemoval γ S)
    (r : ℕ) (hk : k ≤ S.card) : 0 ≤ widthGain v.q r S k := by
  have hx := (h.nonneg r).1
  have he := h.refl_pos hS hk
  unfold widthGain
  positivity

private theorem gain_cross {x a b c d s z l u w t y P : ℚ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 < d)
    (hs : 0 ≤ s) (hz : 0 < z) (hl : 0 < l) (hu : 0 < u) (ht : 0 < t)
    (hh : u * l * y ≤ w * P) :
    a*b^2*c*s*y*x ≤ d*z*(w*P*t) * (x*a*b^2*c/d*s/z/(u*l*t)) := by
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ x*a*b^2*c*s by positivity)
  field_simp
  linarith only [he]

theorem Removal.gain (h : Removal v S a f) (hS : IsLegalRemoval γ S)
    (hr : 0 < r) (hrR : r ≤ v.R)
    (hi : 0 < S.card) (hk : k ≤ S.card) (hD : 0 < v.D)
    (ht : e.testHigh v S.card j = true)
    (hhi : (∑ s ∈ range S.card, f s) * v.D ≤ (↑(S.card * (j + 1) : ℕ) : ℚ)) :
    ((gain v S.card k e).1:ℚ) * negVal v.q S ≤
      (gain v S.card k e).2 * widthGain v.q r S k := by
  have hR := h.hR
  have hiq := h.count
  have hd : 0 < 2*v.q-1-S.card := by omega
  have hz := Nat.choose_pos (by omega : S.card ≤ 2*v.q-1)
  have ht' := Nat.choose_pos (by omega : v.q-S.card ≤ v.q-k)
  have he := h.refl_le hi hk hD ht hhi
  have hu : (up r k:ℚ) ≤ up v.R k := by
    rw [up_eq,up_eq]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro j _
    gcongr
  simp only [Width.gain, comb_eq, widthGain, Nat.cast_mul, Nat.cast_pow]
  apply gain_cross (h.nonneg r).1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hd) (Nat.cast_nonneg _) (Nat.cast_pos.mpr hz)
    (h.refl_pos hS hk) (up_pos hr _) (Nat.cast_pos.mpr ht')
  rw [mul_assoc]
  exact mul_le_mul hu he (mul_nonneg (h.refl_pos hS hk).le (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end LiebAll.Cycles.Width
