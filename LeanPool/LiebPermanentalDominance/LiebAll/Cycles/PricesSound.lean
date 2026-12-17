/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.NewtonGain
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Allocation
public import LeanPool.LiebPermanentalDominance.LiebAll.Tableau.Heights

/-! # Soundness of a width certificate

Each removal reaches one of two exits in the search over mean heights.
The reserve alone may already suffice at the left endpoint. Otherwise
the additional Newton terms are charged at the right endpoint.
-/

public section

namespace LiebAll.Cycles.Width

open Finset Rank Lieb Lieb.Durfee

variable {v : Prices} {β γ : YoungDiagram} {r j m i : ℕ}
    {S : Finset (ℕ × ℕ)} {a : ℕ → ℕ × ℕ} {f : ℕ → ℚ}

theorem priceCheck_iff (v : Prices) : priceCheck v = true ↔
    budgetCheck v = true ∧ ∀ i, 0 < i → i ≤ v.q → Even i → widthCheck v i = true := by
  simp only [priceCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  apply and_congr_right
  intro _
  constructor
  · rintro h i hi hiq ⟨k,rfl⟩
    simpa only [show 2*(k-1+1) = k+k by omega] using h (k-1) (by omega)
  intro h i hi
  exact h _ (by omega) (by omega) (even_two_mul _)

private theorem bin_sound (h : Removal v S a f) (hS : IsLegalRemoval γ S)
    (hr : 0 < r) (hrR : r ≤ v.R)
    (hi : 0 < S.card) (hD : 0 < v.D)
    (hj : (↑(S.card * j : ℕ) : ℚ) ≤ (∑ s ∈ range S.card, f s) * v.D)
    (hc : bins v S.card j m = true) :
    ∃ b : ℕ × ℕ, ∃ e : Levels, (b.1:ℚ) * negVal v.q S ≤ b.2 * posVal v.q r S ∧
      (units > charge v v.reserve b → ∀ k ∈ Ico 1 S.card,
        ((gain v S.card k e).1:ℚ) * negVal v.q S ≤
          (gain v S.card k e).2 * widthGain v.q r S k) ∧
      units ≤ charge v v.reserve b + extra v S.card e v.pay := by
  induction m generalizing j with
  | zero => simp [bins] at hc
  | succ m ih =>
    have hm : S.card*j ≤ v.maxSum S.card * v.D := by
      have he := hj.trans (mul_le_mul_of_nonneg_right h.total (Nat.cast_nonneg v.D))
      exact_mod_cast he
    rw [bins, ite_eq_right hm.not_gt] at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hlo,hc⟩ := hc
    have hb := h.reserve hr hrR hD hlo hj
    rcases hc with hp | ⟨⟨ht,hu⟩,hc⟩
    · exact ⟨_,Levels.high v S.card j,hb,fun hg => (hg.not_ge hp).elim,
        hp.trans (Nat.le_add_right _ _)⟩
    rcases le_total ((∑ s ∈ range S.card, f s) * v.D) (↑(S.card*(j+1):ℕ):ℚ) with hh | hh
    · exact ⟨_,_,hb,fun _ _ hk => h.gain hS hr hrR hi (mem_Ico.mp hk).2.le hD ht hh,hu⟩
    exact ih hh hc

theorem prices_sound (hβ : β.colLen 0 = r) (htail : r + 1 ≤ β.rowLen (r - 1))
    (hle : γ ≤ β) (hrow : β.rowLen 0 ≤ v.q)
    (hr : 1 ≤ r) (hrR : r ≤ v.R) (ha : β.card ≤ v.area) (he : β.card - r * (r + 1) ≤ v.E)
    (hc : priceCheck v = true) : WidthCertificate γ v.q r := by
  obtain ⟨hb,hc⟩ := (priceCheck_iff v).mp hc
  obtain ⟨A,p,hA,hA',hp,hp',halloc⟩ := allocation hb
  refine ⟨A,p,hA,hA',hp,hp',?_⟩
  intro S hS hi heven
  simp only [budgetCheck,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨⟨_,hR,hD,_⟩,_⟩,_⟩ := hb
  obtain ⟨a,d,hd⟩ := Tableau.columns hβ htail hle hrow hr (hrR.trans_lt hR) hS
  let f (i : ℕ) : ℚ := d i
  have h : Removal v S a f := ⟨hd.heights hle hrR ha he, hd.bij, hd.content, hR⟩
  have ht := hc _ hi hd.count heven
  rw [widthCheck,ite_eq_left h.count_extra] at ht
  have hj : (↑(S.card*v.D:ℕ):ℚ) ≤ (∑ s ∈ range S.card, f s) * v.D := by
    rw [Nat.cast_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := range S.card) fun s hs => h.lower s (mem_range.mp hs))
  obtain ⟨b,e,hu,hg,htot⟩ := bin_sound h hS hr hrR hi hD hj ht
  obtain ⟨h₁,h₂⟩ := h.nonneg r
  exact halloc S.card e (widthGain v.q r S) (negVal v.q S,posVal v.q r S) b
    h₁ h₂ hu (fun _ hk => h.gain_nonneg hS r (mem_Ico.mp hk).2.le) hg htot

end LiebAll.Cycles.Width
