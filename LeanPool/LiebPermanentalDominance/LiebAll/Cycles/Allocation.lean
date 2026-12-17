/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.PriceCheck

/-! # Converting integral payments into fractions of the Newton terms -/

public section
namespace LiebAll.Cycles.Width
open Finset

private abbrev Entries := List (ℕ × ℕ × ℕ)

private def paid (l : Entries) (i k : ℕ) : ℕ :=
  (l.map fun z => if z.1 = i ∧ z.2.1 = k then z.2.2 else 0).sum

private theorem spent (l : Entries) (q k : ℕ) :
    (∑ i ∈ Icc (k+1) q, paid l i k) ≤
      (l.map fun z => if z.2.1 = k then z.2.2 else 0).sum := by
  induction l with
  | nil => simp [paid]
  | cons z l ih =>
    simp only [paid, List.map_cons,List.sum_cons,sum_add_distrib]
    apply Nat.add_le_add _ ih
    by_cases he : z.2.1 = k
    · simp only [he,and_true,ite_true,sum_ite_eq]
      split <;> omega
    · simp [he]

private theorem charge_bound {v : Prices} {b : ℕ × ℕ} {x y : ℚ}
    (w : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : (b.1 : ℚ) * x ≤ b.2 * y) :
    (charge v w b : ℚ) * x * v.scale ≤ (units:ℚ) * (w*y) := by
  rcases b.2.eq_zero_or_pos with hz|hp
  · have hnonneg : (0 : ℚ) ≤ units * (w * y) := by positivity
    simpa only [charge, hz, mul_zero, Nat.div_zero, Nat.cast_zero, zero_mul] using hnonneg
  have hh : (charge v w b : ℚ) * (v.scale * (b.2:ℚ)) ≤ units * (w:ℚ) * b.1 := by
    exact_mod_cast Nat.div_mul_le_self (units*w*b.1) (v.scale*b.2)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℚ) |>.mpr hp)
  linarith only [mul_le_mul_of_nonneg_right hh hx,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (units:ℚ)*w by positivity)]

private theorem extra_bound {v : Prices} {i : ℕ} {e : Levels} {f : ℕ → ℚ} {x : ℚ}
    (l : Entries) (hl : ∀ z ∈ l, 1 ≤ z.2.1 ∧ z.2.1 < z.1 ∧ z.1 ≤ v.q)
    (hx : 0 ≤ x) (hf : ∀ k ∈ Ico 1 i, 0 ≤ f k)
    (hg : ∀ k ∈ Ico 1 i, ((gain v i k e).1 : ℚ) * x ≤ (gain v i k e).2 * f k) :
    (extra v i e l : ℚ) * x * v.scale ≤
      (units:ℚ) * ∑ k ∈ Ico 1 i, (paid l i k:ℚ) * f k := by
  induction l with
  | nil => simp [extra,paid]
  | cons z l ih =>
    have h₁ := hl z List.mem_cons_self
    specialize ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    simp only [paid, extra,List.map_cons,List.sum_cons,Nat.cast_add,add_mul,sum_add_distrib,mul_add]
    apply add_le_add _ ih
    by_cases hi : z.1 = i
    · have hk := mem_Ico.mpr (show 1 ≤ z.2.1 ∧ z.2.1 < i from ⟨h₁.1,h₁.2.1.trans_eq hi⟩)
      simp only [hi,ite_true,true_and,Nat.cast_ite,Nat.cast_zero,ite_mul,zero_mul,
        sum_ite_eq,ite_eq_left hk]
      exact charge_bound _ hx (hf _ hk) (hg _ hk)
    · simp [hi]

theorem allocation {v : Prices} (hb : budgetCheck v = true) :
    ∃ a : ℚ, ∃ p : ℕ → ℕ → ℚ, 0 ≤ a ∧ a ≤ 1 ∧ (∀ i k, 0 ≤ p i k) ∧
      (∀ k ∈ Ico 1 v.q, a + ∑ i ∈ Icc (k+1) v.q, p i k ≤ 1) ∧
      ∀ (i : ℕ) (e : Levels) (f : ℕ → ℚ) (u : ℚ × ℚ) (b : ℕ × ℕ),
        0 ≤ u.1 → 0 ≤ u.2 → (b.1 : ℚ)*u.1 ≤ b.2*u.2 →
        (∀ k ∈ Ico 1 i, 0 ≤ f k) →
        (units > charge v v.reserve b → ∀ k ∈ Ico 1 i,
          ((gain v i k e).1:ℚ)*u.1 ≤ (gain v i k e).2*f k) →
        units ≤ charge v v.reserve b + extra v i e v.pay →
        u.1 ≤ a * u.2 + ∑ k ∈ Ico 1 i, p i k * f k := by
  simp only [budgetCheck, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range] at hb
  obtain ⟨⟨⟨_,_,_,hs,hr⟩,hl⟩,hf⟩ := hb
  have hs' : (0:ℚ) < v.scale := Nat.cast_pos.mpr hs
  refine ⟨v.reserve / (v.scale:ℚ),fun i k => paid v.pay i k / (v.scale:ℚ),by positivity,
    (div_le_one hs').mpr (Nat.cast_le.mpr hr),fun _ _ => by positivity,?_,?_⟩
  · intro k hk
    rw [← sum_div,← add_div, div_le_one hs']
    exact_mod_cast (Nat.add_le_add_left (spent v.pay v.q k) v.reserve).trans
      (hf k (mem_Ico.mp hk).2)
  intro i e f u b hx hy hraw hpos hgain hu
  have h₁ := charge_bound (v := v) (b := b) v.reserve hx hy hraw
  have h₂ : (units:ℚ)*u.1*v.scale ≤ (units:ℚ) *
      (v.reserve*u.2 + ∑ k ∈ Ico 1 i, (paid v.pay i k:ℚ)*f k) := by
    rw [mul_add]
    by_cases h : units > charge v v.reserve b
    · have h₃ := extra_bound (v := v) (e := e) v.pay hl hx hpos (hgain h)
      refine le_trans ?_ (add_le_add h₁ h₃)
      rw [← add_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hu) hx) hs'.le
    · refine le_trans ?_ (le_add_of_le_of_nonneg h₁
        (mul_nonneg (by positivity) (sum_nonneg fun k hk =>
          mul_nonneg (by positivity) (hpos k hk))))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (le_of_not_gt h)) hx) hs'.le
  rw [mul_assoc] at h₂
  have h₃ := le_of_mul_le_mul_left h₂ (show (0:ℚ) < units by unfold units; positivity)
  simp_rw [div_mul_eq_mul_div,← sum_div,← add_div]
  exact (le_div_iff₀ hs').mpr h₃

end LiebAll.Cycles.Width
