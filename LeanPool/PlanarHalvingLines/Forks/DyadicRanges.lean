/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.NodeValues

/-! # Nested dyadic ranges of a path -/

@[expose] public section

namespace Halving.Forks

open Finset Real

/-- The p l given by `θ + cidx θ n s₀ * cw n`. -/
noncomputable def pL (θ s₀ : ℝ) (n : ℕ) : ℝ := θ + cidx θ n s₀ * cw n

theorem pL_le (θ s₀ : ℝ) (n : ℕ) : pL θ s₀ n ≤ s₀ := (@mem_cell θ n s₀).1

theorem lt_pR (θ s₀ : ℝ) (n : ℕ) : s₀ < pL θ s₀ n + cw n := by
  have := (@mem_cell θ n s₀).2; unfold pL; linarith

theorem mem_path_cell {θ s₀ x : ℝ} {n : ℕ} :
    cidx θ n x = cidx θ n s₀ ↔ pL θ s₀ n ≤ x ∧ x < pL θ s₀ n + cw n := by
  rw [cidx_eq_iff]; unfold pL; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem path_nested (θ s₀ : ℝ) {n n' : ℕ} (h : n ≤ n') :
    pL θ s₀ n ≤ pL θ s₀ n' ∧ pL θ s₀ n' + cw n' ≤ pL θ s₀ n + cw n := by
  obtain ⟨d, rfl⟩ : ∃ d, n' = n + d := ⟨n' - n, by omega⟩
  have hw' := cw_pos (n + d)
  have hin : ∀ x, pL θ s₀ (n + d) ≤ x → x < pL θ s₀ (n + d) + cw (n + d) →
      pL θ s₀ n ≤ x ∧ x < pL θ s₀ n + cw n := by
    intro x h1 h2
    have : cidx θ (n + d) x = cidx θ (n + d) s₀ := mem_path_cell.mpr ⟨h1, h2⟩
    apply mem_path_cell.mp
    rw [← cidx_div θ n d x, ← cidx_div θ n d s₀, this]
  constructor
  · exact (hin _ le_rfl (by linarith)).1
  · by_contra hc
    push Not at hc
    have := hin (max (pL θ s₀ (n + d)) (pL θ s₀ n + cw n)) (le_max_left _ _)
      (by rw [max_lt_iff]; exact ⟨by linarith, hc⟩)
    linarith [le_max_right (pL θ s₀ (n + d)) (pL θ s₀ n + cw n)]

theorem path_half (θ s₀ : ℝ) (n : ℕ) :
    (pL θ s₀ (n + 1) = pL θ s₀ n ∧ cidx θ (n + 1) s₀ = 2 * cidx θ n s₀) ∨
      (pL θ s₀ (n + 1) = pL θ s₀ n + cw (n + 1) ∧ cidx θ (n + 1) s₀ = 2 * cidx θ n s₀ + 1) := by
  have hc := cw_succ n
  rcases cidx_succ_cases θ n s₀ with h | h
  · left; refine ⟨?_, h⟩
    unfold pL; rw [h, hc]; push_cast; ring
  · right; refine ⟨?_, h⟩
    unfold pL; rw [h, hc]; push_cast; ring

/--
The sibling l given by `if pL θ s₀ (n + 1) = pL θ s₀ n then pL θ s₀ n + cw (n + 1) else pL θ
s₀ n`.
-/
noncomputable def sibL (θ s₀ : ℝ) (n : ℕ) : ℝ :=
  if pL θ s₀ (n + 1) = pL θ s₀ n then pL θ s₀ n + cw (n + 1) else pL θ s₀ n

theorem mem_sib_iff {θ s₀ x : ℝ} {n : ℕ} :
    (cidx θ n x = cidx θ n s₀ ∧ cidx θ (n + 1) x ≠ cidx θ (n + 1) s₀) ↔
      sibL θ s₀ n ≤ x ∧ x < sibL θ s₀ n + cw (n + 1) := by
  have hc := cw_succ n
  have hw := cw_pos (n + 1)
  rw [mem_path_cell, Ne, mem_path_cell]
  unfold sibL
  rcases path_half θ s₀ n with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [ite_eq_left h1, h1]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      push Not at a3
      have := a3 a1
      constructor <;> linarith
    · rintro ⟨a1, a2⟩
      refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith⟩
  · have hne : ¬ (pL θ s₀ n + cw (n + 1) = pL θ s₀ n) := by linarith
    rw [h1, ite_eq_right hne]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3⟩
      by_contra hc'
      push Not at hc'
      have : pL θ s₀ n + cw (n + 1) ≤ x := by
        by_contra h; push Not at h; exact absurd (hc' a1) (not_le.mpr h)
      exact a3 ⟨this, by linarith⟩
    · rintro ⟨a1, a2⟩
      exact ⟨⟨a1, by linarith⟩, fun h => by linarith [h.1]⟩

theorem sib_side (θ s₀ : ℝ) (n : ℕ) :
    (sibL θ s₀ n = pL θ s₀ (n + 1) + cw (n + 1) ∧ s₀ < sibL θ s₀ n) ∨
      (sibL θ s₀ n + cw (n + 1) = pL θ s₀ (n + 1) ∧ sibL θ s₀ n + cw (n + 1) ≤ s₀) := by
  have hc := cw_succ n
  have hs := pL_le θ s₀ (n + 1)
  have hs2 := lt_pR θ s₀ (n + 1)
  unfold sibL
  rcases path_half θ s₀ n with ⟨h1, _⟩ | ⟨h1, _⟩
  · left; rw [ite_eq_left h1, h1]; exact ⟨rfl, by linarith⟩
  · right
    have hne : ¬ (pL θ s₀ n + cw (n + 1) = pL θ s₀ n) := by linarith [cw_pos (n + 1)]
    rw [h1] at hs ⊢
    rw [ite_eq_right hne]
    exact ⟨rfl, hs⟩

/-- The numerical in dyadic range used in the forks estimate. -/
def inDyadicRange (s₀ : ℝ) (pos : Bool) (i : ℤ) (x : ℝ) : Prop :=
  (if pos then 0 < x - s₀ else x - s₀ < 0) ∧ (2 : ℝ) ^ i ≤ |x - s₀| ∧ |x - s₀| < (2 : ℝ) ^ (i + 1)

/--
The existence condition `∃ x, sibL θ s₀ n ≤ x ∧ x < sibL θ s₀ n + cw (n + 1) ∧ inDyadicRange
s₀ pos i x`.
-/
def sibMeets (θ s₀ : ℝ) (pos : Bool) (i : ℤ) (n : ℕ) : Prop :=
  ∃ x, sibL θ s₀ n ≤ x ∧ x < sibL θ s₀ n + cw (n + 1) ∧ inDyadicRange s₀ pos i x
theorem cw_eq_zpow (n : ℕ) : cw n = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  unfold cw
  rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]
theorem sib_pair {θ s₀ : ℝ} {pos : Bool} {i : ℤ} {n1 n2 : ℕ} (h12 : n1 < n2)
    (h1 : sibMeets θ s₀ pos i n1) (h2 : sibMeets θ s₀ pos i n2) :
    cw n2 = (2 : ℝ) ^ (i + 1) := by
  obtain ⟨x1, a1, b1, c1⟩ := h1
  obtain ⟨x2, a2, b2, c2⟩ := h2
  obtain ⟨hn1, hn2⟩ := path_nested θ s₀ (show n1 + 1 ≤ n2 from h12)
  have hc1 := cw_succ n1
  have hc2 := cw_succ n2
  have hw2 := cw_pos (n2 + 1)
  have hs2 := pL_le θ s₀ n2
  have hs2' := lt_pR θ s₀ n2
  unfold inDyadicRange at c1 c2
  have hsib2 : pL θ s₀ n2 ≤ sibL θ s₀ n2 ∧ sibL θ s₀ n2 + cw (n2 + 1) ≤ pL θ s₀ n2 + cw n2 := by
    unfold sibL; split_ifs <;> constructor <;> linarith
  have hup : (2 : ℝ) ^ i < cw n2 := by
    have : |x2 - s₀| < cw n2 := by rw [abs_lt]; constructor <;> linarith
    linarith [c2.2.1]
  have hlow : cw n2 < 2 * (2 : ℝ) ^ (i + 1) := by
    rcases sib_side θ s₀ n1 with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases sib_side θ s₀ n2 with ⟨e2,
        f2⟩ | ⟨e2, f2⟩
    · have hx1 : x1 - s₀ < 2 ^ (i + 1) := by
        have := c1.2.2; rw [abs_of_pos (by linarith)] at this; exact this
      have : cw n2 / 2 < x1 - s₀ := by
        have : pL θ s₀ (n1 + 1) + cw (n1 + 1) ≥ pL θ s₀ n2 + cw n2 := hn2
        rw [hc2] at e2 hw2
        linarith
      linarith
    · exfalso
      cases pos
      · simp at c1; linarith
      · simp at c2; linarith
    · exfalso
      cases pos
      · simp at c2; linarith
      · simp at c1; linarith
    · have hx1 : s₀ - x1 < 2 ^ (i + 1) := by
        have := c1.2.2; rw [abs_of_neg (by linarith)] at this; linarith
      have : cw n2 / 2 ≤ s₀ - x1 := by
        rw [hc2] at e2 hw2
        linarith
      linarith
  rw [cw_eq_zpow] at hup hlow ⊢
  have hlow' : (2 : ℝ) ^ (1 - (n2 : ℤ)) < (2 : ℝ) ^ (i + 2) := by
    rw [show i + 2 = (i + 1) + 1 by ring, zpow_add_one₀ (by norm_num)]; linarith
  have e1 : i < 1 - (n2 : ℤ) := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hup
  have e2 : 1 - (n2 : ℤ) < i + 2 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlow'
  have : 1 - (n2 : ℤ) = i + 1 := by omega
  rw [this]
open Classical in
theorem sib_dyadicRange_count (θ s₀ : ℝ) (pos : Bool) (i : ℤ) (S : Finset ℕ) :
    (S.filter (fun n => sibMeets θ s₀ pos i n)).card ≤ 2 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨n1, h1, n2, h2, n3, h3, h12, h13, h23⟩ := Finset.two_lt_card.mp hc
  rw [Finset.mem_filter] at h1 h2 h3
  have key : ∀ a b c : ℕ, a < b → a < c → b ≠ c → sibMeets θ s₀ pos i a → sibMeets θ s₀ pos i b →
      sibMeets θ s₀ pos i c → False := by
    intro a b c hab hac hbc ha hb hc
    have e1 := sib_pair hab ha hb
    have e2 := sib_pair hac ha hc
    rw [← e2] at e1
    unfold cw at e1
    have : (2 : ℝ) ^ b = 2 ^ c := by
      have h2b : (0 : ℝ) < 2 ^ b := by positivity
      have h2c : (0 : ℝ) < 2 ^ c := by positivity
      field_simp at e1; linarith
    exact hbc (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this))
  rcases lt_trichotomy n1 n2 with a | a | a <;> rcases lt_trichotomy n1 n3 with b | b | b <;>
    rcases lt_trichotomy n2 n3 with c | c | c
  all_goals first
    | exact h12 a | exact h13 b | exact h23 c
    | exact key n1 n2 n3 a b h23 h1.2 h2.2 h3.2
    | exact key n2 n1 n3 a c h13 h2.2 h1.2 h3.2
    | exact key n3 n1 n2 b c h12 h3.2 h1.2 h2.2
    | omega

end Halving.Forks
