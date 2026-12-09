/-
Copyright (c) 2026 Dwij Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dwij Mehta
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Field

/-!
Lemma 5.1 (Few layers), auxiliary file 1: pure combinatorics.

* `kst3`: a bipartite graph between two sets of at most `N` points with no `K_{3,m+1}`
  (three points on the first side, `m + 1` on the second) has at most
  `2 N + N D + m N³ / D²` edges, for every `D > 0` (Kővári–Sós–Turán; with `D = N^(2/3)`
  this is `O(N^(5/3))`);
* `card_le_of_no_cross`: a set of cells `(a, b)` containing no two cells `(a, b)`, `(a', b')`
  with `a + 2 ≤ a'` and `b' + 2 ≤ b` has at most `2 (#rows + #columns)` elements.
-/

@[expose] public section

open Finset

namespace RareDistances.FewAux

/-! ### Kővári–Sós–Turán for `K_{3,m+1}` -/

theorem six_mul_choose_three (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have h1 : (n + 2) * (n + 1).choose 2 = (n + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (n + 1) 2
  have h2 : (n + 1) * n.choose 1 = (n + 1).choose 2 * 2 := Nat.add_one_mul_choose_eq n 1
  rw [Nat.choose_one_right] at h2
  have e1 : 6 * (n + 2).choose 3 = 2 * ((n + 2).choose 3 * 3) := by ring
  have e2 : 2 * ((n + 2) * (n + 1).choose 2) = (n + 2) * ((n + 1).choose 2 * 2) := by ring
  rw [e1, ← h1, e2, ← h2]
  ring

theorem sub_two_pow_le (d : ℕ) : (d - 2) ^ 3 ≤ 6 * d.choose 3 := by
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d - 2 = 0 := by omega
    rw [this]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    rw [six_mul_choose_three, Nat.add_sub_cancel]
    have h1 : n * n ≤ (n + 2) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    calc n ^ 3 = n * n * n := by ring
      _ ≤ (n + 2) * (n + 1) * n := Nat.mul_le_mul_right _ h1

theorem six_mul_choose_three_le (m : ℕ) : 6 * m.choose 3 ≤ m ^ 3 := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    rw [six_mul_choose_three]
    have h1 : (n + 2) * (n + 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_left _ (by omega)
    calc (n + 2) * (n + 1) * n ≤ (n + 2) * (n + 2) * (n + 2) := Nat.mul_le_mul h1 (by omega)
      _ = (n + 2) ^ 3 := by ring

theorem card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (Q : Finset β) (E : Finset (α × β)) (hE : E ⊆ P ×ˢ Q) :
    #E = ∑ p ∈ P, #(Q.filter fun q => (p, q) ∈ E) := by
  have h1 : E = (P ×ˢ Q).filter (fun x => x ∈ E) := by
    ext x
    simp only [mem_filter, iff_and_self]
    exact fun h => hE h
  conv_lhs => rw [h1]
  rw [card_filter, sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [card_filter]

/-- The number of edges is the sum of the degrees on the second side. -/
theorem card_eq_sum_deg_right {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (Q : Finset β) (E : Finset (α × β)) (hE : E ⊆ P ×ˢ Q) :
    #E = ∑ q ∈ Q, #(P.filter fun p => (p, q) ∈ E) := by
  have h1 : E = (P ×ˢ Q).filter (fun x => x ∈ E) := by
    ext x
    simp only [mem_filter, iff_and_self]
    exact fun h => hE h
  conv_lhs => rw [h1]
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun q _ => ?_
  rw [card_filter]

/-- Double count of the pairs `(q, T)`, `T` a set of three neighbours of `q`: every `T` has
at most `m` common neighbours. -/
theorem sum_choose_le {α β : Type*} [DecidableEq α] [DecidableEq β] (P : Finset α)
    (Q : Finset β) (E : Finset (α × β)) (m : ℕ)
    (hfree : ∀ P' ⊆ P, ∀ Q' ⊆ Q, #P' = 3 → #Q' = m + 1 → ¬ P' ×ˢ Q' ⊆ E) :
    ∑ q ∈ Q, (#(P.filter fun p => (p, q) ∈ E)).choose 3 ≤ m * (#P).choose 3 := by
  have h1 : ∀ q ∈ Q, (#(P.filter fun p => (p, q) ∈ E)).choose 3 =
      ∑ T ∈ powersetCard 3 P, if T ⊆ P.filter (fun p => (p, q) ∈ E) then 1 else 0 := by
    intro q _
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1.trans (filter_subset _ _), h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ T ∈ powersetCard 3 P,
      (∑ q ∈ Q, if T ⊆ P.filter (fun p => (p, q) ∈ E) then 1 else 0) ≤ m := by
    intro T hT
    rw [← card_filter]
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨Q', hQ', hcard⟩ := exists_subset_card_eq (show m + 1 ≤ _ from hcon)
    refine hfree T (mem_powersetCard.1 hT).1 Q' (hQ'.trans (filter_subset _ _))
      (mem_powersetCard.1 hT).2 hcard ?_
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    exact (mem_filter.1 ((mem_filter.1 (hQ' hx2)).2 hx1)).2
  calc _ ≤ ∑ _T ∈ powersetCard 3 P, m := sum_le_sum h2
    _ = m * (#P).choose 3 := by rw [sum_const, card_powersetCard, smul_eq_mul, mul_comm]

theorem real_aux {x D : ℝ} (hx : 0 ≤ x) (hD : 0 < D) : x ≤ D + x ^ 3 / D ^ 2 := by
  rcases le_or_gt x D with h | h
  · have : 0 ≤ x ^ 3 / D ^ 2 := by positivity
    linarith
  · have h2 : x ≤ x ^ 3 / D ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hx (mul_nonneg (sub_nonneg.2 h.le) (add_nonneg hx hD.le))]
    linarith

/-- **Kővári–Sós–Turán for `K_{3,m+1}`**: no three points of `P` joined to the same `m + 1`
points of `Q`. -/
theorem kst3 {α β : Type*} (P : Finset α) (Q : Finset β)
    (E : Finset (α × β)) (N m : ℕ) (hP : #P ≤ N) (hQ : #Q ≤ N) (hE : E ⊆ P ×ˢ Q)
    (hfree : ∀ P' ⊆ P, ∀ Q' ⊆ Q, #P' = 3 → #Q' = m + 1 → ¬ P' ×ˢ Q' ⊆ E) {D : ℝ}
    (hD : 0 < D) : (#E : ℝ) ≤ 2 * N + N * D + m * (N : ℝ) ^ 3 / D ^ 2 := by
  classical
  set deg : β → ℕ := fun q => #(P.filter fun p => (p, q) ∈ E) with hdeg
  have hE1 : #E = ∑ q ∈ Q, deg q := card_eq_sum_deg_right P Q E hE
  have h2 : ∑ q ∈ Q, (deg q).choose 3 ≤ m * (#P).choose 3 := sum_choose_le P Q E m hfree
  have h3 : ∑ q ∈ Q, (deg q - 2) ^ 3 ≤ m * N ^ 3 := by
    calc ∑ q ∈ Q, (deg q - 2) ^ 3 ≤ ∑ q ∈ Q, 6 * (deg q).choose 3 :=
          sum_le_sum fun q _ => sub_two_pow_le _
      _ = 6 * ∑ q ∈ Q, (deg q).choose 3 := by rw [mul_sum]
      _ ≤ 6 * (m * (#P).choose 3) := Nat.mul_le_mul_left _ h2
      _ = m * (6 * (#P).choose 3) := by ring
      _ ≤ m * (#P) ^ 3 := Nat.mul_le_mul_left _ (six_mul_choose_three_le _)
      _ ≤ m * N ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 3)
  have h4 : ∀ q ∈ Q, (deg q : ℝ) ≤ 2 + D + ((deg q - 2 : ℕ) : ℝ) ^ 3 / D ^ 2 := by
    intro q _
    have hx : (0 : ℝ) ≤ ((deg q - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have := real_aux hx hD
    have h5 : (deg q : ℝ) ≤ ((deg q - 2 : ℕ) : ℝ) + 2 := by
      have : deg q ≤ (deg q - 2) + 2 := by omega
      exact_mod_cast this
    linarith
  have h6 : (#E : ℝ) ≤ ∑ q ∈ Q, (2 + D + ((deg q - 2 : ℕ) : ℝ) ^ 3 / D ^ 2) := by
    rw [hE1, Nat.cast_sum]
    exact sum_le_sum h4
  rw [sum_add_distrib, sum_const, ← sum_div, nsmul_eq_mul] at h6
  have h7 : (∑ q ∈ Q, ((deg q - 2 : ℕ) : ℝ) ^ 3) ≤ m * (N : ℝ) ^ 3 := by exact_mod_cast h3
  have h8 : (#Q : ℝ) ≤ N := by exact_mod_cast hQ
  have h9 : (∑ q ∈ Q, ((deg q - 2 : ℕ) : ℝ) ^ 3) / D ^ 2 ≤ m * (N : ℝ) ^ 3 / D ^ 2 := by
    gcongr
  have h10 : (#Q : ℝ) * (2 + D) ≤ N * (2 + D) := by gcongr
  linarith

/-! ### Cells -/

private theorem three_nat {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (b < a ∧ c < a) ∨ (a < b ∧ c < b) ∨ (a < c ∧ b < c) := by omega

/-- A set of cells with no two cells `(a, b)`, `(a', b')` such that `a + 2 ≤ a'` and
`b' + 2 ≤ b` has at most `2 (#rows + #columns)` elements. -/
theorem card_le_of_no_cross (C : Finset (ℕ × ℕ))
    (hC : ∀ c ∈ C, ∀ c' ∈ C, ¬ (c.1 + 2 ≤ c'.1 ∧ c'.2 + 2 ≤ c.2)) :
    #C ≤ 2 * #(C.image Prod.fst) + 2 * #(C.image Prod.snd) := by
  set below : ℕ × ℕ → Finset (ℕ × ℕ) := fun c => C.filter fun c' => c'.1 = c.1 ∧ c'.2 < c.2
    with hbelow
  set Low := C.filter fun c => #(below c) < 2 with hLow
  set High := C.filter fun c => ¬ #(below c) < 2 with hHigh
  have hsplit : #Low + #High = #C := card_filter_add_card_filter_not _
  -- low cells: at most two per row
  have hlow : #Low ≤ 2 * #(Low.image Prod.fst) := by
    refine card_le_mul_card_image _ 2 fun a _ => ?_
    by_contra hcon
    obtain ⟨c₁, h₁, c₂, h₂, c₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
    obtain ⟨hl₁, e₁⟩ := mem_filter.1 h₁
    obtain ⟨hl₂, e₂⟩ := mem_filter.1 h₂
    obtain ⟨hl₃, e₃⟩ := mem_filter.1 h₃
    obtain ⟨hc₁, hb₁⟩ := mem_filter.1 hl₁
    obtain ⟨hc₂, hb₂⟩ := mem_filter.1 hl₂
    obtain ⟨hc₃, hb₃⟩ := mem_filter.1 hl₃
    have n12 : c₁.2 ≠ c₂.2 := fun h => h12 (Prod.ext (e₁.trans e₂.symm) h)
    have n13 : c₁.2 ≠ c₃.2 := fun h => h13 (Prod.ext (e₁.trans e₃.symm) h)
    have n23 : c₂.2 ≠ c₃.2 := fun h => h23 (Prod.ext (e₂.trans e₃.symm) h)
    have key : ∀ c ∈ C, ∀ d ∈ C, ∀ d' ∈ C, d ≠ d' → d.1 = c.1 → d'.1 = c.1 → d.2 < c.2 →
        d'.2 < c.2 → ¬ #(below c) < 2 := by
      intro c _ d hd d' hd' hne hd1 hd1' hd2 hd2'
      rw [not_lt]
      have : ({d, d'} : Finset (ℕ × ℕ)) ⊆ below c := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_filter.2 ⟨hd, hd1, hd2⟩
        · rw [mem_singleton.1 hx]
          exact mem_filter.2 ⟨hd', hd1', hd2'⟩
      have h := card_le_card this
      rwa [card_pair hne] at h
    rcases three_nat n12 n13 n23 with h | h | h
    · exact key c₁ hc₁ c₂ hc₂ c₃ hc₃ h23 (e₂.trans e₁.symm) (e₃.trans e₁.symm) h.1 h.2 hb₁
    · exact key c₂ hc₂ c₁ hc₁ c₃ hc₃ h13 (e₁.trans e₂.symm) (e₃.trans e₂.symm) h.1 h.2 hb₂
    · exact key c₃ hc₃ c₁ hc₁ c₂ hc₂ h12 (e₁.trans e₃.symm) (e₂.trans e₃.symm) h.1 h.2 hb₃
  -- high cells: at most two per column
  have hhigh : #High ≤ 2 * #(High.image Prod.snd) := by
    refine card_le_mul_card_image _ 2 fun b _ => ?_
    by_contra hcon
    obtain ⟨c₁, h₁, c₂, h₂, c₃, h₃, h12, h13, h23⟩ := two_lt_card.1 (not_le.1 hcon)
    obtain ⟨hl₁, e₁⟩ := mem_filter.1 h₁
    obtain ⟨hl₂, e₂⟩ := mem_filter.1 h₂
    obtain ⟨hl₃, e₃⟩ := mem_filter.1 h₃
    obtain ⟨hc₁, hb₁⟩ := mem_filter.1 hl₁
    obtain ⟨hc₂, hb₂⟩ := mem_filter.1 hl₂
    obtain ⟨hc₃, hb₃⟩ := mem_filter.1 hl₃
    have n12 : c₁.1 ≠ c₂.1 := fun h => h12 (Prod.ext h (e₁.trans e₂.symm))
    have n13 : c₁.1 ≠ c₃.1 := fun h => h13 (Prod.ext h (e₁.trans e₃.symm))
    have n23 : c₂.1 ≠ c₃.1 := fun h => h23 (Prod.ext h (e₂.trans e₃.symm))
    -- a high cell `c` and a cell `d` in the same column at least two rows before it
    have key : ∀ c ∈ C, ¬ #(below c) < 2 → ∀ d ∈ C, d.2 = c.2 → d.1 + 2 ≤ c.1 → False := by
      intro c _ hc d hd hd2 hd1
      rw [not_lt] at hc
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #(below c) by omega)
      obtain ⟨hxC, hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨hyC, hy1, hy2⟩ := mem_filter.1 hy
      have hne : x.2 ≠ y.2 := fun h => hxy (Prod.ext (hx1.trans hy1.symm) h)
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hC d hd x hxC ⟨by omega, by omega⟩
      · exact hC d hd y hyC ⟨by omega, by omega⟩
    have three : ∀ {a b c : ℕ}, a ≠ b → a ≠ c → b ≠ c →
        (b + 2 ≤ a ∨ c + 2 ≤ a) ∨ (a + 2 ≤ b ∨ c + 2 ≤ b) ∨ (a + 2 ≤ c ∨ b + 2 ≤ c) := by
      intro a b c _ _ _
      omega
    rcases three n12 n13 n23 with (h | h) | (h | h) | (h | h)
    · exact key c₁ hc₁ hb₁ c₂ hc₂ (e₂.trans e₁.symm) h
    · exact key c₁ hc₁ hb₁ c₃ hc₃ (e₃.trans e₁.symm) h
    · exact key c₂ hc₂ hb₂ c₁ hc₁ (e₁.trans e₂.symm) h
    · exact key c₂ hc₂ hb₂ c₃ hc₃ (e₃.trans e₂.symm) h
    · exact key c₃ hc₃ hb₃ c₁ hc₁ (e₁.trans e₃.symm) h
    · exact key c₃ hc₃ hb₃ c₂ hc₂ (e₂.trans e₃.symm) h
  have h1 : #(Low.image Prod.fst) ≤ #(C.image Prod.fst) :=
    card_le_card (image_subset_image (filter_subset _ _))
  have h2 : #(High.image Prod.snd) ≤ #(C.image Prod.snd) :=
    card_le_card (image_subset_image (filter_subset _ _))
  omega

end RareDistances.FewAux
