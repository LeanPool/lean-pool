/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# The boundary identity for piece costs (Part V, (8.17))

Source: Part V, Section 8.3: "For `b_i = 1{i ∉ R}`, extend `b` by zero immediately outside the piece
list. The exact gauge
contribution to `β ∑_{i ∉ R} c_i^cost` is `∑_{i=0}^{m_N} (b_i - b_{i-1}) ψTilde_i`. There are at
most
`2|R| + 2` nonzero coefficients, all
incident to retained pieces." Deterministic and generic: `Q i` is the raw excess of the piece `i`
(`i < m`), `ψ i` the effective gauge
of the cut `i` (`0 ≤ i ≤ m`) and the normalized piece cost is `β c_i^cost = Q i - ψ (i+1) + ψ i`
(Part V, (8.7));
`b i = 1` if `i < m` and `i ∉ R`, else `0` (`b` is given by a defining hypothesis, `b (-1) = 0` is
read off by the case `i = 0`).
Conclusion: (a) Abel summation `∑_{i ∉ R} (Q i - ψ (i+1) + ψ i) = ∑_{i ∉ R} Q i + ∑_{i=0}^{m} (b i -
b (i-1)) ψ i`; (b) at most `2|R| + 2`
indices `i ≤ m` have a nonzero coefficient; (c) each of them is incident to a retained piece (`i` or
`i - 1` is retained).
Used by `extraction` (retained cost, Part V, (8.9) and Section 8.3). No dependencies.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement

/-- The boundary identity for the sum of piece costs over retained pieces and the count of its
nonzero coefficients
(Part V, Section 8.3). -/
theorem boundary_cuts (m : ℕ) (R : Finset ℕ) (hR : R ⊆ Finset.range m) (Q ψ : ℕ → ℝ) (b : ℕ → ℝ)
    (hb : ∀ i, b i = if i < m ∧ i ∉ R then 1 else 0) :
    (∑ i ∈ Finset.range m \ R, (Q i - ψ (i + 1) + ψ i) =
      ∑ i ∈ Finset.range m \ R, Q i +
        ∑ i ∈ Finset.range (m + 1), (b i - (if i = 0 then 0 else b (i - 1))) * ψ i) ∧
    (((Finset.range (m + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1)))).card ≤ 2 *
    R.card + 2) ∧
    (∀ i ∈ (Finset.range (m + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))),
      (i < m ∧ i ∉ R) ∨ (1 ≤ i ∧ i - 1 < m ∧ i - 1 ∉ R)) := by
  classical
  have _ := hR -- the identity does not use `R ⊆ range m`
  have hbm : b m = 0 := by rw [hb m]; simp
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Abel summation
    have hS : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range m \ R, f i = ∑ i ∈ Finset.range m, b i * f i := by
      intro f
      have hset : Finset.range m \ R = (Finset.range m).filter (fun i => i ∉ R) := by
        ext i; simp [Finset.mem_sdiff]
      rw [hset, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [hb i]
      simp [hi']
    have h1 : ∑ i ∈ Finset.range m \ R, (Q i - ψ (i + 1) + ψ i) =
        ∑ i ∈ Finset.range m \ R, Q i + ∑ i ∈ Finset.range m \ R, (ψ i - ψ (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    congr 1
    rw [hS (fun i => ψ i - ψ (i + 1))]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [Finset.sum_range_succ (fun i => b i * ψ i), hbm,
      Finset.sum_range_succ' (fun i => (if i = 0 then 0 else b (i - 1)) * ψ i)]
    simp
  · -- (b) at most `2 |R| + 2` nonzero coefficients
    have hsub : (Finset.range (m + 1)).filter (fun i => b i ≠ (if i = 0 then 0 else b (i - 1))) ⊆
        insert 0 (insert m (R ∪ R.image (· + 1))) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨hi1, hi2⟩ := hi
      have him : i < m + 1 := Finset.mem_range.mp hi1
      by_contra hcon
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, not_or, not_exists,
        not_and] at hcon
      obtain ⟨h0, hm, hR1, hR2⟩ := hcon
      apply hi2
      have him' : i < m := by omega
      have hbi : b i = 1 := by rw [hb i]; simp [him', hR1]
      have hi0 : i ≠ 0 := h0
      have hpos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      have hprev : i - 1 ∉ R := fun h => hR2 (i - 1) h (by omega)
      have hbp : b (i - 1) = 1 := by rw [hb (i - 1)]; simp [hprev]; omega
      simp [hbi, hi0, hbp]
    calc _ ≤ (insert 0 (insert m (R ∪ R.image (· + 1)))).card := Finset.card_le_card hsub
      _ ≤ (insert m (R ∪ R.image (· + 1))).card + 1 := Finset.card_insert_le _ _
      _ ≤ (R ∪ R.image (· + 1)).card + 1 + 1 := by
        gcongr; exact Finset.card_insert_le _ _
      _ ≤ R.card + (R.image (· + 1)).card + 1 + 1 := by
        gcongr; exact Finset.card_union_le _ _
      _ ≤ 2 * R.card + 2 := by
        have := Finset.card_image_le (s := R) (f := (· + 1))
        omega
  · -- (c) incidence with a retained piece
    intro i hi
    rw [Finset.mem_filter] at hi
    obtain ⟨_, hne⟩ := hi
    by_cases hi1 : i < m ∧ i ∉ R
    · exact Or.inl hi1
    · right
      have hbi : b i = 0 := by rw [hb i]; simp [hi1]
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · simp [hbi] at hne
      · simp only [show i ≠ 0 by omega, ↓reduceIte] at hne
        by_cases h2 : i - 1 < m ∧ i - 1 ∉ R
        · exact ⟨hpos, h2.1, h2.2⟩
        · exfalso
          apply hne
          rw [hbi, hb (i - 1)]
          simp [h2]

end AhlbergHoffman.Strict.Improvement
