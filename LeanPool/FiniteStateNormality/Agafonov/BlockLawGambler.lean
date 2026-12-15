/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockPrefixLaw
public import LeanPool.FiniteStateNormality.Agafonov.BlockPrefixState
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension

/-!
# Block Law Gambler
-/

@[expose] public section

namespace Agafonov
open scoped BigOperators
noncomputable section
variable {b k : ℕ}

/-- Letter-by-letter realization of a full-support law on aligned blocks.
The wager is the conditional mass of the next-letter cylinder. -/
def blockLawGambler (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) : WeightedGambler α (BlockPrefixState b k) where
  step := blockPrefixStep hk
  start := blockPrefixStart hk
  factor q a := (β.blockPrefixMass (q.val ++ [a]) / β.blockPrefixMass q.val) / α.prob a
  factor_nonneg q a := div_nonneg
    (div_nonneg (β.blockPrefixMass_nonneg _) (β.blockPrefixMass_nonneg _)) (α.nonneg a)
  fair q := by
    have hm : β.blockPrefixMass q.val ≠ 0 := ne_of_gt
      (β.blockPrefixMass_pos hβ α.alphabet_pos q.val q.property.le)
    simp_rw [mul_div_cancel₀ _ (ne_of_gt (hα _))]
    rw [← Finset.sum_div, β.sum_blockPrefixMass_append q.val q.property, div_self hm]

theorem blockLawGambler_positive (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) : (blockLawGambler α hα hk β hβ).Positive := by
  intro q a
  exact div_pos (div_pos
    (β.blockPrefixMass_pos hβ α.alphabet_pos _ (by simp; have := q.property; omega))
    (β.blockPrefixMass_pos hβ α.alphabet_pos _ q.property.le)) (hα a)

theorem blockLawGambler_rational (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (hr : ∀ i, ∃ r : ℚ, (r : ℝ) = β.prob i) :
    (blockLawGambler α hα hk β hβ).RationalWagers := by
  intro q a
  obtain ⟨r, hrmass⟩ := β.blockPrefixMass_rational hr (q.val ++ [a])
  obtain ⟨s, hs⟩ := β.blockPrefixMass_rational hr q.val
  refine ⟨r / s, ?_⟩
  change ((r / s : ℚ) : ℝ) = α.prob a *
    ((β.blockPrefixMass (q.val ++ [a]) / β.blockPrefixMass q.val) / α.prob a)
  rw [Rat.cast_div, hrmass, hs, mul_div_cancel₀ _ (ne_of_gt (hα a))]

theorem blockLawGambler_run (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (q : BlockPrefixState b k) (w : List (Fin b)) :
    (blockLawGambler α hα hk β hβ).run q w = (blockPrefixMachine hk).run q w := rfl

/-- Exact telescoping identity, including any proper initial block prefix.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (19), Equation (32) (part). -/
theorem blockLawGambler_capital_partial (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (q : BlockPrefixState b k) (v : List (Fin b))
    (hv : q.val.length + v.length ≤ k) :
    (blockLawGambler α hα hk β hβ).capital q v =
      β.blockPrefixMass (q.val ++ v) / (β.blockPrefixMass q.val * α.wordMass v) := by
  let G := blockLawGambler α hα hk β hβ
  change G.capital q v = _
  induction v generalizing q with
  | nil =>
    have hm := ne_of_gt (β.blockPrefixMass_pos hβ α.alphabet_pos q.val q.property.le)
    simp [WeightedGambler.capital, hm]
  | cons a v ih =>
    have hm := ne_of_gt (β.blockPrefixMass_pos hβ α.alphabet_pos q.val q.property.le)
    have ha := ne_of_gt (hα a)
    rw [WeightedGambler.capital, LetterDistribution.wordMass_cons]
    by_cases h : (q.val ++ [a]).length < k
    · let q' : BlockPrefixState b k := ⟨q.val ++ [a], h⟩
      have hv' : q'.val.length + v.length ≤ k := by
        change (q.val ++ [a]).length + v.length ≤ k
        simp only [List.length_append, List.length_singleton]
        simp only [List.length_cons] at hv
        omega
      have hs : G.step q a = q' := by
        change blockPrefixStep hk q a = q'
        rw [blockPrefixStep, dite_eq_left h]
      rw [hs, ih q' hv']
      have hm' := ne_of_gt (β.blockPrefixMass_pos hβ α.alphabet_pos q'.val q'.property.le)
      change ((β.blockPrefixMass (q.val ++ [a]) / β.blockPrefixMass q.val) / α.prob a) *
        (β.blockPrefixMass ((q.val ++ [a]) ++ v) /
          (β.blockPrefixMass (q.val ++ [a]) * α.wordMass v)) = _
      simp only [List.append_assoc, List.singleton_append]
      dsimp [q'] at hm'
      field_simp
    · have hnil : v = [] := by
        have hq := q.property
        simp only [List.length_append, List.length_singleton] at h
        simp only [List.length_cons] at hv
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst v
      simp only [WeightedGambler.capital, LetterDistribution.wordMass_nil, mul_one]
      change (β.blockPrefixMass (q.val ++ [a]) / β.blockPrefixMass q.val) / α.prob a = _
      rw [div_div]

/-- At a complete block, the capital is exactly the chosen block likelihood ratio.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (19), Equation (32) (part). -/
theorem blockLawGambler_capital_block (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (w : List (Fin b)) (hw : w.length = k) :
    (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk) w =
      β.blockPrefixMass w / α.wordMass w := by
  rw [blockLawGambler_capital_partial α hα hk β hβ _ _ (by simp [blockPrefixStart, hw])]
  simp [blockPrefixStart]


/-- Every aligned prefix ends in the same reset state. -/
theorem blockLawGambler_run_aligned (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (n : ℕ) :
    (blockLawGambler α hα hk β hβ).run (blockPrefixStart hk) (prefixList x (n*k)) =
      blockPrefixStart hk := by
  rw [blockLawGambler_run]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, prefix_add, Selector.run_append, ih]
    exact blockPrefixMachine_run_block hk _ (prefix_length _ _)

/-- A genuine finite-state gambler realizes the exact product of block likelihood ratios.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (19), Equation (32) (part). -/
theorem blockLawGambler_capital_product (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (n : ℕ) :
    (blockLawGambler α hα hk β hβ).capital (blockPrefixStart hk) (prefixList x (n*k)) =
      ∏ i ∈ Finset.range n,
        β.blockPrefixMass (prefixList (fun j => x (i*k+j)) k) /
          α.wordMass (prefixList (fun j => x (i*k+j)) k) := by
  induction n with
  | zero => simp [WeightedGambler.capital]
  | succ n ih =>
    rw [Nat.succ_mul, prefix_add, WeightedGambler.capital_append,
      blockLawGambler_run_aligned, ih, Finset.prod_range_succ,
      blockLawGambler_capital_block α hα hk β hβ _ (prefix_length _ _)]

/-- The same realization uses the existing source alpha-s-gale definition.
Huang, Lutz, Mayordomo, Stull (2021), ADSD, Equation (34) (part). -/
theorem blockLawGambler_gale_product (α : LetterDistribution b) (hα : α.FullSupport)
    (hk : 0 < k) (β : LetterDistribution (Fintype.card (Fin k → Fin b)))
    (hβ : β.FullSupport) (x : ℕ → Fin b) (s : ℝ) (n : ℕ) :
    (blockLawGambler α hα hk β hβ).galeValue s (blockPrefixStart hk)
        (prefixList x (n*k)) =
      α.wordMass (prefixList x (n*k)) ^ (1-s) *
        ∏ i ∈ Finset.range n,
          β.blockPrefixMass (prefixList (fun j => x (i*k+j)) k) /
            α.wordMass (prefixList (fun j => x (i*k+j)) k) := by
  rw [WeightedGambler.galeValue, blockLawGambler_capital_product]

end
end Agafonov
