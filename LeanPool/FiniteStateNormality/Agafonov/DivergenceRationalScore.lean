/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.RationalLogScore
public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence

/-!
# Divergence Rational Score
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped ENNReal
noncomputable section

open Classical in
/-- A fixed rational law achieves every score threshold strictly below the
limsup divergence, on infinitely many empirical laws. -/
theorem LetterDistribution.exists_rational_score_of_lt_limsup {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (μ : ℕ → LetterDistribution b)
    (r : ℝ) (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < limsup (fun n => (μ n).klBits α) atTop) :
    ∃ β : LetterDistribution b, β.FullSupport ∧
      (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
      ∃ᶠ n in atTop, r < (μ n).logScore β α := by
  obtain ⟨s, hs0, hrs, hslim⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hrs' : r < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hrs
  apply α.exists_frequent_rational_score α.alphabet_pos hα μ r (s-r) (sub_pos.mpr hrs')
  have hf : ∃ᶠ n in atTop, ENNReal.ofReal s < (μ n).klBits α :=
    frequently_lt_of_lt_limsup (h := hslim)
  apply hf.mono
  intro n hn
  have hn' := (ENNReal.ofReal_lt_iff_lt_toReal hs0
    ((μ n).klBits_ne_top_of_fullSupport_right α hα)).mp hn
  linarith

open Classical in
/-- Source-normalized quantitative scoring witness. One block length and one
strictly positive rational block law work at infinitely many complete-block prefixes. -/
theorem exists_rational_block_score_of_lt_upperDivergence {b : ℕ}
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (r : ℝ) (hr : 0 ≤ r) (h : ENNReal.ofReal r < upperDivergence x α) :
    ∃ k : ℕ, 0 < k ∧
      ∃ β : LetterDistribution (Fintype.card (Fin k → Fin b)), β.FullSupport ∧
        (∀ a, ∃ q : ℚ, (q : ℝ) = β.prob a) ∧
        ∃ᶠ n in atTop, r <
          (empiricalBlockLaw x k n).logScore β (α.blockLaw k) / (k : ℝ) := by
  obtain ⟨j, hj⟩ := lt_iSup_iff.mp h
  have ht : ENNReal.ofReal (r * (j+1 : ℕ)) < upperBlockDivergence x α (j+1) := by
    rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl (by simp)) (Or.inl (by simp))).mp hj
  obtain ⟨β, hβ, hrat, hf⟩ := (α.blockLaw (j+1)).exists_rational_score_of_lt_limsup
    (α.blockLaw_fullSupport hα _) (empiricalBlockLaw x (j+1))
    (r * (j+1 : ℕ)) (mul_nonneg hr (Nat.cast_nonneg _)) ht
  refine ⟨j+1, Nat.succ_pos _, β, hβ, hrat, hf.mono ?_⟩
  intro n hn
  exact (lt_div_iff₀ (by positivity : (0 : ℝ) < (j+1 : ℕ))).mpr hn

end
end Agafonov
