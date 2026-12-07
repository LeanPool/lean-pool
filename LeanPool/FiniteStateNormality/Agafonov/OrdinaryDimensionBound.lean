/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.OrdinaryDimensionUpperBound

/-!
# Ordinary Dimension Bound
-/

@[expose] public section

namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- A source information bound controls KL even when the empirical law has zeros. -/
theorem LetterDistribution.klBits_le_of_log_bound {b : ℕ}
    (μ α : LetterDistribution b) (hα : α.FullSupport) (C : ℝ)
    (hC : ∀ a, -C ≤ Real.log (α.prob a)) :
    μ.klBits α ≤ ENNReal.ofReal (C / Real.log 2) := by
  rw [μ.klBits_of_fullSupport_right α hα]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hp (a : Fin b) : μ.prob a * Real.log (μ.prob a / α.prob a) ≤ μ.prob a * C := by
    by_cases hz : μ.prob a = 0
    · simp [hz]
    · have hpos : 0 < μ.prob a := lt_of_le_of_ne (μ.nonneg a) (Ne.symm hz)
      rw [Real.log_div hz (ne_of_gt (hα a))]
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg a)
      have hl := Real.log_nonpos (μ.nonneg a) (μ.prob_le_one a)
      linarith [hC a]
  have ht := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hp a)
  simpa [← Finset.sum_mul, μ.sum_eq_one] using ht

theorem blockKL_le_of_log_bound {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (c : ℝ)
    (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a)) (k n : ℕ) :
    blockKL x α k n ≤ ENNReal.ofReal (c * k) := by
  have h := (empiricalBlockLaw x k n).klBits_le_of_log_bound (α.blockLaw k)
    (α.blockLaw_fullSupport hα k) (c * k * Real.log 2) (fun a => by
      simpa [LetterDistribution.blockLaw, List.length_ofFn] using
        α.log_wordMass_lower_bound hα c hc (List.ofFn (blockWordEquiv b k a)))
  simpa [blockKL, mul_div_cancel_right₀ _
    (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))] using h

theorem upperDivergence_le_of_log_bound {b : ℕ} (α : LetterDistribution b)
    (hα : α.FullSupport) (x : ℕ → Fin b) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ a, -(c * Real.log 2) ≤ Real.log (α.prob a)) :
    upperDivergence x α ≤ ENNReal.ofReal c := by
  apply iSup_le
  intro k
  have hblock : upperBlockDivergence x α (k+1) ≤ ENNReal.ofReal (c * ((k+1 : ℕ) : ℝ)) := by
    exact limsup_le_of_le (h := Filter.Eventually.of_forall
      (fun n => blockKL_le_of_log_bound α hα x c hc (k+1) n))
  calc
    upperBlockDivergence x α (k+1) / (k+1 : ℕ) ≤
        ENNReal.ofReal (c * ((k+1 : ℕ) : ℝ)) / (k+1 : ℕ) := by gcongr
    _ = ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_natCast]
      exact ENNReal.mul_div_cancel_right (by simp) (by simp)

/-- The divergence is finite under full support, with the source information bound. -/
theorem upperDivergence_le_maxLetterInformation {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b) :
    upperDivergence x α ≤ ENNReal.ofReal (α.maxLetterInformation (by omega)) :=
  upperDivergence_le_of_log_bound α hα x _ (α.maxLetterInformation_pos hα hb).le
    (α.maxLetterInformation_bound hα (by omega))

/-- Positive divergence gives the ordinary dimension upper bound. The real
projection is sound here because the preceding theorem proves finiteness. -/
theorem finiteStateDimension_le_one_sub_divergence {b : ℕ} (hb : 2 ≤ b)
    (α : LetterDistribution b) (hα : α.FullSupport) (x : ℕ → Fin b)
    (hD : 0 < upperDivergence x α) :
    finiteStateDimension α x ≤
      1 - (upperDivergence x α).toReal / α.maxLetterInformation (by omega) := by
  let c := α.maxLetterInformation (by omega)
  let D := (upperDivergence x α).toReal
  have hc : 0 < c := α.maxLetterInformation_pos hα hb
  have hbound := upperDivergence_le_maxLetterInformation hb α hα x
  change upperDivergence x α ≤ ENNReal.ofReal c at hbound
  have hfin : upperDivergence x α ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
  have hDpos : 0 < D := ENNReal.toReal_pos_iff.mpr ⟨hD, lt_top_iff_ne_top.mpr hfin⟩
  have hDc : D ≤ c := by
    have ht := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hbound
    simpa [ENNReal.toReal_ofReal hc.le] using ht
  have ha0 : 0 ≤ 1-D/c := sub_nonneg.mpr ((div_le_one hc).mpr hDc)
  have ha1 : 1-D/c < 1 := by linarith [div_pos hDpos hc]
  change finiteStateDimension α x ≤ 1-D/c
  by_contra h
  have hdim : 1-D/c < finiteStateDimension α x := lt_of_not_ge h
  obtain ⟨s, hslo, hshi⟩ := exists_between (lt_min hdim ha1)
  have hs0 : 0 ≤ s := ha0.trans hslo.le
  have hs1 : s < 1 := hshi.trans_le (min_le_right _ _)
  have hpenalty : (1-s)*c < D := by
    have hh := (lt_div_iff₀ hc).mp (show D/c > 1-s by linarith)
    nlinarith
  obtain ⟨r, hrl, hru⟩ := exists_between hpenalty
  have hr : 0 < r := (mul_pos (sub_pos.mpr hs1) hc).trans hrl
  have hsuccess := finiteStateDimension_le_of_lt_upperDivergence α hα x c s r
    (α.maxLetterInformation_bound hα (by omega)) hs0 hs1.le hr
    ((ENNReal.ofReal_lt_iff_lt_toReal hr.le hfin).mpr hru) hrl
  exact (not_lt_of_ge hsuccess) (hshi.trans_le (min_le_left _ _))

end
end Agafonov
