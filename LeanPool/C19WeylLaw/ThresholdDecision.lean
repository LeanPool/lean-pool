/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.FiniteSignedCount

/-!
# Resolving a finite C19 mode against a continuum threshold

The exact action-derived finite eigenvalue can be compared with the
quadratic box eigenvalue only where the C19 remainder is controlled. If
the threshold lies farther from the latter than that remainder, both
predicates make the same decision about this one Fourier mode.
-/

@[expose] public section

namespace WeylC19

open LeanDirac
noncomputable section

/-- A real spectral threshold cannot change sides under an error smaller
than its separation from the comparison eigenvalue. -/
theorem threshold_decision_of_abs_error
    (native comparison threshold error : ℝ)
    (herror : |native - comparison| ≤ error)
    (hseparate : error < |comparison - threshold|) :
    (native ≤ threshold ↔ comparison ≤ threshold) := by
  by_cases hcomparison : comparison ≤ threshold
  · rcases lt_or_eq_of_le hcomparison with hstrict | heq
    · constructor
      · intro _
        exact hcomparison
      · intro _
        have hmargin : |comparison - threshold| = threshold - comparison := by
          rw [abs_of_neg (sub_neg.mpr hstrict)]
          ring
        rw [hmargin] at hseparate
        have hupper := (abs_le.mp herror).2
        by_contra hnot
        have hnative : threshold < native := lt_of_not_ge hnot
        linarith
    · subst comparison
      have hnonneg : 0 ≤ error := le_trans (abs_nonneg (native - threshold)) herror
      simp only [sub_self, abs_zero] at hseparate
      linarith
  · have hstrict : threshold < comparison := lt_of_not_ge hcomparison
    constructor
    · intro hnative
      have hmargin : |comparison - threshold| = comparison - threshold :=
        abs_of_pos (sub_pos.mpr hstrict)
      rw [hmargin] at hseparate
      have hlower := (abs_le.mp herror).1
      exfalso
      linarith
    · intro hfalse
      exact False.elim (hcomparison hfalse)

/-- For an actual resolved finite C19 Fourier mode, the native threshold
predicate agrees with its derived quadratic-box comparison whenever the
threshold is separated from that mode by more than the proved remainder. -/
theorem finite_mode_threshold_agrees (L : ℕ) [NeZero L]
    (label : PeriodicCubicMomentum L)
    (boxLength radius threshold : ℝ) (site : InfiniteCubicSite)
    (hbox : 0 < boxLength) (hradius : 0 ≤ radius)
    (hband : ∀ axis, |physicalSignedMomentum L boxLength label axis| ≤ radius)
    (hsmall : 2 * ((boxLength / L) * radius) ≤ 1)
    (hseparate : 40 * (boxLength / L) ^ 2 * radius ^ 4 <
      |continuumBoxStiffness L boxLength label - threshold|) :
    (c19TransportSymbol (periodicQuantizedMomentum L label) /
        (boxLength / L) ^ 2 ≤ threshold ↔
      continuumBoxStiffness L boxLength label ≤ threshold) := by
  exact threshold_decision_of_abs_error _ _ _ _
    (finite_fixed_box_continuum_error L label boxLength radius site
      hbox hradius hband hsmall) hseparate

end
end WeylC19
