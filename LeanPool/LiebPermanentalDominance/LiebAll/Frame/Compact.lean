/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed
import LeanPool.LiebPermanentalDominance.Lieb.Permanent.BlockPermanent

/-! # Compact trace sections of the positive semidefinite cone -/

public section

namespace Lieb.Frame
open Matrix Finset
open scoped ComplexOrder Matrix.Norms.Elementwise

/-- The complex square matrix type used in the frame estimates. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

theorem entry_le_trace {X : Mat n} (hX : X.PosSemidef) (i j : Fin n) :
    ‖X i j‖ ≤ X.trace.re := by
  obtain ⟨u,hu⟩ := exists_gram_of_posSemidef hX
  have hd (l : Fin n) : ∑ r, ‖u l r‖^2 ≤ X.trace.re := by
    have hi : ∑ r, ‖u l r‖^2 = (X l l).re := by
      rw [hu, Complex.re_sum]
      simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hi, Matrix.trace, Complex.re_sum]
    exact single_le_sum (f := fun j => (X j j).re)
      (fun j _ => (Complex.nonneg_iff.mp (hX.diag_nonneg (i := j))).1) (mem_univ l)
  rw [hu]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r, (‖u i r‖^2 + ‖u j r‖^2) / 2 := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖u i r‖ - ‖u j r‖)]
    _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith [hd i, hd j]

/-- The positive semidefinite matrices below a prescribed trace cap. -/
@[expose] def sectionAt (n : ℕ) (R : ℝ) := {X : Mat n | X.PosSemidef ∧ X.trace.re ≤ R}

theorem compact_section {R : ℝ} (hR : 0 ≤ R) : IsCompact (sectionAt n R) := by
  have hc : IsClosed (sectionAt n R) := by
    change IsClosed ({X : Mat n | X.PosSemidef} ∩ {X : Mat n | X.trace.re ≤ R})
    apply isClosed_setOfPred_posSemidef.inter
    have htrace : Continuous (fun X : Mat n => X.trace.re) := by
      unfold Matrix.trace
      fun_prop
    exact isClosed_le htrace continuous_const
  apply (isCompact_closedBall (0 : Mat n) R).of_isClosed_subset hc
  intro X hX
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff hR]
  exact fun i j => (entry_le_trace hX.1 i j).trans hX.2

end Lieb.Frame
