/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence

/-! The base-two Shannon entropy and literal aligned-block asymptotic entropy
quantities in ADSD Section V. -/

@[expose] public section


namespace Agafonov
open Filter Topology
open scoped BigOperators
noncomputable section

/-- Base-two Shannon entropy, with the usual zero summand at zero mass. -/
def LetterDistribution.entropyBits {b : ℕ} (α : LetterDistribution b) : ℝ :=
  -(∑ a, α.prob a * Real.log (α.prob a)) / Real.log 2

theorem LetterDistribution.entropyBits_nonneg {b : ℕ} (α : LetterDistribution b) :
    0 ≤ α.entropyBits := by
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro a _
  exact mul_nonpos_of_nonneg_of_nonpos (α.nonneg a)
    (Real.log_nonpos (α.nonneg a) (α.prob_le_one a))

/-- The source uses n positive complete blocks; n+1 is the equivalent zero-based index. -/
def upperBlockEntropy {b : ℕ} (x : ℕ → Fin b) (k : ℕ) : ℝ :=
  (limsup (fun n => (empiricalBlockLaw x k n).entropyBits) atTop) / k

/-- Lower limit of empirical aligned-block entropy per symbol at a fixed block length. -/
def lowerBlockEntropy {b : ℕ} (x : ℕ → Fin b) (k : ℕ) : ℝ :=
  (liminf (fun n => (empiricalBlockLaw x k n).entropyBits) atTop) / k

/-- Infimum of upper empirical block entropy rates over positive block lengths. -/
def upperEntropy {b : ℕ} (x : ℕ → Fin b) : ℝ :=
  ⨅ k : ℕ, upperBlockEntropy x (k + 1)

/-- Infimum of lower empirical block entropy rates over positive block lengths. -/
def lowerEntropy {b : ℕ} (x : ℕ → Fin b) : ℝ :=
  ⨅ k : ℕ, lowerBlockEntropy x (k + 1)

end
end Agafonov
