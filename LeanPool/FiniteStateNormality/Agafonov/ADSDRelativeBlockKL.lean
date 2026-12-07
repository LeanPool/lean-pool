/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.BlockDivergence

/-!
# Paired empirical block divergence (ADSD Section II, relative form)

Huang–Lutz–Mayordomo–Stull, *Asymptotic divergences and strong dichotomy*, Section II, compares a
sequence `S` with a second sequence `T` through the base-two KL divergence between their aligned
empirical block laws. This module defines the carriers used by the relative-normality results:

* `ADSDSupported α S`: every letter of `S` has positive `α`-mass;
* `ADSDNormalAt α S k`: the aligned empirical `k`-block law of `S` converges to `α.blockLaw k`;
* `relativeBlockKL S T k n`: KL from the empirical law of `S` to that of `T` after `n+1`
  complete blocks of length `k` (the same indexing as `empiricalBlockLaw`);
* `relativeUpperBlockDivergence` and `relativeUpperDivergence`: the fixed-length limit superior
  and its supremum over positive lengths normalized by the length, taken outside the limit superior.

The global divergence vanishes exactly when every fixed-length divergence vanishes, and a sequence
has zero relative divergence from itself.
-/

@[expose] public section



namespace Agafonov
open Filter Topology
open scoped BigOperators ENNReal
noncomputable section

/-- Every symbol of `S` has positive mass under `α`. -/
def ADSDSupported {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b) : Prop :=
  ∀ n : ℕ, 0 < α.prob (S n)

/-- Aligned normality at one block length: every coordinate of the empirical `k`-block law
converges to the corresponding `α`-block probability. -/
def ADSDNormalAt {b : ℕ} (α : LetterDistribution b) (S : ℕ → Fin b) (k : ℕ) : Prop :=
  ∀ i : Fin (Fintype.card (Fin k → Fin b)),
    Tendsto (fun n => (empiricalBlockLaw S k n).prob i) atTop (𝓝 ((α.blockLaw k).prob i))

/-- KL divergence from the empirical `k`-block law of `S` to that of `T`,
after `n+1` complete aligned blocks. -/
def relativeBlockKL {b : ℕ} (S T : ℕ → Fin b) (k n : ℕ) : ℝ≥0∞ :=
  (empiricalBlockLaw S k n).klBits (empiricalBlockLaw T k n)

/-- Fixed-length relative upper block divergence. -/
def relativeUpperBlockDivergence {b : ℕ} (S T : ℕ → Fin b) (k : ℕ) : ℝ≥0∞ :=
  limsup (relativeBlockKL S T k) atTop

/-- Relative upper divergence: supremum over positive lengths `j+1` of the fixed-length
upper divergence divided by the length. -/
def relativeUpperDivergence {b : ℕ} (S T : ℕ → Fin b) : ℝ≥0∞ :=
  ⨆ j : ℕ, relativeUpperBlockDivergence S T (j+1) / (j+1 : ℕ)

@[simp] theorem relativeBlockKL_self {b : ℕ} (S : ℕ → Fin b) (k n : ℕ) :
    relativeBlockKL S S k n = 0 := by
  simp [relativeBlockKL]

@[simp] theorem relativeUpperBlockDivergence_self {b : ℕ} (S : ℕ → Fin b) (k : ℕ) :
    relativeUpperBlockDivergence S S k = 0 := by
  have h : relativeBlockKL S S k = fun _ => 0 := funext fun n => relativeBlockKL_self S k n
  simp [relativeUpperBlockDivergence, h]

/-- The global relative divergence vanishes iff every positive-length divergence vanishes. -/
theorem relativeUpperDivergence_eq_zero_iff {b : ℕ} (S T : ℕ → Fin b) :
    relativeUpperDivergence S T = 0 ↔
      ∀ k : ℕ, 0 < k → relativeUpperBlockDivergence S T k = 0 := by
  unfold relativeUpperDivergence
  rw [ENNReal.iSup_eq_zero]
  constructor
  · intro h k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj := h j
    rw [ENNReal.div_eq_zero_iff] at hj
    rcases hj with hj | hj
    · exact hj
    · exact absurd hj (ENNReal.natCast_ne_top _)
  · intro h j
    rw [h (j+1) (Nat.succ_pos j)]
    exact ENNReal.zero_div

@[simp] theorem relativeUpperDivergence_self {b : ℕ} (S : ℕ → Fin b) :
    relativeUpperDivergence S S = 0 :=
  (relativeUpperDivergence_eq_zero_iff S S).2 fun k _ => relativeUpperBlockDivergence_self S k

end
end Agafonov
