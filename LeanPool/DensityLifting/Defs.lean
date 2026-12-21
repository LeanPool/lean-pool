/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Defs

/-! # Arithmetic sequences, their block expansions, and statistical convergence -/

@[expose] public section

namespace DasGhoshAziz2501Q326

/-- The finite counting function `|s ∩ {0, ..., n}|` matching `HasDensityZero`. -/
noncomputable def countUpTo (s : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter (fun k => k ∈ s)).card

/-- Zero natural density, using initial segments `{0, ..., n}`. Including the
zero index and using `n + 1` rather than `n` does not change the zero-density
property. -/
def HasDensityZero (s : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (countUpTo s n : ℝ) / (n + 1 : ℝ) < ε

/-- The first zero-based index of the block belonging to `a_k`. -/
def blockStart (q : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (q (i + 1) - 1)

/-- Arithmetic sequence data together with its canonical block expansion.
`q (k+1)` is the ratio `a_(k+1) / a_k`; block `k` consists of
`r * a k` for `1 ≤ r < q (k+1)`. -/
structure ArithmeticSequence where
  /-- The underlying arithmetic sequence, starting at one. -/
  a : ℕ → ℕ
  /-- Successive ratios. The term at index zero does not enter a ratio condition. -/
  q : ℕ → ℕ
  /-- The canonical block expansion, indexed from zero. -/
  d : ℕ → ℕ
  a_zero : a 0 = 1
  q_ge_two : ∀ k, 2 ≤ q (k + 1)
  a_step : ∀ k, a (k + 1) = a k * q (k + 1)
  d_block : ∀ k r, 1 ≤ r → r < q (k + 1) →
    d (blockStart q k + r - 1) = r * a k
  d_covers : ∀ n, ∃ k r, 1 ≤ r ∧ r < q (k + 1) ∧
    n = blockStart q k + r - 1

/-- The shifted set `A - m = {k | k + m ∈ A}` used in weak dli. -/
def shiftedBack (A : Set ℕ) (m : ℕ) : Set ℕ :=
  {k | k + m ∈ A}

/-- Lift a set of block indices to the corresponding indices of `d`. -/
def liftedSet (S : ArithmeticSequence) (A : Set ℕ) : Set ℕ :=
  {n | ∃ k, k ∈ A ∧ blockStart S.q k ≤ n ∧ n < blockStart S.q (k + 1)}

/-- The arithmetic sequence is weakly density-lifting invariant. -/
noncomputable def WeaklyDLI (S : ArithmeticSequence) : Prop :=
  ∃ A : Set ℕ, A.Infinite ∧
    ∀ m : ℕ, HasDensityZero (liftedSet S (shiftedBack A m))

/-- Statistical convergence to zero in the circle group `ℝ/ℤ`, represented by
`AddCircle 1`. -/
noncomputable def StatisticallyConvergesToZero
    (u : ℕ → AddCircle (1 : ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    HasDensityZero {n | ε ≤ dist (u n) 0}

/-- The subgroup statistically characterized by the sequence `d`. -/
noncomputable def StatisticallyCharacterized
    (S : ArithmeticSequence) : Set (AddCircle (1 : ℝ)) :=
  {x | StatisticallyConvergesToZero (fun n => (S.d n : ℤ) • x)}

/-- The concrete arithmetic sequence from Example 3.19, `a_n = 2^(n(n+1)/2)`,
with ratios `q_n = 2^n`. -/
def paperExampleA (n : ℕ) : ℕ :=
  2 ^ (n * (n + 1) / 2)

/-- Successive ratios for the arithmetic sequence in Example 3.19. -/
def paperExampleQ (n : ℕ) : ℕ :=
  2 ^ n

/-- Problem 3.26: for every arithmetic sequence that is not weakly dli, the
associated statistically characterized subgroup is countable. -/
def MainStatement : Prop :=
  ∀ S : ArithmeticSequence, ¬ WeaklyDLI S →
    Countable {x : AddCircle (1 : ℝ) // x ∈ StatisticallyCharacterized S}

end DasGhoshAziz2501Q326
