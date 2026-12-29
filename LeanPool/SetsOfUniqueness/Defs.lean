/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The definitions of the two statement files

The same definitions as in `InteriorChallenge.lean`, `UnionChallenge.lean` and
`Uniq/Statement.lean`, here in the namespace of the library. The two solution files use that the
bodies agree.
-/

@[expose] public section

namespace Uniq

open Filter Topology

/-- The circle `ℝ / 2πℤ`. -/
abbrev 𝕋 : Type := AddCircle (2 * Real.pi)

/-- The `N`-th symmetric partial sum `∑_{|n| ≤ N} c n * exp (i n x)` of the trigonometric series
with the coefficients `c`. -/
noncomputable def partialSum (c : ℤ → ℂ) (N : ℕ) (x : 𝕋) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * AddCircle.fourier n x

/-- `P` is a *set of uniqueness*: a trigonometric series whose symmetric partial sums converge to
`0` at every point outside `P` has only zero coefficients. -/
def IsSetOfUniqueness (P : Set 𝕋) : Prop :=
  ∀ c : ℤ → ℂ, (∀ x ∉ P, Tendsto (fun N : ℕ => partialSum c N x) atTop (𝓝 0)) → c = 0

instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The finite character expansion of a symmetric partial sum. -/
theorem partialSum_apply (c : ℤ → ℂ) (N : ℕ) (x : 𝕋) :
    partialSum c N x = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * AddCircle.fourier n x := rfl

/-- The character of frequency `n` at a real point `x` is `exp (i n x)`. -/
theorem fourier_coe_two_pi (n : ℤ) (x : ℝ) :
    AddCircle.fourier n (x : 𝕋) = Complex.exp (n * x * Complex.I) := by
  rw [AddCircle.fourier_coe_apply]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp

/-- The symmetric partial sums are continuous functions on the circle. -/
theorem continuous_partialSum (c : ℤ → ℂ) (N : ℕ) : Continuous (partialSum c N) := by
  unfold partialSum; fun_prop

/-- A subset of a set of uniqueness is a set of uniqueness. -/
theorem IsSetOfUniqueness.mono {P P' : Set 𝕋} (h : IsSetOfUniqueness P') (hP : P ⊆ P') :
    IsSetOfUniqueness P := fun c hc => h c fun x hx => hc x fun hxP => hx (hP hxP)

end Uniq
