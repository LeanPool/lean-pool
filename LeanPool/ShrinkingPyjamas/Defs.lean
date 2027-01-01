/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Definitions of rotated stripes, divergent sequences and finite pyjama covers. -/

@[expose] public section

namespace Li2611

/-- The unrotated pyjama stripe `E(ε) := {z ∈ ℂ : Re(z) ∈ (-ε, ε) (mod 1)}`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
def basePyjamaStripe (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |z.re - (k : ℝ)| < ε}

/-- The rotated pyjama stripe `E_θ(ε) := {z ∈ ℂ : Re(θ z) ∈ (-ε, ε) (mod 1)}`, i.e., `E(ε)` rotated
by `θ⁻¹` about the origin when `‖θ‖ = 1` (`arXiv:2611.26622v1`, Section 1, p. 1). -/
def pyjamaStripe (θ : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |(θ * z).re - (k : ℝ)| < ε}

/-- Closed-strip counterpart `{z ∈ ℂ : dist(Re(θ z), ℤ) ≤ ε}` used to verify open-vs-closed
equivalence on Problem 5.1 (`arXiv:2611.26622v1`, Section 1, p. 1 & Section 5, p. 41). -/
def closedPyjamaStripe (θ : ℂ) (ε : ℝ) : Set ℂ :=
  {z : ℂ | ∃ k : ℤ, |(θ * z).re - (k : ℝ)| ≤ ε}

/-- A sequence `(ε_n)` of positive real numbers with divergent sum (`arXiv:2611.26622v1`,
Section 5, Problem 5.1, p. 41; `0`-indexed so `ε n` corresponds to `ε_{n+1}` for `n ≥ 0`). -/
def IsPositiveDivergentSeq (ε : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < ε n) ∧ ¬ Summable ε

/-- The harmonic sequence `ε_n = 1 / (n + 1)` (`1 / n` for `1`-indexed `n ≥ 1`), highlighted as a
particularly interesting instance of Problem 5.1 (`arXiv:2611.26622v1`, Section 5, p. 41). -/
noncomputable def harmonicSeq (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The three cube roots of unity `1, e^{2πi/3}, e^{4πi/3}` (`arXiv:2611.26622v1`, Section 1,
p. 1). -/
noncomputable def cubeRoot (j : Fin 3) : ℂ :=
  Complex.exp (2 * Real.pi * (j.val : ℂ) / 3 * Complex.I)

/-- Manners's first Gaussian-rational rotation `θ_5 := (1 + 2i) / (1 - 2i)`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
noncomputable def theta5 : ℂ :=
  (1 + 2 * Complex.I) / (1 - 2 * Complex.I)

/-- Manners's second Gaussian-rational rotation `θ_13 := (2 + 3i) / (2 - 3i)`
(`arXiv:2611.26622v1`, Section 1, p. 1). -/
noncomputable def theta13 : ℂ :=
  (2 + 3 * Complex.I) / (2 - 3 * Complex.I)

/-- A sequence `ε : ℕ → ℝ` admits a finite pyjama cover if there exist `N : ℕ` and a finite set
`{ψ_0, ..., ψ_{N-1}}` of `N` pairwise distinct unit-norm complex numbers whose rotated pyjama
stripes `E_{ψ_i}(ε_i)` cover `ℂ` (`arXiv:2611.26622v1`, Section 5, Problem 5.1, p. 41). -/
def AdmitsFinitePyjamaCover (ε : ℕ → ℝ) : Prop :=
  ∃ (N : ℕ) (ψ : Fin N → ℂ),
    Function.Injective ψ ∧
    (∀ i : Fin N, ‖ψ i‖ = 1) ∧
    (⋃ i : Fin N, pyjamaStripe (ψ i) (ε i.val)) = Set.univ

/-- Problem 5.1 of Sida Li (`arXiv:2611.26622v1`, Section 5, p. 41): for every sequence `(ε_n)` of
positive real numbers with divergent sum, does there exist a finite set `{ψ_1, ..., ψ_N}` of
unit-norm complex numbers such that `⋃_{n=1}^N E_{ψ_n}(ε_n) = ℂ`? -/
def ShrinkingPyjamaProblem : Prop :=
  ∀ ε : ℕ → ℝ, IsPositiveDivergentSeq ε → AdmitsFinitePyjamaCover ε

end Li2611

end
