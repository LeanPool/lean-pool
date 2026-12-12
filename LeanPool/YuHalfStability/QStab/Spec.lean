/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Fin

/-!
# Half-order stability at small and moderate correlations

This file defines the Boolean cube noise operator and the half-order deficit used in
Theorems 4.6, 4.10 and 4.13 of Javanmard, Mirrokni and Woodruff,
[A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9]](https://arxiv.org/abs/2612.11578v1).
The combined result through the paper's radius `R_*` (Equation (43), named `R_old` here)
is proved by `QStab.halfOrderOld_both` in `QStab/Stage2/Assembly.lean`. The references (M),
(C) and (U) in inherited proof comments refer to development manuscripts superseded by this paper.
The release explains their correspondence in
[its source notes](https://github.com/google-research/symmetric-q-stability-lean/blob/v1.0.0/SOURCE_COMMENT_NOTES.md#6-the-q--12-docstrings-cite-development-manuscripts-qstabheadlinelean-does-not-exist).

## The model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as
`-1`; every
  `N ≥ 0` is allowed.
* The uniform average is `expect f = 2^{-N} Σ_x f x`.
* `f` is *balanced* if `Σ_x f x = 0` and *bounded* if `|f x| ≤ 1` for all `x`. (In the papers'
notation
  `g = (1 + f)/2` is a balanced `[0,1]`-valued function; Boolean `f` correspond to `{0,1}`-valued
  `g`.)
* The noise operator is the Bonami–Beckner operator, given by its kernel: each coordinate of `y`
agrees with the
  corresponding coordinate of `x` with probability `(1 + ρ)/2`, independently:
  `T_ρ f (x) = Σ_y (∏_i k_ρ(x_i, y_i)) f(y)` with `k_ρ(a, b) = (1+ρ)/2` if `a = b` and `(1-ρ)/2`
  otherwise.
  (Equivalently `T_ρ χ_S = ρ^{|S|} χ_S` on Walsh characters; this is proved outside the
  specification.)
* `D(t) = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1+t)/2) + √((1-t)/2)`, so
  `E D(T_ρ f) = E[√(T_ρ g) + √(1 - T_ρ g)]` and `D(|ρ|) = D_{1/2}(|ρ|)` in the papers' notation.
* The half-order deficit is `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`.
* A dictator is `f = ±x_i`, i.e. `f x = 1` if `x i = true` and `-1` otherwise, or its negative.

## The bounded-correlation statements

For a radius `R`, `DictatorInequality R` gives `Δ_ρ(f) ≥ 0` for balanced bounded `f` with
`|ρ| ≤ R`. Under `0 < |ρ| ≤ R`, `EqualityOnlyDictators R` characterizes equality by signed
coordinate projections. The proof uses `R_old = √(1 - ((11139/10000)² - 1)²) ≈ 0.9705814`.
-/

@[expose] public section

namespace QStab.Spec

/-! ## The cube, averages, balanced and bounded functions -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f x = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is bounded: all values lie in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator: `f = x_i` or `f = -x_i` for some coordinate `i`, where `x_i = 1` if `x i =
true` and
`x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The noise operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b`
and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x`
equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The noise operator `T_ρ f (x) = Σ_y noiseKernel ρ x y · f(y)` (the expectation of `f` at a
`ρ`-correlated
copy of `x`). -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The half-order functional -/

/-- `D(t) = √(1 + √(1 - t²))`; for `|t| ≤ 1` it equals `√((1+t)/2) + √((1-t)/2)`. (`Real.sqrt` of a
negative
number is `0`; in every headline, the hypotheses ensure that both arguments supplied to `D` lie in
`[-1,1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order deficit `Δ_ρ(f) = E D(T_ρ f) - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-! ## The radii -/

/-- The correlation `ρ` with `D(ρ) = 11139/10000` in `[0, 1]`. This is the radius `R_*`
of Equation (43) in the paper. -/
noncomputable def ROld : ℝ :=
  Real.sqrt (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)

/-! ## The two statement schemes -/

/-- The dictator inequality up to radius `R`: for every `N`, every balanced bounded `f : {-1,1}^N →
[-1,1]`
and every `ρ` with `|ρ| ≤ R`, `E D(T_ρ f) ≥ D(|ρ|)`, i.e. `Δ_ρ(f) ≥ 0`. -/
def DictatorInequality (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ R → 0 ≤ deficit ρ f

/-- The equality cases up to radius `R`: for every `N`, every balanced bounded `f` and every `ρ`
with
`0 < |ρ| ≤ R`, `Δ_ρ(f) = 0` holds if and only if `f` is a dictator. -/
def EqualityOnlyDictators (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| ≤ R → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Results through the radius of Equation (43) -/

/-- The dictator inequality for `|ρ| ≤ R_old`. -/
def HalfOrderOld : Prop :=
  DictatorInequality ROld

/-- For `0 < |ρ| ≤ R_old`, equality holds exactly for signed coordinate projections. -/
def HalfOrderOldEquality : Prop :=
  EqualityOnlyDictators ROld

end QStab.Spec
