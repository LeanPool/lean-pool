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
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Yu's half-order symmetric noise-stability conjecture

This is the standalone specification for the `q = 1/2` case of Theorem 1.2 of Javanmard,
Mirrokni and Woodruff,
[A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9]](https://arxiv.org/abs/2612.11578v1).
It treats all finite dimensions, balanced Boolean and balanced bounded functions, and all
correlations in `[-1, 1]`. Appendix L.1 of the paper describes the specification and verification.

The high-correlation statement corresponds to Theorem 4.17 of the paper, with sign reflection and
extension to bounded functions by convexity. Theorem 4.17 and the small- and moderate-correlation
results (Theorems 4.6, 4.10 and 4.13) cover the entire interval. The proofs of the nine
propositions below are in `YuHalf/Headline.lean`.

## The Model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as
`-1`;
  every dimension `N ≥ 0` is included.
* The uniform expectation is `expect f = 2^{-N} Σ_x f(x)`.
* `f` is *balanced* if `Σ_x f(x) = 0` (equivalently `expect f = 0`), *Boolean* if `f(x) ∈ {1, -1}`
for
  all `x`, and *bounded* if `|f(x)| ≤ 1` for all `x`. (Writing `g = (1 + f)/2` identifies `{-1,
  1}`-valued
  balanced `f` with `{0, 1}`-valued functions satisfying `E[g] = 1/2`, and `[-1, 1]`-valued balanced
  `f`
  with `[0, 1]`-valued functions satisfying `E[g] = 1/2`.)
* `f` is a *dictator* (including anti-dictators) if `f = x_i` or `f = -x_i` for some coordinate `i :
Fin N`.
* `noiseOp ρ f` is the Bonami–Beckner noise operator `T_ρ f`, defined directly via its product
transition
  kernel: each coordinate agrees independently with weight `(1 + ρ)/2` and flips with weight `(1 -
  ρ)/2`.
* `D(t) = √(1 + √(1 - t²))`. For `t ∈ [-1, 1]`, squaring confirms `D(t) = √((1 + t)/2) + √((1 -
t)/2)`, so
  `expect (fun x => D (noiseOp ρ f x)) = E[√(T_ρ g) + √(1 - T_ρ g)]` and
  `D(|ρ|) = √((1 + |ρ|)/2) + √((1 - |ρ|)/2) = √((1 + ρ)/2) + √((1 - ρ)/2)`.
* The half-order deficit is `deficit ρ f = E[D(T_ρ f)] - D(|ρ|)`.
-/

@[expose] public section

namespace YuHalf.Spec

/-! ## The Cube, Uniform Expectation, and Function Classes -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the discrete
cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f(x) = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is Boolean: every value of `f` is `1` or `-1`. -/
def IsBoolean {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` is bounded: every value of `f` lies in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator (or anti-dictator): `f = x_i` or `f = -x_i` for some coordinate `i : Fin N`,
where `x_i = 1` if `x i = true` and `x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The Bonami–Beckner Noise Operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b`
and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x`
equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The Bonami–Beckner noise operator `(T_ρ f)(x) = Σ_y noiseKernel ρ x y · f(y)`. -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## The Half-Order Functional and Deficit -/

/-- `D(t) = √(1 + √(1 - t²))`. For `|t| ≤ 1` this equals `√((1 + t)/2) + √((1 - t)/2)`.
(`Real.sqrt` of a negative number is `0`; in every headline below, the hypotheses guarantee that
both
`noiseOp ρ f x` and `|ρ|` lie in `[-1, 1]`.) -/
noncomputable def D (t : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sqrt (1 - t ^ 2))

/-- The half-order noise-stability deficit `Δ_ρ(f) = E[D(T_ρ f)] - D(|ρ|)`. -/
noncomputable def deficit {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  expect (fun x => D (noiseOp ρ f x)) - D |ρ|

/-! ## Stage H0: Endpoint Characterization (`|ρ| = 1`) -/

/-- **H0 (`|ρ| = 1` endpoint):** For every `N ≥ 0`, every balanced bounded `f : {-1,1}^N → [-1,1]`,
and every `ρ` with `|ρ| = 1`, we have `Δ_ρ(f) ≥ 0`, with `Δ_ρ(f) = 0` if and only if `f` is Boolean.
(At `ρ = ±1`, `T_1 f = f` and `(T_{-1} f)(x) = f(-x)`, while `D(±1) = 1` and `D(t) > 1` for `|t| <
1`.) -/
def YuHalfEndpointOne : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| = 1 →
      0 ≤ deficit ρ f ∧ (deficit ρ f = 0 ↔ IsBoolean f)

/-! ## Stage H1: High-correlation regime (`9/10 ≤ |ρ| ≤ 1`, Theorem 4.17 and the endpoint) -/

/-- **H1a (High-correlation Boolean inequality):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `9/10 ≤ |ρ| ≤ 1`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`).
-/
def YuHalfHighRhoBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H1b (High-correlation Boolean equality cases):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def YuHalfHighRhoBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-- **H1c (High-correlation bounded inequality):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `9/10 ≤ |ρ| ≤ 1`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`).
-/
def YuHalfHighRhoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H1d (High-correlation bounded equality cases):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `9/10 ≤ |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def YuHalfHighRhoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 9 / 10 ≤ |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-! ## Stage H2: Full Unconditional Yu `q = 1/2` Conjecture (`ρ ∈ [-1, 1]`) -/

/-- **H2a (Full Yu `q = 1/2` Boolean inequality):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ ∈ [-1, 1]`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfFullBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H2b (Full Yu `q = 1/2` Boolean equality cases):** For every `N ≥ 0`, every balanced Boolean
`f : {-1,1}^N → {-1,1}`, and every `ρ` with `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def YuHalfFullBooleanEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

/-- **H2c (Full Yu `q = 1/2` bounded inequality):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ ∈ [-1, 1]`, `E[D(T_ρ f)] ≥ D(|ρ|)` (`Δ_ρ(f) ≥ 0`). -/
def YuHalfFullBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 0 ≤ deficit ρ f

/-- **H2d (Full Yu `q = 1/2` bounded equality cases):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ` with `0 < |ρ| < 1`, `Δ_ρ(f) = 0` if and only if `f` is a
dictator. -/
def YuHalfFullBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → (deficit ρ f = 0 ↔ IsDictator f)

end YuHalf.Spec
