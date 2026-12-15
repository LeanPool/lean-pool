/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizhe Sun
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Core Definitions for the Backward Shift on $H^6(\mathbb{D})$ and $H^4(\mathbb{D})$ (`Defs.lean`)

Minimal, human-auditable definitions stated directly in standard Mathlib types
(`Complex`, `DifferentiableOn`, `Real.circleAverage`, `sSup`, `deriv`):

1. `backwardShift`: `(B f)(z) = (f z - f 0) / z` for `z ≠ 0`, and `(B f)(0) = f'(0)`.
2. `circleMeanPow`, `MemHardyP`, `hardyNormPow`, `hardyNorm`: classical Hardy space
   `H^p(𝔻)` via radial suprema of normalized circle averages `M_p(f, r)^p`.
3. `mobiusAtom`, `evalPolyListQ`, `mobiusPoly`, `h6Deg8WitnessCoeffs`, `h6Deg8Witness`:
   disk automorphisms `w_a(z) = (z + a) / (1 + a z)` and the explicit degree-8
   rational Möbius polynomial lower-bound witness at `a = 9/10`.
4. `IsInnerFunction`: holomorphic on `𝔻`, bounded by `1` on `𝔻`, with `‖I‖_{H^2}^2 = 1`.
5. `h6HarmonicPoly`: explicit degree-6 rational harmonic polynomial `U_6(x, y)` with `U_6(1, 0) =
0`.
6. `poissonQuadFormQ`, `polyAddQ`, `polyMulQ`, `polyEvalQ`, `h6PoissonRatioQ`:
   exact rational arithmetic for Poisson quadratic forms of Möbius polynomials.
7. `innerH6NumReal`, `innerH6DenReal`, `innerH6DenComplex`:
   exact algebraic formulas for `‖B(I - c)‖_{H^6}^6` and `‖I - c‖_{H^6}^6`.
-/

@[expose] public section

namespace HardyH6Shift

section HardySpaceDefs

/-- The backward shift operator `(B f)(z) = (f z - f 0) / z` for `z ≠ 0`, and `(B f)(0) = f'(0)`. -/
noncomputable def backwardShift (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv f 0 else (f z - f 0) / z

/-- `p`-th integral mean on the circle `|z| = r`:
`M_p(f, r)^p = (2π)⁻¹ ∫_0^{2π} ‖f (r e^{iθ})‖^p dθ`. -/
noncomputable def circleMeanPow (f : ℂ → ℂ) (p : ℕ) (r : ℝ) : ℝ :=
  Real.circleAverage (fun z => ‖f z‖ ^ p) 0 r

/-- Membership in the classical Hardy space `H^p(𝔻)`: holomorphic on the open unit disk `𝔻 = ball 0
1`
with uniformly bounded `p`-th radial circle means on `[0, 1)`. -/
def MemHardyP (p : ℕ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    BddAbove (circleMeanPow f p '' Set.Ico (0 : ℝ) 1)

/-- The `p`-th power of the Hardy space `H^p(𝔻)` norm:
`‖f‖_{H^p}^p = sup_{0 ≤ r < 1} (2π)⁻¹ ∫_0^{2π} ‖f (r e^{iθ})‖^p dθ`. -/
noncomputable def hardyNormPow (p : ℕ) (f : ℂ → ℂ) : ℝ :=
  sSup (circleMeanPow f p '' Set.Ico (0 : ℝ) 1)

/-- The Hardy space `H^p(𝔻)` norm `‖f‖_{H^p} = (‖f‖_{H^p}^p)^{1/p}`. -/
noncomputable def hardyNorm (p : ℕ) (f : ℂ → ℂ) : ℝ :=
  (hardyNormPow p f) ^ ((p : ℝ)⁻¹)

/-- The Möbius disk automorphism `w_a(z) = (z + a) / (1 + a z)` for real `a ∈ (-1, 1)`. -/
noncomputable def mobiusAtom (a : ℝ) (z : ℂ) : ℂ :=
  (z + (a : ℂ)) / (1 + (a : ℂ) * z)

/-- Evaluation of a rational coefficient list `c = [c_0, c_1, ..., c_d]` at `w ∈ ℂ`. -/
noncomputable def evalPolyListQ : List ℚ → ℂ → ℂ
  | [], _ => 0
  | c0 :: cs, w => (c0 : ℂ) + w * evalPolyListQ cs w

/-- Explicit holomorphic Möbius polynomial `f(z) = ∑_{k=0}^d c_k ((z + a)/(1 + a z))^k`. -/
noncomputable def mobiusPoly (a : ℝ) (c : List ℚ) (z : ℂ) : ℂ :=
  evalPolyListQ c (mobiusAtom a z)

/-- Concrete degree-3 rational Möbius witness coefficients at `a = 9/10`. -/
def h6Deg3WitnessCoeffs : List ℚ :=
  [-8 / 25, 1, -1 / 10, 1 / 20]

/-- Explicit holomorphic degree-3 Möbius witness `f₃(z) = ∑_{k=0}^3 c_k ((z + 9/10)/(1 +
9z/10))^k`. -/
noncomputable def h6Deg3Witness (z : ℂ) : ℂ :=
  mobiusPoly (9 / 10 : ℝ) h6Deg3WitnessCoeffs z

/-- Concrete degree-8 rational Möbius witness coefficients at `a = 9/10`. -/
def h6Deg8WitnessCoeffs : List ℚ :=
  [-1621 / 5000, 1, -1003 / 10000, 493 / 10000, 7 / 5000, 41 / 10000,
    1 / 1000, 3 / 5000, 3 / 10000]

/-- Explicit holomorphic degree-8 Möbius witness `f₈(z) = ∑_{k=0}^8 c_k ((z + 9/10)/(1 +
9z/10))^k`. -/
noncomputable def h6Deg8Witness (z : ℂ) : ℂ :=
  mobiusPoly (9 / 10 : ℝ) h6Deg8WitnessCoeffs z

/-- An inner function on `𝔻`: holomorphic on `𝔻 = ball 0 1`, bounded by `1` on `𝔻`,
with `‖I‖_{H^2}^2 = 1` (equivalently `|I*(e^{iθ})| = 1` almost everywhere on `𝕋`). -/
def IsInnerFunction (I : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ I (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖I z‖ ≤ 1) ∧
    hardyNormPow 2 I = 1

end HardySpaceDefs

section AlgebraicCertificateDefs

/-- Exact rational degree-6 harmonic polynomial `U₆(x, y) = Re ∑_{k=1}^6 α_k ((x - 1) + i y)^k`.
Satisfies `h6HarmonicPoly 1 0 = 0`, and each summand `Re((w - 1)^k)` is harmonic on `ℂ` with mean
value `0` on circles for any holomorphic `f` with `f(0) = 1`. -/
noncomputable def h6HarmonicPoly (x y : ℝ) : ℝ :=
  ((33023438257 : ℝ) / 500000000) * (x - 1)
      + ((-27462529119 : ℝ) / 1000000000) * ((x - 1) ^ 2 - y ^ 2)
      + ((1315774881 : ℝ) / 200000000) * ((x - 1) ^ 3 - 3 * (x - 1) * y ^ 2)
      + ((-267562843 : ℝ) / 1000000000) * ((x - 1) ^ 4 - 6 * (x - 1) ^ 2 * y ^ 2 + y ^ 4)
      + ((-38021471 : ℝ) / 1000000000) *
          ((x - 1) ^ 5 - 10 * (x - 1) ^ 3 * y ^ 2 + 5 * (x - 1) * y ^ 4)
      + ((-1297393 : ℝ) / 500000000) *
          ((x - 1) ^ 6 - 15 * (x - 1) ^ 4 * y ^ 2 + 15 * (x - 1) ^ 2 * y ^ 4 - y ^ 6)

/-- Exact rational Poisson quadratic form `q^T T_a q` for `T_a(i, j) = a^{|i - j|}`, giving the
exact `H²` norm squared `‖q(w_a)‖₂²` of a polynomial `q` in `w_a(z) = (z+a)/(1+az)`. -/
def poissonQuadFormQ (a : ℚ) (q : List ℚ) : ℚ := go q 0 0
where
  /-- Accumulate the Poisson quadratic form, carrying the weighted prefix sum. -/
  go : List ℚ → ℚ → ℚ → ℚ
    | [], _, acc => acc
    | qi :: qs, fwd, acc =>
      let fwd' := qi + a * fwd
      go qs fwd' (acc + qi * (2 * fwd' - qi))

/-- Exact rational polynomial addition on coefficient lists. -/
def polyAddQ : List ℚ → List ℚ → List ℚ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddQ as bs

/-- Exact rational polynomial multiplication on coefficient lists. -/
def polyMulQ : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, q => polyAddQ (q.map (a * ·)) (0 :: polyMulQ as q)

/-- Exact evaluation `∑ c_k a^k` of a coefficient list at `a : ℚ`. -/
def polyEvalQ (a : ℚ) : List ℚ → ℚ
  | [] => 0
  | c0 :: cs => c0 + a * polyEvalQ a cs

/-- Exact rational `H⁶` backward-shift ratio `‖B f‖₆⁶ / ‖f‖₆⁶` for `f(z) = ∑ c_k w_a(z)^k`. -/
def h6PoissonRatioQ (a : ℚ) (c : List ℚ) : ℚ :=
  let f0 := polyEvalQ a c
  let g := match c with
    | [] => []
    | c0 :: rest => (c0 - f0) :: rest
  let c3 := polyMulQ (polyMulQ c c) c
  let g3 := polyMulQ (polyMulQ g g) g
  poissonQuadFormQ a g3 / poissonQuadFormQ a c3

/-- Exact `H⁶` numerator `‖B(I - c)‖₆⁶ = (1 - a²)(1 + 4a² + a⁴)` as a function of `a = ‖I(0)‖`. -/
def innerH6NumReal (a : ℝ) : ℝ :=
  (1 - a ^ 2) * (1 + 4 * a ^ 2 + a ^ 4)

/-- Phase-aligned `H⁶` denominator `‖I - c‖₆⁶` for real `a = ‖I(0)‖ ∈ [0, 1]` and `r = ‖c‖ ≥ 0`. -/
def innerH6DenReal (a r : ℝ) : ℝ :=
  1 + 9 * r ^ 2 + 9 * r ^ 4 + r ^ 6
    - 6 * a * r * (1 + 3 * r ^ 2 + r ^ 4)
    + 6 * a ^ 2 * r ^ 2 * (1 + r ^ 2)
    - 2 * a ^ 3 * r ^ 3

/-- Exact complex `H⁶` denominator `‖I - c‖₆⁶` for arbitrary `w₀ = I(0) ∈ ℂ` and `c ∈ ℂ`. -/
noncomputable def innerH6DenComplex (w0 c : ℂ) : ℝ :=
  1 + 9 * ‖c‖ ^ 2 + 9 * ‖c‖ ^ 4 + ‖c‖ ^ 6
    - 6 * ((starRingEnd ℂ) c * w0).re * (1 + 3 * ‖c‖ ^ 2 + ‖c‖ ^ 4)
    + 6 * (((starRingEnd ℂ) c * w0) ^ 2).re * (1 + ‖c‖ ^ 2)
    - 2 * (((starRingEnd ℂ) c * w0) ^ 3).re

end AlgebraicCertificateDefs

end HardyH6Shift
