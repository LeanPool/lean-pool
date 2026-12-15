/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Height estimates for a small polynomial perturbation of a square

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.1, lines 176–183,
Lemma `lem:geom` (1). DAG node: `G01H_SmallPerturbation`.

This is the generic estimate used by `G01H_HeightControl` with the source polynomial `R`.
The three compact bounds concern the polynomial and its first two formal derivatives.
The conclusions use ordinary analytic derivatives. The explicit source constants give
the stronger bottom-height bound `h(1/4) < 1/4`, required by the bottom-corner construction.

All proof dependencies are Mathlib leaves. Stage 2 records the statement with one named
proof obligation and its complete natural-language proof below.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Hilbert16

/-- Global derivative bounds and upper-ray monotonicity for the source height perturbation.

Source: §2.1, Lemma `lem:geom` (1), lines 176–183, of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. The proof below expands the
source estimates as recorded in DAG node `G01H_SmallPerturbation`.

Proof: Write `P₀=P`, `P₁=P.derivative`, `P₂=P₁.derivative`, `δ=1/1000000` and `a=1/4`.
The real polynomial `Q=X²+C(ε)*P` evaluates to `h`. The coefficient formula for the
formal derivative and its linearity give
`Q₁=Q.derivative=C(2)*X+C(ε)*P₁` and
`Q₂=Q₁.derivative=C(2)+C(ε)*P₂`. This uses no degree restriction on `P`.

Apply `M_G01H_PolynomialSmooth` (`Polynomial.contDiff_aeval`, with real `aeval` identified
with `eval`) to `Q`, `Q₁`, and `Q₂`. Their evaluation functions are smooth and continuous.
Apply `M_G01H_PolynomialEvalDeriv` (`Polynomial.deriv`) to `Q` at every point. This gives
`h'(y)=2y+ε*P₁(y)` as an equality of functions. Apply the same theorem to `Q₁` after
rewriting by that equality to obtain `h''(y)=2+ε*P₂(y)`.

For each of the three polynomial jets and each `y∈[-2,2]`, multiply
`-|Pₖ(y)|≤Pₖ(y)≤|Pₖ(y)|` by `ε>0`. The strict hypothesis implies
`-δ<ε*Pₖ(y)<δ`. Consequently `h''(y)>2-δ>1` on this closed interval.
Outside it, `2<|y|`, and the exterior hypothesis gives `ε*P₂(y)≥0`, so `h''(y)≥2>1`.
The endpoints `±2` belong to the first case.

Apply `M_C04_StrictMonoOfDerivPos` (`strictMonoOn_of_deriv_pos`) to `h'` on the convex
set `ℝ`, using its continuity and the positive derivative `h''`. Thus `h'` is strictly
increasing on all of `ℝ`. Since `a∈[-2,2]`, the first-jet bound gives
`h'(a)>1/2-δ=499999/1000000>0`. For `y≥a`, monotonicity gives `h'(y)≥h'(a)`;
when `y=a` this comparison is equality. Thus `h'>0` on `[a,∞)`. Apply the same
strict-monotonicity theorem to `h` on that convex closed ray, using continuity and
the derivative bound at every interior point, to obtain its strict monotonicity there.

The hypotheses `ε>0` and `P(a)>0` give `a²<h(a)`. The zeroth-jet compact bound gives
`h(a)<1/16+δ=62501/1000000<1/4`. Likewise `P(1)>0` gives `h(1)>1`.
These lower bounds use the two endpoint-sign assumptions separately.

Put `u=89/100` and `v=97/100`. Both lie in `[-2,2]` and satisfy `a<u<v`.
The zeroth-jet estimates give
`h(u)>u²-δ=792099/1000000>3/4` and
`h(v)<v²+δ=940901/1000000<1`.
Strict monotonicity on the upper ray gives `h(u)<h(v)`. These inequalities prove
every conclusion. All comparisons are exact rational comparisons. -/
theorem smallPerturbation (P : Polynomial ℝ) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ y ∈ Set.Icc (-2 : ℝ) 2,
      ε * |P.eval y| < (1 / 1000000 : ℝ) ∧
      ε * |P.derivative.eval y| < (1 / 1000000 : ℝ) ∧
      ε * |P.derivative.derivative.eval y| < (1 / 1000000 : ℝ))
    (hquarter : 0 < P.eval (1 / 4)) (hone : 0 < P.eval 1)
    (hexterior : ∀ y : ℝ, 2 < |y| → 0 ≤ P.derivative.derivative.eval y) :
    let h : ℝ → ℝ := fun y ↦ y ^ 2 + ε * P.eval y
    ContDiff ℝ ∞ h ∧
    (∀ y : ℝ, deriv h y = 2 * y + ε * P.derivative.eval y) ∧
    (∀ y : ℝ, deriv (deriv h) y = 2 + ε * P.derivative.derivative.eval y) ∧
    (∀ y : ℝ, 1 < deriv (deriv h) y) ∧
    StrictMono (deriv h) ∧
    (∀ y ∈ Set.Ici (1 / 4 : ℝ), deriv h (1 / 4) ≤ deriv h y) ∧
    (1 / 2 : ℝ) - 1 / 1000000 < deriv h (1 / 4) ∧
    (0 : ℝ) < 1 / 2 - 1 / 1000000 ∧
    (∀ y ∈ Set.Ici (1 / 4 : ℝ), 0 < deriv h y) ∧
    StrictMonoOn h (Set.Ici (1 / 4 : ℝ)) ∧
    (1 / 4 : ℝ) ^ 2 < h (1 / 4) ∧
    h (1 / 4) < 1 / 4 ∧
    (3 / 4 : ℝ) < h (89 / 100) ∧
    h (89 / 100) < h (97 / 100) ∧
    h (97 / 100) < 1 ∧
    1 < h 1 := by
  let h : ℝ → ℝ := fun y ↦ y ^ 2 + ε * P.eval y
  let Q : Polynomial ℝ := Polynomial.X ^ 2 + Polynomial.C ε * P
  have hQ : h = fun y ↦ Q.eval y := by
    funext y
    simp [h, Q]
  have hsmooth : ContDiff ℝ ∞ h := by
    rw [hQ]
    simpa only [Polynomial.coe_aeval_eq_eval] using Q.contDiff_aeval (𝕜 := ℝ) ∞
  have hderivpoly : deriv h = fun y ↦ Q.derivative.eval y := by
    rw [hQ]
    funext y
    exact Q.deriv
  have hderiv : deriv h = fun y ↦ 2 * y + ε * P.derivative.eval y := by
    rw [hderivpoly]
    funext y
    norm_num [Q, Polynomial.derivative_add]
  have hderiv2 (y : ℝ) :
      deriv (deriv h) y = 2 + ε * P.derivative.derivative.eval y := by
    rw [hderivpoly, Polynomial.deriv]
    norm_num [Q, Polynomial.derivative_add]
  have hsmooth' : ContDiff ℝ ∞ (deriv h) := by
    rw [hderivpoly]
    simpa only [Polynomial.coe_aeval_eq_eval] using Q.derivative.contDiff_aeval (𝕜 := ℝ) ∞
  have hbound (y : ℝ) (hy : y ∈ Set.Icc (-2 : ℝ) 2) :
      |ε * P.eval y| < (1 / 1000000 : ℝ) ∧
      |ε * P.derivative.eval y| < (1 / 1000000 : ℝ) ∧
      |ε * P.derivative.derivative.eval y| < (1 / 1000000 : ℝ) := by
    simpa only [abs_mul, abs_of_pos hε] using hsmall y hy
  have hsecond (y : ℝ) : 1 < deriv (deriv h) y := by
    rw [hderiv2]
    by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
    · have hb := (abs_lt.mp (hbound y hy).2.2).1
      linarith
    · have hout : 2 < |y| := by
        by_contra hn
        exact hy (abs_le.mp (not_lt.mp hn))
      have hp := mul_nonneg hε.le (hexterior y hout)
      linarith
  have hmono' : StrictMono (deriv h) :=
    strictMonoOn_univ.mp <| strictMonoOn_of_deriv_pos convex_univ
      hsmooth'.continuous.continuousOn (fun y _ ↦ by linarith [hsecond y])
  have hquarter' : (1 / 2 : ℝ) - 1 / 1000000 < deriv h (1 / 4) := by
    rw [hderiv]
    have hb := (abs_lt.mp (hbound (1 / 4) (by norm_num)).2.1).1
    linarith
  have hmargin : (0 : ℝ) < 1 / 2 - 1 / 1000000 := by norm_num
  have hcompare (y : ℝ) (hy : y ∈ Set.Ici (1 / 4 : ℝ)) :
      deriv h (1 / 4) ≤ deriv h y := hmono'.monotone hy
  have hpos (y : ℝ) (hy : y ∈ Set.Ici (1 / 4 : ℝ)) : 0 < deriv h y :=
    lt_of_lt_of_le (hmargin.trans hquarter') (hcompare y hy)
  have hmono : StrictMonoOn h (Set.Ici (1 / 4 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici (1 / 4)) hsmooth.continuous.continuousOn
      (fun y hy ↦ hpos y (interior_subset hy))
  refine ⟨hsmooth, fun y ↦ congrFun hderiv y, hderiv2, hsecond, hmono', hcompare,
    hquarter', hmargin, hpos, hmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [h]
    nlinarith [mul_pos hε hquarter]
  · have hb := (abs_lt.mp (hbound (1 / 4) (by norm_num)).1).2
    dsimp [h]
    nlinarith
  · have hb := (abs_lt.mp (hbound (89 / 100) (by norm_num)).1).1
    dsimp [h]
    nlinarith
  · exact hmono (by norm_num) (by norm_num) (by norm_num)
  · have hb := (abs_lt.mp (hbound (97 / 100) (by norm_num)).1).2
    dsimp [h]
    nlinarith
  · dsimp [h]
    nlinarith [mul_pos hε hone]

end Hilbert16
