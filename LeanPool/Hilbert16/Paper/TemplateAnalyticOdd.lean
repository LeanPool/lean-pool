/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analyticity and oddness of the paired exponential template

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, equation `eq:template`
(lines 92–95) and the first fact in §4.1 (line 391). DAG node: `R03_TemplateAnalyticOdd`.
The source gives the formula and its oddness. The finite analytic closure argument below
supplies the regularity used by the root certification argument.

This module uses the existing `Hilbert16.template` without changing its definition.
All real parameters and the empty index type are allowed. Positivity hypotheses for the
compiler and the numerical certificate belong to those separate statements. In particular,
analyticity and oddness do not imply that the origin or any other root is simple.
-/

@[expose] public section

namespace Hilbert16

/-- The paired exponential template is analytic everywhere, differentiable, continuous and odd,
and vanishes at zero, for arbitrary real parameters and any finite number of pairs.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, equation `eq:template`
(lines 92–95) and §4.1 (line 391). This is DAG node `R03_TemplateAnalyticOdd`.
The source's explicit oddness computation is retained; analytic closure details are supplied
by the agent. No root count or nonzero derivative is part of this statement.

Proof:

1. Fix a real point `x`. By `analyticAt_const` and `analyticAt_id`, real constants and
   the identity function are analytic at `x`. Using `AnalyticAt.sub` on zero and the
   identity gives analyticity of `z ↦ -z`. Using `AnalyticAt.mul` with constant factors
   gives analyticity of `z ↦ a * z` and `z ↦ (-a) * z`.

2. If a real phase `p` is analytic at `x`, the global theorem `analyticAt_rexp` gives
   analyticity of `Real.exp` at `p x`. Then `AnalyticAt.comp` gives analyticity of
   `z ↦ Real.exp (p z)` at `x`. The outer germ is at the phase value, not necessarily
   at `x`. Apply this to the four phases from step 1 to obtain analytic germs for
   `exp z`, `exp (-z)`, `exp (a * z)` and `exp ((-a) * z)`.

3. For each index `i`, multiply the first two exponentials by the constant `b i` and
   subtract from `a * z` and `(-a) * z`. Constant, multiplication and subtraction
   closure give analytic germs for both phases. Compose each with `Real.exp` as in
   step 2, subtract, and multiply by the constant `α i`. This proves analyticity of
   the paired summand
   `S i z = α i * (exp (a * z - b i * exp z) - exp ((-a) * z - b i * exp (-z)))`.
   The same closure rules give analyticity of
   `P z = γ * (exp (a * z) - exp ((-a) * z))`.

4. Apply `Finset.analyticAt_sum` to the paired summands indexed by the whole `Fin N`
   and then `AnalyticAt.add` to add `P`. Evaluation of the finite function sum gives
   exactly the defining formula of `template`. Since `x` was arbitrary, this proves
   the first conjunct. The finite-sum theorem includes `N = 0`.

5. Apply `AnalyticAt.differentiableAt` at each real point. By the pointwise definition
   of `Differentiable`, this gives global differentiability. Apply
   `Differentiable.continuous` to obtain global continuity. Neither conclusion asserts
   that the derivative is nonzero.

6. Fix `z` and expand the template at `-z`. The identities `a * (-z) = (-a) * z`,
   `(-a) * (-z) = a * z` and `-(-z) = z` exchange the two exponential terms of `P`,
   so `P (-z) = -P z`. They also exchange the two exponential terms of every `S i`.
   Since each pair uses the same `α i` and `b i`, subtraction reversal and
   multiplication by a negative give `S i (-z) = -S i z`. No index permutation or
   identity concerning the exponential itself is needed.

7. A finite sum of negatives is the negative of its finite sum: the empty case is
   zero, and the insertion step follows from `(-u) + (-v) = -(u + v)`. Apply this
   identity to step 6 and add the pure term to obtain the oddness conjunct.

8. At `z = 0` both exponents in the pure term are zero, and both exponents in the
   `i`th pair are `0 - b i * exp 0`. Every difference is therefore zero. The pure
   term and finite sum vanish, yielding the final conjunct, also when `N = 0`.

Edge cases: `a`, `γ`, `α i` and `b i` may be zero or negative, and the `b i` may repeat.
If `γ = 0` and all `α i = 0`, the template is identically zero and satisfies every
conclusion, but has no simple root. If `a = 0`, only the pure term necessarily vanishes.
The statement concerns real analytic germs at real points, with no complex-domain claim.
-/
theorem template_analytic_odd (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ) :
    (∀ x : ℝ, AnalyticAt ℝ (template N a γ α b) x) ∧
      Differentiable ℝ (template N a γ α b) ∧
      Continuous (template N a γ α b) ∧
      (∀ x : ℝ, template N a γ α b (-x) = -template N a γ α b x) ∧
      template N a γ α b 0 = 0 := by
  have hanalytic (x : ℝ) : AnalyticAt ℝ (template N a γ α b) x := by
    have hid : AnalyticAt ℝ (fun z : ℝ ↦ z) x := analyticAt_id
    have hlinear (c : ℝ) : AnalyticAt ℝ (fun z : ℝ ↦ c * z) x :=
      analyticAt_const.mul hid
    have hneg : AnalyticAt ℝ (fun z : ℝ ↦ -z) x := by
      simpa only [neg_one_mul] using hlinear (-1)
    unfold template
    refine (analyticAt_const.mul ((hlinear a).rexp.sub (hlinear (-a)).rexp)).add ?_
    apply Finset.analyticAt_fun_sum
    intro i _
    exact analyticAt_const.mul
      (((hlinear a).sub (analyticAt_const.mul hid.rexp)).rexp.sub
        ((hlinear (-a)).sub (analyticAt_const.mul hneg.rexp)).rexp)
  have hdiff : Differentiable ℝ (template N a γ α b) :=
    fun x ↦ (hanalytic x).differentiableAt
  refine ⟨hanalytic, hdiff, hdiff.continuous, ?_, ?_⟩
  · intro x
    simp only [template, mul_neg, neg_mul, neg_neg, mul_sub, Finset.sum_sub_distrib]
    ring
  · simp [template]

end Hilbert16
