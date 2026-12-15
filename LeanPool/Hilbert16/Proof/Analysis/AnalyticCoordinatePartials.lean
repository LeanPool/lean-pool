/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Analyticity of ordinary coordinate partial derivatives

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, line 315,
and §3.3, line 350. DAG node: `C07_AnalyticCoordinatePartials`.

The manuscript uses analytic formulas in its C² Taylor expansions. This module proves
the omitted analytic-calculus bridge: the ordinary derivatives of the coordinate slices
are jointly analytic on the same open domain. It uses Mathlib's `deriv`, `fderiv` and
`AnalyticOnNhd` directly, with no new notion of a partial derivative.
-/

@[expose] public section

namespace Hilbert16

/-- Both ordinary coordinate partial derivatives of a jointly real analytic function
are jointly analytic, with their values and existence given by its Fréchet derivative.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2, line 315,
and §3.3, line 350. DAG node: `C07_AnalyticCoordinatePartials`.
The following proof supplies the analytic-calculus detail omitted by the source.

`P` differentiates the first coordinate and `X` the second coordinate. They are the
actual total `deriv` functions. All regularity and derivative conclusions concern points
of `Ω`; no behavior outside `Ω` is prescribed. The domain may be empty, disconnected or
nonrectangular. The premise is joint analyticity, and no mixed-partial identity is claimed.

Proof, following the six steps of the DAG:

1. Set `E = ℝ × ℝ` and `D(q) = fderiv ℝ H q`. By `AnalyticOnNhd.fderiv`, `D` is
   analytic on a neighborhood of each point of `Ω`. Its scalar codomain `ℝ` is complete,
   as required by that theorem. This uses the ordinary Fréchet derivative, not a
   derivative within `Ω`, and requires no separate `UniqueDiffOn` hypothesis.

2. For `e₁ = (1,0)` and `e₂ = (0,1)`, fixed-vector evaluation is the existing continuous
   linear map `ContinuousLinearMap.apply ℝ ℝ e`. Its value at `L` is exactly `L(e)`.
   Postcompose `D` with each evaluation using `ContinuousLinearMap.comp_analyticOnNhd`.
   Thus `A₁(q) = D(q)(1,0)` and `A₂(q) = D(q)(0,1)` are jointly analytic on `Ω`.

3. Analytic smoothness, `AnalyticOnNhd.contDiffOn_of_completeSpace` at order one,
   gives `ContDiffOn ℝ 1 H Ω`. At `q = (η,z) ∈ Ω`, openness gives `Ω ∈ nhds q`.
   Apply `ContDiffOn.contDiffAt`, then `ContDiffAt.differentiableAt_one`, and then
   `DifferentiableAt.hasFDerivAt` to obtain `HasFDerivAt H (D(q)) q`.
   The affine coordinate curves `i_z(t) = (t,z)` and `j_η(y) = (η,y)` have derivatives
   `(1,0)` and `(0,1)`, respectively, by `hasDerivAt_id`, `hasDerivAt_const` and
   `HasDerivAt.prodMk`. Both pass through `q`. The argument is local: neither curve
   has to map all of `ℝ` into `Ω`.

4. Apply `HasFDerivAt.comp_hasDerivAt` to `H` and the two coordinate curves at `η`
   and `z`. This gives the two asserted `HasDerivAt` statements with values `A₁(q)`
   and `A₂(q)`. Their `.deriv` equalities identify `P(q) = A₁(q)` and `X(q) = A₂(q)`.
   Retaining the `HasDerivAt` statements ensures that these are actual derivatives,
   rather than default values of the total derivative operation.

5. The equalities in step 4 hold at every point of `Ω`. Their symmetries give
   `Set.EqOn A₁ P Ω` and `Set.EqOn A₂ X Ω`. Apply `AnalyticOnNhd.congr` with the
   given openness and the two analytic maps from step 2. It yields joint analyticity
   of `P` and `X` on `Ω`. The equality runs from the known analytic function to the
   desired one. Openness makes it an equality on a neighborhood of each point;
   equality only at a single point would not suffice.

6. Combine the two analytic predicates, the value equalities and the slice derivative
   statements. For empty `Ω`, every conclusion is vacuous. No compactness, positivity,
   connectedness or nonempty-domain assumption is used. Applying the same statement
   to either partial again yields higher analytic coordinate derivatives on `Ω`.
-/
theorem analytic_coordinate_partials (H : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (hΩ : IsOpen Ω) (hH : AnalyticOnNhd ℝ H Ω) :
    let P : ℝ × ℝ → ℝ := fun q ↦ deriv (fun t ↦ H (t, q.2)) q.1
    let X : ℝ × ℝ → ℝ := fun q ↦ deriv (fun y ↦ H (q.1, y)) q.2
    AnalyticOnNhd ℝ P Ω ∧ AnalyticOnNhd ℝ X Ω ∧
      ∀ q ∈ Ω,
        P q = (fderiv ℝ H q) (1, 0) ∧
        X q = (fderiv ℝ H q) (0, 1) ∧
        HasDerivAt (fun t ↦ H (t, q.2)) ((fderiv ℝ H q) (1, 0)) q.1 ∧
        HasDerivAt (fun y ↦ H (q.1, y)) ((fderiv ℝ H q) (0, 1)) q.2 := by
  dsimp only
  have hD : AnalyticOnNhd ℝ (fderiv ℝ H) Ω := hH.fderiv
  have hA₁ : AnalyticOnNhd ℝ (fun q ↦ (fderiv ℝ H q) (1, 0)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).comp_analyticOnNhd hD
  have hA₂ : AnalyticOnNhd ℝ (fun q ↦ (fderiv ℝ H q) (0, 1)) Ω :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).comp_analyticOnNhd hD
  have hC : ContDiffOn ℝ 1 H Ω := hH.contDiffOn_of_completeSpace
  have hFd (q : ℝ × ℝ) (hq : q ∈ Ω) : HasFDerivAt H (fderiv ℝ H q) q :=
    (hC.contDiffAt (hΩ.mem_nhds hq)).differentiableAt_one.hasFDerivAt
  have hP (q : ℝ × ℝ) (hq : q ∈ Ω) :
      HasDerivAt (fun t ↦ H (t, q.2)) ((fderiv ℝ H q) (1, 0)) q.1 :=
    (hFd q hq).comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hX (q : ℝ × ℝ) (hq : q ∈ Ω) :
      HasDerivAt (fun y ↦ H (q.1, y)) ((fderiv ℝ H q) (0, 1)) q.2 :=
    (hFd q hq).comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  refine ⟨hA₁.congr hΩ (fun q hq ↦ (hP q hq).deriv.symm),
    hA₂.congr hΩ (fun q hq ↦ (hX q hq).deriv.symm), ?_⟩
  intro q hq
  exact ⟨(hP q hq).deriv, (hX q hq).deriv, hP q hq, hX q hq⟩

end Hilbert16
