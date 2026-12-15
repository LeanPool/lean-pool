/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import Mathlib.Analysis.Analytic.Polynomial

/-!
# Joint smoothness of the explicit source host

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.2–2.3, lines 199–237.
DAG node: `G05_HostSourceSmoothness`. The interpolation grids are fixed; all tests in
`nodalValue` are independent of the varying parameter. No positivity is needed.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSourceFamily

open Hilbert16Target
open scoped ContDiff

/-- The specified source field is jointly smooth in splitting parameters, the last ratio
parameter, and the spatial point. Expand the two finite interpolation sums. Each term
is a product of a fixed polynomial evaluation and an affine function of the ratio
parameter. The remaining field operations are finite sums and products of these
smooth functions and coordinate projections. -/
theorem parameterField_contDiff {s : ℕ} (d : Data s) (T : ℝ) :
    ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ parameterField d T x.1 x.2) := by
  classical
  have hp (P : MvPolynomial (Fin 2) ℝ) :
      ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ MvPolynomial.eval x.2 P) :=
    (AnalyticOnNhd.eval_mvPolynomial P).contDiff.comp contDiff_snd
  have hn (F : PerturbationFamily.Component) (j : Fin (2 * s + 1)) (r : ℝ) :
      ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ nodalValue d F x.1.2 j r) := by
    unfold nodalValue perturbedRatio
    apply contDiff_const.add
    apply ContDiff.sum
    intro k _
    split_ifs <;> fun_prop
  have hw (F : PerturbationFamily.Component) :
      ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ MvPolynomial.eval x.2 (weight d F x.1.2)) := by
    simp only [weight, positiveInterpolant, map_sum, map_mul, map_pow]
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul
    · exact (hp _).pow 2
    · unfold positiveInterpolationRow
      split_ifs with hrow
      · simp only [Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          map_sum, map_mul, MvPolynomial.eval_C]
        apply ContDiff.sum
        intro r _
        exact (hn F j r).mul (hp _)
      · simp only [Polynomial.eval₂_one, map_one]
        exact contDiff_const
  apply contDiff_pi.mpr
  intro j
  simp only [parameterField, field, fieldValue, polynomialField, PerturbationFamily.field,
    map_add, map_mul, map_sum, MvPolynomial.eval_C]
  apply ContDiff.add
  · apply (hp _).mul
    simp only [unperturbedField, map_add, map_mul]
    exact (((hw .A).mul (hp _)).mul (hp _)).add
      (((hw .B).mul (hp _)).mul (hp _)) |>.add
      (((hw .C).mul (hp _)).mul (hp _))
  · apply ContDiff.sum
    intro e _
    exact (by fun_prop : ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ x.1.1 e)).mul (hp _)

end Hilbert16.HostSourceFamily
