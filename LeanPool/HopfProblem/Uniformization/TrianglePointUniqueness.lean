/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
module

public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.Calculus.Deriv.Star
public import LeanPool.HopfProblem.InternalPrelude
public import LeanPool.HopfProblem.PeriodFamily.Core2

/-!
# Uniqueness of an upper-half-plane point from two coordinates
-/

open Set Function Filter Manifold Topology
open scoped BigOperators ComplexConjugate ContDiff ContinuousMap ENNReal EuclideanSpace Fin.NatCast
  InnerProductSpace Interval Matrix MatrixGroups NNReal Pointwise RealInnerProductSpace
  UpperHalfPlane

namespace Mathoverflow1973

public theorem
    SpecialPeriods.Triangle.complex_eq_of_re_eq_norm_add_one_eq {z w : ℂ} (hr : z.re = w.re)
    (hz : 0 < z.im) (hw : 0 < w.im) (hn : ‖z + 1‖ = ‖w + 1‖) : z = w := by
  apply Complex.ext hr
  apply (sq_eq_sq₀ hz.le hw.le).mp
  have hsq : Complex.normSq (z + 1) = Complex.normSq (w + 1) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    add_zero, hr] at hsq
  linarith only [hsq]

end Mathoverflow1973
