/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Capacity.Representative.Subsequence
public import LeanPool.SolaUnique.Library.Sobolev.Product.BoundedZero
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.VectorChain.Chain
public import LeanPool.SolaUnique.Library.Testing.LocalTesting.Defs
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Splitting an integral by a.e. equalities

For positive measures `d`, `c` on a measurable space and a real function `F` that agrees
`d`-a.e. with a `d`-integrable `H` and `c`-a.e. with `a • φ` for a `c`-integrable `φ`, the
integral of `F` against `d + c` splits as `∫ H ∂d + a * ∫ φ ∂c`. The a.e. equalities give the
integrability of `F` against each summand separately, so no mass bound is needed.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff NNReal

namespace PLaplace.Testing

/-- For positive measures `d`, `c` and real `F = H` `d`-a.e., `F = a φ` `c`-a.e., with `H`
`d`-integrable and `φ` `c`-integrable: `∫ F d(d + c) = ∫ H dd + a ∫ φ dc`. -/
theorem integral_split_of_ae_eq {Y : Type*} [MeasurableSpace Y] (d c : Measure Y)
    (F H φ : Y → ℝ) (a : ℝ) (hd : Integrable H d) (hc : Integrable φ c) (hFd : F =ᵐ[d] H)
    (hFc : F =ᵐ[c] fun y => a * φ y) :
    ∫ y, F y ∂(d + c) = (∫ y, H y ∂d) + a * ∫ y, φ y ∂c := by
  have hFd' : Integrable F d := hd.congr hFd.symm
  have hFc' : Integrable F c := (hc.const_mul a).congr hFc.symm
  rw [integral_add_measure hFd' hFc', integral_congr_ae hFd, integral_congr_ae hFc,
    integral_const_mul]

end PLaplace.Testing

end
