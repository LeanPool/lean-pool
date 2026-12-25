/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Downstream LeanPool port of gpartin/C19Core at commit
08d4e14fc0b26857a08f631224cb58794a5abeae. The upstream C19Core source is
MIT-licensed; its attribution is retained in the repository notices.
-/
module

public import LeanPool.LatticeDiracDerivation.Metric.OpticalMetric

/-! ### Operational metric calibration interface

The input is an observational fit, not a continuum metric register. Once the
two positive readouts are supplied, the existing uniqueness theorem fixes the
candidate tensor and its signature.
-/

@[expose] public section
namespace LeanMetric

open LeanMetric.LocalTensor

noncomputable section

structure OperationalMetricCalibration (x f : ℝ) where
  clockPositive : 0 < x
  conePositive : 0 < f
  tensor : Tensor
  fit : Fits x f tensor

theorem operational_metric_tensor_eq
    {x f : ℝ} (cal : OperationalMetricCalibration x f) :
    cal.tensor = metric x f := by
  exact unique cal.conePositive cal.fit

theorem operational_metric_signature
    {x f : ℝ} (cal : OperationalMetricCalibration x f) :
    cal.tensor 0 0 < 0 ∧
      (∀ i, i ≠ 0 -> 0 < cal.tensor i i) ∧
      cal.tensor * dual x f = 1 ∧ dual x f * cal.tensor = 1 := by
  rw [operational_metric_tensor_eq cal]
  exact signature cal.clockPositive cal.conePositive

end
end LeanMetric

