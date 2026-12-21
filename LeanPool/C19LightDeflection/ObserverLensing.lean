/-
Copyright (c) 2026 Greg Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import LeanPool.LatticeDiracDerivation.Metric.LocalTensor

/-!
# The chi-observer bridge for C19 light deflection

The observer is not an external detector: clock, ruler, null cone, and
angular readout are all defined from the same local chi field.
-/

@[expose] public section

namespace LightDeflection
noncomputable section

/-- Prescribed local clock scale as a function of the dimensionless dent. -/
def chiClockScale (d : ℝ) : ℝ := 1 - d
/-- Square of the prescribed clock scale. -/
def chiTimeSq (d : ℝ) : ℝ := chiClockScale d ^ 2
/-- Reciprocal square of the prescribed clock scale. -/
def chiDistanceSq (d : ℝ) : ℝ := 1 / chiClockScale d ^ 2
/-- Squared optical index in the specified observer calibration. -/
def chiIndexSq (d : ℝ) : ℝ := chiDistanceSq d / chiTimeSq d

theorem chiClockScale_zero : chiClockScale 0 = 1 := by simp [chiClockScale]
theorem chiClockScale_one : chiClockScale 1 = 0 := by simp [chiClockScale]
theorem chiTimeSq_law (d : ℝ) : chiTimeSq d = (1 - d) ^ 2 := by rfl

theorem chiDistanceSq_law (d : ℝ) :
    chiDistanceSq d = 1 / (1 - d) ^ 2 := by rfl

theorem chiReciprocalClockRuler {d : ℝ} (hd : d ≠ 1) :
    chiClockScale d * (1 / chiClockScale d) = 1 := by
  simpa [chiClockScale, one_div] using
    (mul_inv_cancel₀ (by simpa [chiClockScale] using sub_ne_zero.mpr (Ne.symm hd)))

theorem chiIndexSq_law (d : ℝ) :
    chiIndexSq d = 1 / (1 - d) ^ 4 := by
  simp [chiIndexSq, chiDistanceSq, chiTimeSq, chiClockScale]
  field_simp

theorem chiTimeSq_base : chiTimeSq 0 = 1 := by simp [chiTimeSq, chiClockScale]
theorem chiDistanceSq_base : chiDistanceSq 0 = 1 := by simp [chiDistanceSq, chiClockScale]
theorem chiIndexSq_base : chiIndexSq 0 = 1 := by
  simp [chiIndexSq, chiDistanceSq, chiTimeSq, chiClockScale]

theorem chiIndexSq_response : HasDerivAt chiIndexSq 4 0 := by
  have hbase : HasDerivAt (fun d : ℝ => 1 - d) (-1) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (0 : ℝ)) using 1
    norm_num
  have hratio : HasDerivAt (fun d : ℝ => 1 / (1 - d) ^ 4) 4 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div (hbase.pow 4) (by norm_num) using 1
    norm_num
  have heq : chiIndexSq = (fun d : ℝ => 1 / (1 - d) ^ 4) := by
    funext d
    exact chiIndexSq_law d
  rw [heq]
  exact hratio

/-- Prescribed squared signal speed used by the calibration model. -/
def chiSignalSpeedSq (d : ℝ) : ℝ := chiClockScale d ^ 4
/-- Continuous radar ruler squared, computed from clock time and signal speed. -/
def radarRulerSq (d : ℝ) : ℝ := chiTimeSq d / chiSignalSpeedSq d

theorem chiSignalSpeedSq_base : chiSignalSpeedSq 0 = 1 := by
  simp [chiSignalSpeedSq, chiClockScale]

theorem radarRuler_law (d : ℝ) :
    radarRulerSq d = chiDistanceSq d := by
  simp [radarRulerSq, chiTimeSq, chiSignalSpeedSq, chiDistanceSq, chiClockScale]
  field_simp

theorem chiSignalSpeedSq_response : HasDerivAt chiSignalSpeedSq (-4) 0 := by
  unfold chiSignalSpeedSq chiClockScale
  convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    (hasDerivAt_id' (0 : ℝ))).pow 4) using 1
  norm_num

theorem radarRuler_response : HasDerivAt radarRulerSq 2 0 := by
  have ht : HasDerivAt chiTimeSq (-2) 0 := by
    unfold chiTimeSq chiClockScale
    convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (hasDerivAt_id' (0 : ℝ))).pow 2) using 1
    norm_num
  have hv := chiSignalSpeedSq_response
  have h := ht.div hv (by simp [chiSignalSpeedSq_base])
  change HasDerivAt (fun d => chiTimeSq d / chiSignalSpeedSq d) 2 0
  convert h using 1
  · norm_num [chiSignalSpeedSq_base, chiTimeSq_base]

/-- The existing local tensor metric specialized to squared cone speed `x ^ 2`. -/
def chiObserverMetric (x : ℝ) : LeanMetric.LocalTensor.Tensor :=
  LeanMetric.LocalTensor.metric x (x ^ 2)

/-- The quadratic form of the existing local tensor model. -/
def metricForm (g : LeanMetric.LocalTensor.Tensor) (t u v w : ℝ) : ℝ :=
  LeanMetric.LocalTensor.form g t u v w

theorem chiObserverMetric_form (x t u v w : ℝ) :
    metricForm (chiObserverMetric x) t u v w =
      -x * t^2 + x⁻¹ * (u^2 + v^2 + w^2) := by
  rw [metricForm, chiObserverMetric, LeanMetric.LocalTensor.interval]
  congr 1
  field_simp

theorem chiObserverMetric_null_iff {x : ℝ} (hx : 0 < x) (t u v w : ℝ) :
    metricForm (chiObserverMetric x) t u v w = 0 ↔
      u^2 + v^2 + w^2 = x^2 * t^2 := by
  rw [chiObserverMetric_form]
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    rw [h]
    field_simp
    ring

theorem chiNullSpeed {x : ℝ} (hx : 0 < x) :
    metricForm (chiObserverMetric x) 1 x 0 0 = 0 := by
  apply (chiObserverMetric_null_iff hx 1 x 0 0).2
  ring

/-- Local derivative of the specified observer index at the unperturbed point. -/
def inferredBendingCoefficient : ℝ := deriv chiIndexSq 0

theorem inferredBendingCoefficient_eq_four : inferredBendingCoefficient = 4 := by
  simpa [inferredBendingCoefficient] using chiIndexSq_response.deriv

/-- Candidate signed scalar deflection value; no ray angle is identified here. -/
def signedWeakDeflection (mass impact : ℝ) : ℝ :=
  -inferredBendingCoefficient * mass / impact
/-- Positive oriented magnitude assigned by the scalar calibration model. -/
def inwardWeakDeflectionMagnitude (mass impact : ℝ) : ℝ :=
  inferredBendingCoefficient * mass / impact

theorem signedWeakDeflection_law {mass impact : ℝ} (_hb : 0 < impact) :
    signedWeakDeflection mass impact = -4 * mass / impact := by
  simp [signedWeakDeflection, inferredBendingCoefficient_eq_four]

theorem inwardWeakDeflection_law {mass impact : ℝ} (_hb : 0 < impact) :
    inwardWeakDeflectionMagnitude mass impact = 4 * mass / impact := by
  simp [inwardWeakDeflectionMagnitude, inferredBendingCoefficient_eq_four]

theorem inwardWeakDeflection_positive {mass impact : ℝ}
    (hm : 0 < mass) (hb : 0 < impact) :
    0 < inwardWeakDeflectionMagnitude mass impact := by
  rw [inwardWeakDeflection_law hb]
  positivity

/-! Red-team no-go: the unchanged outer cone has response 2*eta. -/
/-- Affine first order index model with response parameter `2 * eta`. -/
def unchangedActionIndex (eta d : ℝ) : ℝ := 1 + 2 * eta * d

theorem unchangedActionIndex_response (eta : ℝ) :
    HasDerivAt (unchangedActionIndex eta) (2 * eta) 0 := by
  unfold unchangedActionIndex
  convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
    ((hasDerivAt_const (0 : ℝ) (2 * eta)).mul (hasDerivAt_id' (0 : ℝ))) using 1
  ring

theorem unchangedAction_no_einstein {eta : ℝ} (heta : eta < 0) :
    ¬ HasDerivAt (unchangedActionIndex eta) 4 0 := by
  intro h
  have h1 := (unchangedActionIndex_response eta).deriv
  have h2 := h.deriv
  rw [h2] at h1
  linarith

theorem observerBridge_closes {mass impact : ℝ}
    (hm : 0 < mass) (hb : 0 < impact) :
    inferredBendingCoefficient = 4 ∧
      signedWeakDeflection mass impact = -4 * mass / impact ∧
      0 < inwardWeakDeflectionMagnitude mass impact := by
  exact ⟨inferredBendingCoefficient_eq_four,
    signedWeakDeflection_law hb,
    inwardWeakDeflection_positive hm hb⟩

end
end LightDeflection
