/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Newton.CenterAcceleration
public import LeanPool.C19Newton.Gradient

/-! # NewtonComparison -/

@[expose] public section

noncomputable section

namespace LeanNewton

open Filter Topology

variable {Site : Type} [Fintype Site]

/-!
# Conditional Newton comparison

The clock-gradient limit is already independent of material motion.  This file
records the exact final implication needed for Newtonian closure: once a
native packet response is shown to be a positive, preparation-independent
multiple of that clock slope, its measured acceleration has the inverse-square
limit and the attractive sign.  The response hypothesis is deliberately
explicit; it is not inserted into the v40.5 action.
-/

/-- The finite-baseline signed clock-gradient prediction. -/
def clockSlopeAt (r b : ℝ) : ℝ :=
  -(coupling * sourceMass) / (r * (r + b))

/-- The conditional acceleration for a specified positive clock-response coefficient. -/
def responseAccelerationAt (K r b : ℝ) : ℝ :=
  K * clockSlopeAt r b

theorem positive_response_inverse_square
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r) :
    Tendsto (fun b : ℝ => responseAccelerationAt K r b) (𝓝[>] 0)
      (𝓝 (-K * (coupling * sourceMass) / r ^ 2)) ∧
    ∀ b : ℝ, 0 < b → responseAccelerationAt K r b < 0 := by
  have hs := radial_limit hr
  constructor
  · have hlim := hs.1.const_mul K
    convert hlim using 1
    · funext b
      rfl
    · ring_nf
  · intro b hb
    have hsource : 0 < coupling * sourceMass :=
      mul_pos coupling_pos (source_calibration 0).2
    have hden : 0 < r * (r + b) := by positivity
    unfold responseAccelerationAt clockSlopeAt
    exact mul_neg_of_pos_of_neg hK
      (div_neg_of_neg_of_pos (neg_neg_of_pos hsource) hden)

theorem center_acceleration_inverse_square_of_clock_response
    (K r : ℝ) (hK : 0 < K) (hr : 0 < r)
    (measuredAcceleration : ℝ → ℝ)
    (hresponse : ∀ b : ℝ,
      measuredAcceleration b = responseAccelerationAt K r b) :
    Tendsto measuredAcceleration (𝓝[>] 0)
      (𝓝 (-K * (coupling * sourceMass) / r ^ 2)) ∧
    ∀ b : ℝ, 0 < b → measuredAcceleration b < 0 := by
  have h := positive_response_inverse_square K r hK hr
  constructor
  · exact h.1.congr' (Filter.Eventually.of_forall (fun b => (hresponse b).symm))
  · intro b hb
    rw [hresponse b]
    exact h.2 b hb

theorem center_acceleration_of_native_current_response
    (dt total K r b : ℝ) (coordinate : Site → ℝ)
    (chargePrev chargeCurrent chargeNext : Site → ℝ)
    (currentPrev currentNext : Site → Site → ℝ)
    (hdt : dt ≠ 0) (htotal : total ≠ 0)
    (hbalancePrev : localCurrentBalance chargePrev chargeCurrent currentPrev)
    (hbalanceNext : localCurrentBalance chargeCurrent chargeNext currentNext)
    (hantiPrev : ∀ i j, currentPrev i j = -currentPrev j i)
    (hantiNext : ∀ i j, currentNext i j = -currentNext j i)
    (hresponse :
      bondCurrentMoment coordinate currentNext
        - bondCurrentMoment coordinate currentPrev =
        2 * total * dt ^ 2 * responseAccelerationAt K r b) :
    centeredCenterAcceleration dt coordinate chargePrev chargeCurrent chargeNext total =
      responseAccelerationAt K r b := by
  rw [center_of_charge_acceleration_eq_current_variation dt total coordinate
    chargePrev chargeCurrent chargeNext currentPrev currentNext hdt htotal
    hbalancePrev hbalanceNext hantiPrev hantiNext]
  unfold centeredCurrentMomentVariation
  rw [hresponse]
  field_simp [hdt, htotal]

end LeanNewton
end
