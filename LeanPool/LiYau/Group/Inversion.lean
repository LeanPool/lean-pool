/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Nash

/-! # Inversion preserves a bi-invariant Haar measure -/

@[expose] public section

open MeasureTheory Measure Metric
open scoped Pointwise
namespace LiYau
variable {X : Type*} [MetricSpace X] [Group X] [IsTopologicalGroup X]
  [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X] [IsIsometricSMul X X]

theorem group_inversion (μ : Measure X) [μ.Regular] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure] (r : ℝ) (hr : 0 < r)
    (k : μ (ball 1 r) < ⊤) : μ.IsInvInvariant := by
  let : IsHaarMeasure μ := ⟨⟩
  have i : (ball (1:X) r)⁻¹ = ball 1 r := by
    ext x
    have e := dist_mul_left x x⁻¹ 1
    rw [mul_inv_cancel,mul_one,dist_comm 1] at e
    simp [mem_ball,e]
  let c : ENNReal := μ.inv.haarScalarFactor μ
  have q : μ.inv = c • μ := isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have g := congrArg (fun ν : Measure X => ν (ball 1 r)) q
  rw [Measure.inv_apply,i,smul_apply,smul_eq_mul] at g
  have b := (ENNReal.mul_left_inj (measure_ball_pos μ 1 hr).ne' k.ne).mp
    ((one_mul _).trans g)
  constructor
  rw [q,← b,one_smul]

end LiYau
