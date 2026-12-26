/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringDarkActionWordTable
public import LeanPool.C173.C173NativeSpringDarkForceClockVariance
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Seven Force Variance -/

public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call44

/-- The exact original ordinary force clock is the interval integral
after extending the same physical-time function by closed projection. -/
theorem native_spring_force_clock_to_interval {H : ℝ≥0} (f : Horizon (H : ℝ) → ℝ) :
    (∫ s, f s ∂vertexTimeMeasure H .force) =
      ∫ t in 0..(H : ℝ), f (projIcc 0 (H : ℝ) H.coe_nonneg t) := by
  change (∫ s : Horizon (H : ℝ), f s ∂(volume : Measure ℝ).comap Subtype.val) = _
  rw [intervalIntegral.integral_of_le H.coe_nonneg, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  rw [projIcc_of_mem H.coe_nonneg t.property]

/-- This is the actual row 4 of the entire original 8T-scaled action,
not a supplied square or changed plane clock. The factor 288T² is
12²·2T² before dividing back by (8T)² in the original variance. -/
theorem native_spring_seven_force_row_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : PairGraph) {α κ T : ℝ}
    (hK : (pairStiffness G α κ).PosDef) (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (pairStiffness G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (y : Call34.BrightPath H) :
    let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
      (0 : Call34.BrightPath H)
    let ν := vertexTimeMeasure H .force
    let m (s : Horizon (H : ℝ)) := y s/16
    Var[nativeSpringSevenActionComponents G α κ T y 4;μ] =
      288 * T ^ 2 * (∫ p : Horizon (H : ℝ) × Horizon (H : ℝ),
        m p.1 ^ 2 * m p.2 ^ 2 * C173.SpringProfile.twoTimeKernel α |(p.1 : ℝ)-(p.2 : ℝ)| κ
          ∂(ν.prod ν)) := by
  let μ := Call34.shiftedDarkKernel (P.map (Call34.darkProject ∘ path.stateSegment H))
    (0 : Call34.BrightPath H)
  let ν := vertexTimeMeasure H .force
  let m (s : Horizon (H : ℝ)) := y s/16
  let J (z : StatePath Site H) :=
    ∫ s, m s ^ 2 * nativeSpringDarkForce G α κ s z ∂ν
  have hR : nativeSpringSevenActionComponents G α κ T y 4 = (12 : ℝ) • J := by
    funext z
    change 12 * (∫ t in 0..(H : ℝ),
      (nativeSpringExtendedBright y t) ^ 2 * nativeSpringExtendedH G α κ z t) = 12 * J z
    apply congrArg ((12 : ℝ)*·)
    have e := native_spring_force_clock_to_interval
      (fun s : Horizon (H : ℝ) => m s ^ 2 * nativeSpringDarkForce G α κ s z)
    refine Eq.trans ?_ e.symm
    apply intervalIntegral.integral_congr
    intro t _
    let s : Horizon (H : ℝ) := projIcc 0 (H : ℝ) H.coe_nonneg t
    have et : extendPath H.coe_nonneg z t = z s := rfl
    have es := (native_spring_dark_action_shapes_as_actual_words G α κ s z).2.2.2.2
    change (m s) ^ 2 * nativeSpringExtendedH G α κ z t =
      (m s) ^ 2 * nativeSpringDarkForce G α κ s z
    have hz : nativeSpringExtendedH G α κ z t = nativeSpringDarkForce G α κ s z := by
      have ez : extendPath H.coe_nonneg z (s : ℝ) = z s := by
        simp only [extendPath, projIcc_of_mem H.coe_nonneg s.property]
      rw [← es]
      unfold nativeSpringExtendedH
      rw [et, ez]
    rw [hz]
  have hβ : Continuous (fun s => (m s) ^ 2) := (y.continuous.div_const 16).pow 2
  have hV := native_spring_dark_force_bulk_variance G hK hα hκ hT path hind hH
    (fun s => (m s) ^ 2) hβ
  change Var[nativeSpringSevenActionComponents G α κ T y 4;μ] = _
  rw [hR, variance_smul, hV]
  ring

end C173.SpringBridge
