/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringSevenClockTable
public import LeanPool.C173.C173NativeSpringSevenForceVariance

/-! # C173 Native Spring Clock Term Readback -/

public section
noncomputable section
open MeasureTheory Set
open scoped NNReal BigOperators
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call38 C173.Call40 C173.Call43 C173.Call44

/-- Literal vertex clock table: exactly the two endpoint Diracs and
the unnormalized physical bulk comap clocks. -/
theorem native_spring_actual_vertex_clock_by_kind {H : ℝ≥0}
    (v : VertexKind) (F : Horizon (H : ℝ) → ℝ) :
    (∫ t, F t ∂vertexTimeMeasure H v) =
      match v with
      | .endpointZero => F ⟨0, le_rfl, H.coe_nonneg⟩
      | .endpointHorizon => F ⟨H, H.coe_nonneg, le_rfl⟩
      | _ => ∫ t in 0..(H : ℝ), F (projIcc 0 (H : ℝ) H.coe_nonneg t) := by
  cases v with
  | endpointZero =>
      change (∫ t, F t ∂Measure.dirac (⟨0, le_rfl, H.coe_nonneg⟩ : Horizon (H : ℝ))) = _
      exact integral_dirac F _
  | endpointHorizon =>
      change (∫ t, F t ∂Measure.dirac (⟨H, H.coe_nonneg, le_rfl⟩ : Horizon (H : ℝ))) = _
      exact integral_dirac F _
  | force => exact native_spring_force_clock_to_interval F
  | trace => exact native_spring_force_clock_to_interval F
  | sextic => exact native_spring_force_clock_to_interval F

/-- Site summation can be put under the same physical original clock.
The proof uses actual finite Site, polynomial path/time continuity,
and the finite original vertex measures. -/
theorem native_spring_clock_term_value_site_sum
    {H : ℝ≥0} (G : PairGraph) (α k : ℝ) (y : Call34.BrightPath H)
    (v : NativeSpringClockTerm) (z : StatePath Site H) :
    nativeSpringClockTermValue G α k y v z =
      v.coefficient * ∫ t, (y t/16) ^ v.brightDegree*
        (∑ i : Site, nativeSpringDarkFlagWord G α k i v.flags t z) ∂vertexTimeMeasure H v.kind := by
  let ν := vertexTimeMeasure H v.kind
  let _ : IsFiniteMeasure ν := vertex_time_finite H v.kind
  let m (t : Horizon (H : ℝ)) := (y t/16) ^ v.brightDegree
  let J (i : Site) (t : Horizon (H : ℝ)) := nativeSpringDarkFlagWord G α k i v.flags t z
  have hM : Continuous m := (y.continuous.div_const 16).pow _
  have hJ (i : Site) : Continuous (J i) :=
    (native_spring_dark_clock_monomial_continuous G α k
      (id : Fin 2 → Fin 2) (fun _ => i) v.flags).comp
      (continuous_const.prodMk continuous_id)
  have hI (i : Site) : Integrable (fun t => m t * J i t) ν :=
    (hM.fun_mul (hJ i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change v.coefficient * (∑ i : Site, ∫ t, m t * J i t ∂ν) =
    v.coefficient*∫ t, m t * (∑ i : Site, J i t) ∂ν
  apply congrArg (v.coefficient * ·)
  rw [← integral_finsetSum _ (fun i _ => hI i)]
  simp_rw [Finset.mul_sum]

end C173.SpringBridge
