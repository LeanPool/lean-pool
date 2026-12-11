/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeOffDiagonalRoot
public import LeanPool.C173.C173NativeObservedRealDensity

/-! # Literal Radon–Nikodym identification of the jointly smooth root representative -/
@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity Call46
open Call45 (stiffnessShiftSize)

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'} (G : SimpleGraph ι) [DecidableRel G.Adj]

private theorem ofReal_sq_sqrt (r : ℝ) :
    ENNReal.ofReal ((Real.sqrt r) ^ 2) = ENNReal.ofReal r := by
  by_cases hr : 0 ≤ r
  · rw [Real.sq_sqrt hr]
  · have h : r ≤ 0 := (lt_of_not_ge hr).le
    rw [Real.sqrt_eq_zero_of_nonpos h, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero,
      ENNReal.ofReal_eq_zero.mpr h]

/-- The empty word used by the joint Fréchet root theorem is exactly
the square root of the original target/readout RN derivative almost
everywhere. The signed B5 radius premise is retained explicitly. -/
theorem nativeGraphConditionalMixedRootJet_matches_target_rn [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {α κ T : ℝ} (θ : NativeGraphParams)
    (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T) (hu : 0 ≤ θ.2.2)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix G α κ)
      (harmonicGraphMatrix G θ.1 θ.2.1) < α / 4)
    {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G θ.1 θ.2.1)
      (fun _ ↦ θ.2.2) 0 T) :
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    let ν' := (P'.map (target.stateSegment H)).map obs
    let A (y : C(Horizon H, ℝ)) := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] θ y
    ν'.rnDeriv ν =ᵐ[ν] fun y ↦ ENNReal.ofReal ((A y) ^ 2) := by
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let ν' := (P'.map (target.stateSegment H)).map obs
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let A (y : C(Horizon H, ℝ)) := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] θ y
  let r (y : C(Horizon H, ℝ)) := nativeGraphConditionalMixedJet G H.coe_nonneg μ K₀ T [] θ y
  have hA : Measurable A := measurable_nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] θ
  have hLaw : ν' = ν.withDensity (fun y ↦ ENNReal.ofReal ((A y) ^ 2)) := by
    refine (native_graph_observed_law_with_real_conditional_density G path target hα hκ hu
      hT hNear hH).trans ?_
    apply withDensity_congr_ae
    apply Eventually.of_forall
    intro y
    have hroot : A y = Real.sqrt (r y) :=
      nativeGraphConditionalMixedRootJet_nil G H.coe_nonneg μ K₀ T θ y
    have hIntegral : r y = ∫ p, nativeGraphPathDensity G H.coe_nonneg p K₀ T θ ∂condDistrib
      id obs μ y := by
      unfold r nativeGraphConditionalMixedJet
      change (∫ p, nativeGraphPathDensity G H.coe_nonneg p K₀ T θ * 1 ∂condDistrib id obs μ y) = _
      simp only [mul_one]
    change ENNReal.ofReal (∫ p, nativeGraphPathDensity G H.coe_nonneg p K₀ T θ ∂condDistrib
      id obs μ y) =
      ENNReal.ofReal ((A y) ^ 2)
    exact ((congrArg ENNReal.ofReal hIntegral.symm).trans (ofReal_sq_sqrt (r y)).symm).trans
      (congrArg (fun z : ℝ ↦ ENNReal.ofReal (z ^ 2)) hroot.symm)
  change ν'.rnDeriv ν =ᵐ[ν] fun y ↦ ENNReal.ofReal ((A y) ^ 2)
  rw [hLaw]
  exact Measure.rnDeriv_withDensity ν (ENNReal.measurable_ofReal.comp (hA.pow_const 2))

end C173.Call47
