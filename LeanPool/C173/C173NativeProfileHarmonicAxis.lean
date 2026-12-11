/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeProfileCommonBaseline
public import LeanPool.C173.C173NativeOffDiagonalRootRN
public import LeanPool.C173.C173NativeCommonObservation
import Mathlib.Tactic.Linarith

/-! # Along the entire seated harmonic spring axis, the actual observed root is one -/
@[expose] public section
noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace C173.Call47
open Pathwise RootDensity
open Call45 (stiffnessShiftSize)

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- For a shifted spring at the same trap and zero quartic coupling,
the native conditional root is still one almost everywhere under the
same original scalar observed harmonic law. This is a law identity,
not an inference from just the baseline derivative. -/
theorem nativeGraphConditionalRoot_harmonic_spring_ae_one [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] (G : SimpleGraph ι) [DecidableRel G.Adj] {α κ k T : ℝ}
    (hα : 0 < α) (hκ : 0 ≤ κ) (hk : 0 ≤ k) (hT : 0 < T)
    (hNear : stiffnessShiftSize (harmonicGraphMatrix G α κ) (harmonicGraphMatrix G α k) < α / 4)
    {H : ℝ≥0} (hH : 0 < H)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (target : GibbsQuarticPath P' (harmonicGraphMatrix G α k) 0 0 T)
    (hind : path.InitialNoiseIndependent) (hind' : target.InitialNoiseIndependent) :
    let K₀ := harmonicGraphMatrix G α κ
    let μ := P.map (path.stateSegment H)
    let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
    let ν := μ.map obs
    nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] (α,k,0) =ᵐ[ν] fun _ ↦ 1 := by
  let K₀ : ι → ι → ℝ := harmonicGraphMatrix G α κ
  let μ := P.map (path.stateSegment H)
  let obs : StatePath ι H → C(Horizon H, ℝ) := fun p ↦ unweightedReadout.comp p
  let ν := μ.map obs
  let ν' := (P'.map (target.stateSegment H)).map obs
  let : IsFiniteMeasure μ := Measure.isFiniteMeasure_map P _
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ _
  let A := nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] (α,k,0)
  have hEq : ν' = ν := native_harmonic_observation_law_eq G G rfl hα hk hκ hT
    target path hind' hind hH
  have hRN : ν'.rnDeriv ν =ᵐ[ν] fun y ↦ ENNReal.ofReal ((A y)^2) :=
    nativeGraphConditionalMixedRootJet_matches_target_rn G (α,k,0) hα hκ hT le_rfl
      hNear hH path target
  rw [hEq] at hRN
  have hSq := hRN.symm.trans (Measure.rnDeriv_self ν)
  change A =ᵐ[ν] fun _ ↦ 1
  filter_upwards [hSq] with y hy
  have hp : 0 ≤ A y := by
    change 0 ≤ nativeGraphConditionalMixedRootJet G H.coe_nonneg μ K₀ T [] (α,k,0) y
    rw [nativeGraphConditionalMixedRootJet_nil]
    exact Real.sqrt_nonneg _
  have h : (A y)^2 = 1 := by
    calc
      _ = (ENNReal.ofReal ((A y)^2)).toReal := (ENNReal.toReal_ofReal (sq_nonneg _)).symm
      _ = 1 := congrArg ENNReal.toReal hy
  nlinarith [sq_nonneg (A y-1)]

end C173.Call47
