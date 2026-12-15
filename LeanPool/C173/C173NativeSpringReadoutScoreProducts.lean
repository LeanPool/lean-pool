/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeSpringVertexClockProduct
public import LeanPool.C173.C173NativeProfileE1LiteralShear
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! # C173 Native Spring Readout Score Products -/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ProbabilityTheory
namespace C173.SpringBridge
open C173.Pathwise C173.RootDensity C173.Call40 C173.Call44 C173.Call47

/-- The physical clock attached to each of the seven readout features. -/
def nativeSpringReadoutFeatureClock : Fin 7 → VertexKind :=
  ![.endpointZero, .endpointZero, .endpointHorizon, .endpointZero, .endpointHorizon, .trace, .trace]

/-- The bright-power degree of each original readout feature. -/
def nativeSpringReadoutFeatureDegree : Fin 7 → ℕ :=
  ![0, 2, 2, 4, 4, 2, 4]

/-- The integrated bright-power readout on its specified physical clock. -/
def nativeSpringReadoutFeature {H : ℝ≥0} (y : Call34.BrightPath H) (i : Fin 7) : ℝ :=
  ∫ t, (y t) ^ (nativeSpringReadoutFeatureDegree i) ∂vertexTimeMeasure H
    (nativeSpringReadoutFeatureClock i)

/-- The seven coefficients of the actual trap-score readout. -/
def nativeSpringReadoutTrapCoeffs (α T τ : ℝ) : Fin 7 → ℝ :=
  ![1/(2 * α) + τ/2, -(1/(4 * 16 * T)), -(1/(4 * 16 * T)), 0, 0, -(α/(2 * 16 * T)), 0]

/-- The seven coefficients of the actual quartic-score readout. -/
def nativeSpringReadoutQuarticCoeffs (α κ T τ : ℝ) : Fin 7 → ℝ :=
  let v := nativeProfileDarkVariance α κ T
  ![3 * v/(2 * α) + 3 * T/(4 * 16 * α ^ 2) + 3 * v * τ/2,
    -(3 * v/(4 * T * 16)), -(3 * v/(4 * T * 16)),
    -(1/(8 * T * 16 ^ 3)), -(1/(8 * T * 16 ^ 3)),
    3/(2 * 16 ^ 2)-3 * α * v/(2 * T * 16), -(α/(2 * T * 16 ^ 3))]

/-- Both actual native regular scores are finite linear combinations
of the same true seven readout features. The zero-degree endpoint
clock has unit mass by the original endpoint Dirac definition. -/
theorem native_spring_readout_feature_regular_scores {H : ℝ≥0} (α κ T : ℝ)
    (y : Call34.BrightPath H) :
    nativeProfileTrapScoreOnPath α T y =
      (∑ i : Fin 7, nativeSpringReadoutTrapCoeffs α T H i * nativeSpringReadoutFeature y i)
        ∧ nativeProfileE1Score α κ T y =
      (∑ i : Fin 7, nativeSpringReadoutQuarticCoeffs α κ T H i * nativeSpringReadoutFeature
        y i) := by
  let z₀ : Horizon (H : ℝ) := ⟨0, le_rfl, H.coe_nonneg⟩
  let zH : Horizon (H : ℝ) := ⟨H, H.coe_nonneg, le_rfl⟩
  have h₀ : nativeSpringReadoutFeature y 0 = 1 := by
    change (∫ t, (y t) ^ 0 ∂Measure.dirac z₀) = _
    simp only [pow_zero, integral_dirac]
  have h₁ : nativeSpringReadoutFeature y 1 = (y z₀) ^ 2 := by
    change (∫ t, (y t) ^ 2 ∂Measure.dirac z₀) = _
    exact integral_dirac (fun t => (y t) ^ 2) z₀
  have h₂ : nativeSpringReadoutFeature y 2 = (y zH) ^ 2 := by
    change (∫ t, (y t) ^ 2 ∂Measure.dirac zH) = _
    exact integral_dirac (fun t => (y t) ^ 2) zH
  have h₃ : nativeSpringReadoutFeature y 3 = (y z₀) ^ 4 := by
    change (∫ t, (y t) ^ 4 ∂Measure.dirac z₀) = _
    exact integral_dirac (fun t => (y t) ^ 4) z₀
  have h₄ : nativeSpringReadoutFeature y 4 = (y zH) ^ 4 := by
    change (∫ t, (y t) ^ 4 ∂Measure.dirac zH) = _
    exact integral_dirac (fun t => (y t) ^ 4) zH
  have h₅ : nativeSpringReadoutFeature y 5 = nativeProfileReadoutPower y 2 := rfl
  have h₆ : nativeSpringReadoutFeature y 6 = nativeProfileReadoutPower y 4 := rfl
  constructor
  · simp [nativeProfileTrapScoreOnPath, nativeProfileTrapScore, nativeSpringReadoutTrapCoeffs,
      Fin.sum_univ_succ, h₀, h₁, h₂, h₃, h₄, h₅, z₀, zH]; ring
  · simp [nativeProfileE1Score, nativeSpringReadoutQuarticCoeffs, Fin.sum_univ_succ,
      h₀, h₁, h₂, h₃, h₄, h₅, h₆, z₀, zH]; ring

/-- The true fixed-W product of any two native seven-feature
linear combinations is absolutely integrable on the original
harmonic sample law. In particular this controls S_g², S_g Sα and
Sα² in the paired scalar first-shear square, without differentiating
products of L² paths in an invalid stronger topology. -/
theorem native_spring_actual_readout_score_product_weighted_integrable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (h16 : Fintype.card ι = 16)
    {α κ T : ℝ} (hα : 0 < α) (hκ : 0 ≤ κ) (hT : 0 < T)
    (path : GibbsQuarticPath P (harmonicGraphMatrix G α κ) 0 0 T)
    (hind : path.InitialNoiseIndependent) {H : ℝ≥0} (hH : 0 < H)
    (a b c p q r : Horizon (H : ℝ)) (f g : Fin 7 → ℝ) :
    let Y (w : Ω) := Call34.observe (path.stateSegment H w)
    let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
    let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
    let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
    Integrable (fun w => W w * ((∑ i : Fin 7, f i * nativeSpringReadoutFeature (Y w) i)*
      (∑ j : Fin 7, g j * nativeSpringReadoutFeature (Y w) j))) P := by
  let Y (w : Ω) := Call34.observe (path.stateSegment H w)
  let U := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) a b c
  let V := measuredBrightBridge α (fun t : Horizon (H : ℝ) => (t : ℝ)) (fun t w => Y w t) p q r
  let W (w : Ω) := (U w ^ 2-Var[U;P]) * (V w ^ 2-Var[V;P])
  let E (i : Fin 7) (w : Ω) := nativeSpringReadoutFeature (Y w) i
  have eInt (i j : Fin 7) : Integrable (fun w => W w * (E i w * E j w)) P :=
    actual_original_spring_vertex_clock_product_integrable G h16 hα hκ hT path hind hH a b c p q r
      (nativeSpringReadoutFeatureClock i) (nativeSpringReadoutFeatureClock j)
      (nativeSpringReadoutFeatureDegree i) (nativeSpringReadoutFeatureDegree j)
  let J (i j : Fin 7) (w : Ω) := (f i * g j) * (W w * (E i w * E j w))
  have iJ (i j : Fin 7) : Integrable (J i j) P := (eInt i j).const_mul _
  have sums : Integrable (fun w => ∑ i : Fin 7, ∑ j : Fin 7, J i j w) P :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => iJ i j))
  refine sums.congr (Eventually.of_forall fun w => ?_)
  change (∑ i : Fin 7, ∑ j : Fin 7, J i j w) =
    W w * ((∑ i : Fin 7, f i * E i w) * (∑ j : Fin 7, g j * E j w))
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  dsimp only [J]
  ring

end C173.SpringBridge
