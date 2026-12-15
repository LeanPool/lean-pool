/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CutTailAuxMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WallStripAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyQuantitiesMeasurable
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-!
# Helpers for `link_negPart_mean`: integration of the pointwise bound at phase zero

Source: Part V, Section 8.1. At phase zero, column zero and row `k`, with `z = cell g k`: the
negative part of the link is
at most `β (Y_z + U_{z,W₀} + U_{z,W₁} + C_a)` almost surely (`negPart_link_le` and the accounting
inequality of `accounting`), and
`E Y_z ≤ C_c` (`collection`, singleton list), `E U_{z,W} ≤ (S + 9) C₃` (`periodSlope_mean`, with the
tower property of the conditional mean, `CutTailAux.lintegral_wallBound_le`).

* `ae_tracks`: almost surely both walls track their nominal lines;
* `lintegral_negPart_link_le`: the mean of the negative part of the phase-zero link is at most `β
(C_c + 2 (S + 9) C₃ + C_a)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux

variable {μ : PlaneNorm} {f : FlatFace μ}

/-- Almost surely the walks of the two walls `W₀, W₁` of column zero track their nominal lines. -/
theorem ae_tracks
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ)
    (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      Tracks π (gridRoad g n 0 (true, 0)) x ∧ Tracks π (gridRoad g n 0 (true, 0 + 1)) x := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have h0 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n 0 (true, 0))
  have h1 := WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π
    (gridRoad g n 0 (true, 0 + 1))
  filter_upwards [h0, h1] with x hx0 hx1
  exact ⟨hx0, hx1⟩

/-- The value `β = 1 + β_act` of a pair is positive (`periodMean_nonneg`). -/
theorem value_pos
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) : 0 < π.value := by
  have hA := periodMean_nonneg P F hPF p hp hMoment hAtom μ hμ f π.roadA
  have := hA.trans (le_max_left (periodMean f.h π.roadA) (periodMean f.h π.roadB))
  unfold RoadPair.value
  linarith

/-- The mean of the negative part of the phase-zero link of column zero at row `k`. -/
theorem lintegral_negPart_link_le
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n)
    (k : ℤ) (S rObs K : ℕ) (hK : 1 ≤ K) (hr : LinkLocalityAux.roundErr g n ≤ 1 / 2)
    (Ca Cc C₃ : ℝ) (hCa : 0 ≤ Ca) (hCc : 0 ≤ Cc) (hC₃ : 0 ≤ C₃)
    (hacc : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        Accounted π k K (accessField π S rObs (cell g k) x +
          wallBound π S rObs (cell g k) (true, 0) x + wallBound π S rObs (cell g k) (true,
            0 + 1) x + Ca) x)
    (hcol : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∫⁻ x, ENNReal.ofReal (accessField π S rObs (cell g k) x) ∂(worldLaw P π.U (Bool × ℤ)) ≤
        ENNReal.ofReal Cc)
    (hslope : letI := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ (c : RoadCopy (Bool × ℤ)) (i : ℤ), ∫⁻ x, ENNReal.ofReal |periodSlope π c x i|
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (C₃ * π.value)) :
    letI := worldMeasurableSpace π.U (Bool × ℤ)
    ∫⁻ x, (-(link π 0 0 k x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ)) ≤
      ENNReal.ofReal (π.value * (Cc + 2 * (((S : ℝ) + 9) * C₃) + Ca)) := by
  let := worldMeasurableSpace π.U (Bool × ℤ)
  have hprob := WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hβ : 0 < π.value := value_pos P F hPF p hp hMoment hAtom μ hμ f π
  have hmp : CutTailAux.MergePres P π (Bool × ℤ) := CutTailAux.mergePres hPF π (Bool × ℤ)
  have hslopeM : ∀ c : RoadCopy (Bool × ℤ), ∀ i : ℤ,
      Measurable (fun w : World π.U (Bool × ℤ) => periodSlope π c w i) := fun c i =>
    (copyQuantities_measurable P F hPF p hp hMoment hAtom μ hμ f g n π c 0 i).2.2.2.1
  have hU : ∀ ℓ : Bool × ℤ, ∫⁻ x, ENNReal.ofReal (wallBound π S rObs (cell g k) ℓ x)
      ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (((S : ℝ) + 9) * C₃) := fun ℓ =>
    CutTailAux.lintegral_wallBound_le (S := S) (rObs := rObs) (z := cell g k) hmp
      (hslopeM (gridRoad g n 0 ℓ)) hβ hC₃ (fun i => hslope (gridRoad g n 0 ℓ) i)
  have hUm : ∀ ℓ : Bool × ℤ, Measurable (fun x => ENNReal.ofReal (wallBound π S rObs (cell g k) ℓ
    x)) :=
    fun ℓ => (CutTailAux.measurable_wallBound (S := S) (rObs := rObs) (z := cell g k)
      (hslopeM (gridRoad g n 0 ℓ))).ennreal_ofReal
  have hpt : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      (-(link π 0 0 k x)).toENNReal ≤ ENNReal.ofReal π.value *
        (ENNReal.ofReal (accessField π S rObs (cell g k) x) +
          (ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0) x) +
            ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca)) :=
              by
    filter_upwards [hacc, ae_tracks P F hPF p hp hMoment hAtom hμ g n π] with x hx ⟨ht0, ht1⟩
    refine (negPart_link_le π k x K hK hr ht0 ht1 hβ _ hx).trans ?_
    rw [ENNReal.ofReal_mul hβ.le]
    refine mul_le_mul' le_rfl ?_
    have e1 := ENNReal.ofReal_add_le
      (p := accessField π S rObs (cell g k) x + wallBound π S rObs (cell g k) (true, 0) x +
        wallBound π S rObs (cell g k) (true, 0 + 1) x) (q := Ca)
    have e2 := ENNReal.ofReal_add_le (p := accessField π S rObs (cell g k) x +
      wallBound π S rObs (cell g k) (true, 0) x) (q := wallBound π S rObs (cell g k) (true,
        0 + 1) x)
    have e3 := ENNReal.ofReal_add_le (p := accessField π S rObs (cell g k) x)
      (q := wallBound π S rObs (cell g k) (true, 0) x)
    exact (e1.trans (add_le_add (e2.trans (add_le_add e3 le_rfl)) le_rfl)).trans_eq (by ring)
  have hTm : Measurable (fun x => ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0) x) +
      ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca) :=
    ((hUm _).add (hUm _)).add measurable_const
  have hT : ∫⁻ x, (ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0) x) +
      ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca)
      ∂(worldLaw P π.U (Bool × ℤ)) ≤ ENNReal.ofReal (((S : ℝ) + 9) * C₃) +
        ENNReal.ofReal (((S : ℝ) + 9) * C₃) + ENNReal.ofReal Ca := by
    rw [lintegral_add_right _ measurable_const, lintegral_add_left (hUm _), lintegral_const,
      measure_univ, mul_one]
    exact add_le_add (add_le_add (hU _) (hU _)) le_rfl
  have hnn : 0 ≤ ((S : ℝ) + 9) * C₃ := mul_nonneg (by positivity) hC₃
  calc ∫⁻ x, (-(link π 0 0 k x)).toENNReal ∂(worldLaw P π.U (Bool × ℤ))
      ≤ ∫⁻ x, ENNReal.ofReal π.value *
        (ENNReal.ofReal (accessField π S rObs (cell g k) x) +
          (ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0) x) +
            ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca))
        ∂(worldLaw P π.U (Bool × ℤ)) := lintegral_mono_ae hpt
    _ = ENNReal.ofReal π.value * ∫⁻ x, (ENNReal.ofReal (accessField π S rObs (cell g k) x) +
          (ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0) x) +
            ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca))
        ∂(worldLaw P π.U (Bool × ℤ)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal π.value * (∫⁻ x, ENNReal.ofReal (accessField π S rObs (cell g k) x)
          ∂(worldLaw P π.U (Bool × ℤ)) + ∫⁻ x, (ENNReal.ofReal (wallBound π S rObs (cell g k)
            (true, 0) x) +
            ENNReal.ofReal (wallBound π S rObs (cell g k) (true, 0 + 1) x) + ENNReal.ofReal Ca)
          ∂(worldLaw P π.U (Bool × ℤ))) := by rw [lintegral_add_right _ hTm]
    _ ≤ ENNReal.ofReal π.value * (ENNReal.ofReal Cc + (ENNReal.ofReal (((S : ℝ) + 9) * C₃) +
          ENNReal.ofReal (((S : ℝ) + 9) * C₃) + ENNReal.ofReal Ca)) :=
        mul_le_mul' le_rfl (add_le_add hcol hT)
    _ = ENNReal.ofReal (π.value * (Cc + 2 * (((S : ℝ) + 9) * C₃) + Ca)) := by
        rw [ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_add (by linarith) hCa,
          ENNReal.ofReal_add hCc (by linarith), two_mul, ENNReal.ofReal_add hnn hnn]
        ring

end AhlbergHoffman.Strict.Improvement.LinkNegPartMeanAux
