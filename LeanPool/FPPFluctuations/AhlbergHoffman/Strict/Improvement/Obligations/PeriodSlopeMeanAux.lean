/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeIncrement
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PeriodMeanNonneg

/-! # Bounds for one period's defect and gauge error. -/
@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
attribute [local instance] AhlbergHoffman.Strict.Improvement.worldMeasurableSpace
namespace AhlbergHoffman.Strict.Improvement.PeriodSlopeMeanAux
variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Occurrence defect between cut `i` and the next cut of the same road. -/
noncomputable def defect (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) (x : World π.U Λ) : ℝ :=
  occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i) (copyCut π c x (i + 1 : ℤ))

theorem nominal_step (c : RoadCopy Λ) (i : ℤ) :
    ‖abCoord g (copyNominal g n c (i + 1 : ℤ) - copyNominal g n c i)‖ ≤ 1 := by
  have he : copyNominal g n c (i + 1 : ℤ) - copyNominal g n c i = copyDirection g c := by
    simp only [copyNominal, Int.cast_add, Int.cast_one, add_smul, one_smul]
    abel
  rw [he]
  cases hb : c.isB <;>
    simp [copyDirection, hb, CommonPointExistsAux.coord_A, CommonPointExistsAux.coord_B,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]

theorem defect_bound
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F)
    (p : ℝ) (hp : 1 < p) (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) (hμ : IsShapeNorm P μ)
    (π : RoadPair P g n) (c : RoadCopy Λ) (i : ℤ) :
    ∫⁻ x, ENNReal.ofReal |defect π c i x| ∂(worldLaw P π.U Λ) ≤
      ENNReal.ofReal (π.value - 1) := by
  have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
  have hnn : ∀ᵐ x ∂(worldLaw P π.U Λ), 0 ≤ defect π c i x := by
    have hh := (SameRoadIncrementFarAux.measurePreserving_world_fst P π.U
      Λ).quasiMeasurePreserving.ae hpath
    filter_upwards [hh] with x hx
    exact (hx (copyWalk π c x) i (i + 1) (copyCut π c x i) (copyCut π c x (i + 1 : ℤ)) le_rfl
      (SameRoadIncrementFarAux.copyCut_mono π c x (by push_cast; linarith)) le_rfl).1
  have hm := coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π c i (i + 1) (by omega)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (defect π c i x) ∂(worldLaw P π.U Λ) := by
      apply lintegral_congr_ae
      filter_upwards [hnn] with x hx
      rw [abs_of_nonneg hx]
    _ ≤ ∫⁻ x, ⨆ (a : ℝ) (b : ℝ)
        (_ : copyCut π c x i ≤ a ∧ a ≤ b ∧ b ≤ copyCut π c x (i + 1 : ℤ)),
        ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) a b)
        ∂(worldLaw P π.U Λ) := by
      apply lintegral_mono
      intro x
      refine le_iSup₂_of_le (copyCut π c x i) (copyCut π c x (i + 1 : ℤ)) ?_
      exact le_iSup_of_le ⟨le_rfl, SameRoadIncrementFarAux.copyCut_mono π c x
        (by push_cast; linarith), le_rfl⟩ le_rfl
    _ ≤ ENNReal.ofReal (((i + 1 - i : ℤ) : ℝ) * (π.value - 1)) := hm
    _ = _ := by simp only [add_sub_cancel_left, Int.cast_one, one_mul]

end AhlbergHoffman.Strict.Improvement.PeriodSlopeMeanAux
