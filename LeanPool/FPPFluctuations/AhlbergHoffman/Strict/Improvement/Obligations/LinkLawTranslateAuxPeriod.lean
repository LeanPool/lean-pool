/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxWorld

/-!
# Whole periods of a wall (helpers for `link_law_translate`)

Almost surely the walk of a copy translated by `r` whole periods is the walk of the copy reindexed,
with the nominal
clock shifted by `r` (`ae_corr_translate`): this is the covariance of the road, transferred to
worlds by `prepare_law`.
The centered conditional mean along a region is compatible with almost sure equalities of the
conditioned
variable (`ae_centeredCond_congr`, by Fubini on the merge of two independent worlds), so the marked
gauge of the
translated copy is almost surely the marked gauge of the copy at the shifted level
(`ae_markedGauge_period`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

open AhlbergHoffman.Strict.Improvement.AnchorMeansAux
  AhlbergHoffman.Strict.Improvement.MarkedGaugeMeanAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- Almost surely, the walk of a copy translated by `r` whole periods is the reindexed walk of the
copy.
-/
theorem ae_corr_translate
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ (r : ℤ) (w : ℤ × ℤ),
      toPlane w = (n : ℝ) • ((r : ℝ) • copyDirection g c) →
        ∃ k : ℤ, Corr (copyWalk π c x) (copyWalk π (c.translate w) x) k r 0 := by
  let := worldMeasurableSpace π.U Λ
  let := π.U.sampleMeasurable
  have hmp := measurePreserving_preparedInput F hPF p hp hMoment hAtom hμ π c
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_covariance_copyRule π c)] with x hx r w hw
  obtain ⟨k, hv, hc⟩ := hx r w hw
  have h1 := copyWalk_translate_period π c w r hw x
  have h2 := copyWalk_eq π c x
  refine ⟨k, fun m => ?_, fun t => ?_⟩
  · rw [h1, h2]
    change (copyRule π c (preparedInput π c x)).val.1 (m + k) + c.shift =
      (copyRule π c ((preparedInput π c x).1 ∘ ⇑(Bridge.edgeShift w),
        (preparedInput π c x).2 ∘ ⇑(π.U.shift w))).val.1 m + (c.shift + w) + 0
    rw [hv m]
    abel
  · rw [h1, h2]
    exact hc t

/-- Equal variables almost surely have almost surely equal centered conditional means. -/
theorem ae_centeredCond_congr (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hPF : IsIIDWeights P F) (U : PrivateField)
    (I : Set Plane) (G₁ G₂ : World U Λ → ℝ)
    (h : letI := worldMeasurableSpace U Λ; ∀ᵐ y ∂(worldLaw P U Λ), G₁ y = G₂ y) :
    letI := worldMeasurableSpace U Λ
    ∀ᵐ x ∂(worldLaw P U Λ), centeredCond P I G₁ x = centeredCond P I G₂ x := by
  let := worldMeasurableSpace U Λ
  have : IsProbabilityMeasure (worldLaw P U Λ) := by
    let := U.sampleMeasurable
    let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
    unfold worldLaw
    infer_instance
  have hmp := mergeWorld_measurePreserving_core P F hPF U (Λ := Λ) I
  have h1 := Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae h)
  filter_upwards [h1] with x hx
  unfold centeredCond condMean
  rw [integral_congr_ae hx, integral_congr_ae h]

/-- The conditioning window of the copy translated by `r` whole periods at the level `m` is the
window of the copy at
the level `m + r`. -/
theorem gaugeWindow_translate_period (c : RoadCopy Λ) (r : ℤ) (w : ℤ × ℤ)
    (hw : toPlane w = (n : ℝ) • ((r : ℝ) • copyDirection g c)) (m : ℤ) :
    gaugeWindow g n (c.translate w) m = gaugeWindow g n c (m + r) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h1 : (1 / (n : ℝ)) • ((n : ℝ) • ((r : ℝ) • copyDirection g c)) = (r : ℝ) • copyDirection g c
  := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
  have key : copyNominal g n (c.translate w) m = copyNominal g n c (((m + r : ℤ) : ℝ)) := by
    change (1 / (n : ℝ)) • toPlane (c.shift + w) + (m : ℝ) • copyDirection g c =
      (1 / (n : ℝ)) • toPlane c.shift + (((m + r : ℤ) : ℝ)) • copyDirection g c
    rw [toPlane_add_lattice, hw, smul_add, h1]
    push_cast
    module
  unfold gaugeWindow
  rw [key]

/-- Almost surely, the marked gauge of the copy translated by `r` whole periods is the marked gauge
of the copy at the
shifted level. -/
theorem ae_markedGauge_period
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (hμ : IsShapeNorm P μ) (π : RoadPair P g n) (c : RoadCopy Λ) (r : ℤ) (w : ℤ × ℤ)
    (hw : toPlane w = (n : ℝ) • ((r : ℝ) • copyDirection g c)) :
    letI := worldMeasurableSpace π.U Λ
    ∀ᵐ x ∂(worldLaw P π.U Λ), ∀ m : ℤ,
      markedGauge π (c.translate w) x m = markedGauge π c x (m + r) := by
  let := worldMeasurableSpace π.U Λ
  have hcorr := ae_corr_translate F hPF p hp hMoment hAtom hμ π c
  have hfwd : ∀ᵐ y ∂(worldLaw P π.U Λ), ∀ m : ℤ,
      copyForward π (c.translate w) y m 100 = copyForward π c y (m + r) 100 := by
    filter_upwards [hcorr] with y hy m
    obtain ⟨k, hk⟩ := hy r w hw
    have hwc : WalkCorr π c (c.translate w) y y k r 0 := ⟨hk, by simp [Bridge.edgeShift_zero]⟩
    exact (copyForward_corr hwc m 100).symm
  refine ae_all_iff.2 fun m => ?_
  have hcc := ae_centeredCond_congr P F hPF π.U (gaugeWindow g n c (m + r))
    (fun y => copyForward π (c.translate w) y m 100) (fun y => copyForward π c y (m + r) 100)
    (by filter_upwards [hfwd] with y hy using hy m)
  filter_upwards [hcc] with x hx
  unfold markedGauge
  rw [gaugeWindow_translate_period c r w hw m]
  congr 1

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
