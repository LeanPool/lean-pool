/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PreliminaryAirySheetField
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianContinuumLimitSpatialStationarity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawReconstruction

/-! # Diagonal stationarity of preliminary Airy sheets -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace PathLaws.DL

/-- Translating both coordinates reanchors the rows of the continuous extension,
including the collapsed intervals, by `lastPassage_spatialTranslate` (DOV §8). -/
theorem preliminaryAirySheet_diagonalShift {n : ℕ} (f : RowProfiles n) (c : ℝ) :
    airySheet_diagonalShift c (preliminaryAirySheet f) =
      preliminaryAirySheet (fun i => reanchorPath
        (2 * c * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ))) (f i)) := by
  let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let h := 2 * c * (N : ℝ) ^ (-(1 / 3 : ℝ))
  -- Both physical endpoints acquire the same displacement.
  have hx (x : ℝ) : airySheetPhysicalStart N (x + c) = airySheetPhysicalStart N x + h := by
    dsimp [airySheetPhysicalStart, h]; ring
  have hy (y : ℝ) : rescaledMelonTime N (y + c) = rescaledMelonTime N y + h := by
    dsimp [rescaledMelonTime, h]; ring
  -- The maximum defining the continuous extension commutes with translation.
  have hi (x y : ℝ) : preliminarySheetInterval N (x + c, y + c) =
      spatialTranslateInterval h (preliminarySheetInterval N (x, y)) := by
    apply Subtype.ext
    simp only [preliminarySheetInterval, spatialTranslateInterval, hx, hy, Prod.mk.injEq,
      true_and]
    exact (max_add_add_right (airySheetPhysicalStart N x) (rescaledMelonTime N y) h)
  apply ContinuousMap.ext
  rintro ⟨x, y⟩
  change rescaledMelonScale N * (lastPassage f (preliminarySheetInterval N (x + c, y + c)) -
    2 * Real.sqrt (N : ℝ) - 2 * ((y + c) - (x + c)) * rescaledMelonScale N) =
    rescaledMelonScale N * (lastPassage (fun i => reanchorPath h (f i))
      (preliminarySheetInterval N (x, y)) - 2 * Real.sqrt (N : ℝ) -
      2 * (y - x) * rescaledMelonScale N)
  -- Translate last passage and cancel the unchanged coordinate difference.
  rw [hi, lastPassage_spatialTranslate]
  congr 1; ring

/-- The full preliminary-sheet law is invariant under diagonal shifts, by
`brownianRows_reanchor_joint_law` and the continuous readout (DOV §8). -/
theorem preliminaryAirySheet_diagonal_stationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (n : ℕ) (c : ℝ) :
    (μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω))).map
      (airySheet_diagonalShift c) =
    μ.map (fun ω => preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)) := by
  let h := 2 * c * ((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℝ) ^ (-(1 / 3 : ℝ))
  let S := fun ω j => B j ω
  let R := fun ω j => reanchorPath h (B j ω)
  let F := fun W : ℤ → C(ℝ, ℝ) => preliminaryAirySheet (fun i : Fin (n + 1) => W (-(i.val : ℤ)))
  have hF : Measurable F := by
    apply continuous_preliminaryAirySheet.measurable.comp
    exact (continuous_pi fun i => continuous_apply (-(i.val : ℤ))).measurable
  have hS : AEMeasurable S μ := AEMeasurable.of_eval fun j =>
    (hB j).aemeasurable_and_zero_provider.1
  have hR : AEMeasurable R μ := AEMeasurable.of_eval fun j =>
    (continuous_reanchorPath_provider h).measurable.comp_aemeasurable
      ((hB j).aemeasurable_and_zero_provider.1)
  -- Apply the full-row joint law through the continuous sheet readout.
  have hl : μ.map (F ∘ R) = μ.map (F ∘ S) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hR,
      ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hS,
      brownianRows_reanchor_joint_law μ B hB hind h]
  change (μ.map (F ∘ S)).map (airySheet_diagonalShift c) = μ.map (F ∘ S)
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_airySheet_diagonalShift c).aemeasurable
    (hF.comp_aemeasurable hS)]
  change μ.map (fun ω => airySheet_diagonalShift c (F (S ω))) = μ.map (F ∘ S)
  have he : (fun ω => airySheet_diagonalShift c (F (S ω))) = F ∘ R := by
    funext ω
    exact preliminaryAirySheet_diagonalShift _ c
  rw [he, hl]

/-- Every weak subsequential limit of these same preliminary-sheet laws has
DOV Definition 8.1(i), by continuous precomposition and uniqueness of limits. -/
theorem preliminaryAirySheet_limit_diagonal_stationary {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ j, IsTwoSidedBrownianReal (B j) μ) (hind : iIndepFun B μ)
    (Q : ℕ → ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (hQ : ∀ n, (Q n).toMeasure = μ.map (fun ω =>
      preliminaryAirySheet (fun i : Fin (n + 1) => B (-(i.val : ℤ)) ω)))
    (P : ProbabilityMeasure C(ℝ × ℝ, ℝ)) (φ : ℕ → ℕ)
    (hlim : Tendsto (fun n => Q (φ n)) atTop (𝓝 P)) (c : ℝ) :
    P.toMeasure.map (airySheet_diagonalShift c) = P.toMeasure := by
  let U : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1 + c, p.2 + c), by fun_prop⟩
  have hcont : Continuous (airySheet_diagonalShift c) := by
    change Continuous (fun f : C(ℝ × ℝ, ℝ) => f.comp U)
    exact ContinuousMap.continuous_precomp U
  -- The continuous mapping theorem sends the same sequence to the shifted limit.
  have hs := (ProbabilityMeasure.continuous_map hcont).continuousAt.tendsto.comp hlim
  -- The finite laws are fixed by the shift, so uniqueness identifies the limits.
  have he (n : ℕ) : (Q n).map (airySheet_diagonalShift c) = Q n := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, hQ n]
    exact preliminaryAirySheet_diagonal_stationary μ B hB hind n c
  have hs' : Tendsto (fun n => Q (φ n)) atTop (𝓝 (P.map (airySheet_diagonalShift c))) := by
    simpa only [Function.comp_def, he] using hs
  have hid := tendsto_nhds_unique hs' hlim
  exact congrArg ProbabilityMeasure.toMeasure hid

end PathLaws.DL
