/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetLawReconstruction
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.StationaryCurveTwoSidedAverage

/-! # Airy sheet uniqueness from top row -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PathLaws.DL

/-- The detrended zero row of a continuous sheet, as in DOV `P:uniq-sheet`. -/
noncomputable def airySheet_detrendedZeroRow (f : C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun z => f (0, z) + z^2, by fun_prop⟩

private theorem measurable_detrendedZeroRow : Measurable airySheet_detrendedZeroRow := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact (ContinuousMap.measurable_eval (0, z)).add measurable_const

private theorem pullback_symmetric_average
    (μ : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (row : ProbabilityMeasure C(ℝ, ℝ))
    (hrow : (μ : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow = row.toMeasure)
    (htime0 : Integrable (fun f : C(ℝ, ℝ) => f 0) row.toMeasure)
    (hinter : ∀ (f : C(ℝ, ℝ)) (a b : ℝ), IntervalIntegrable f volume a b)
    (havg : ∀ᵐ f ∂row.toMeasure, Tendsto
      (fun n : ℕ => (2 * (((n + 1 : ℕ) : ℝ)))⁻¹ *
        ∫ t in -(((n + 1 : ℕ) : ℝ))..(((n + 1 : ℕ) : ℝ)), f t)
      atTop (𝓝 (∫ f : C(ℝ, ℝ), f 0 ∂row.toMeasure))) :
      Integrable (fun f : C(ℝ, ℝ) => f 0) row.toMeasure ∧
      ∀ᵐ f ∂(μ : Measure C(ℝ × ℝ, ℝ)),
      (∀ k : ℕ, IntervalIntegrable (fun z : ℝ => f (0, z) + z ^ 2)
        volume (-((k : ℝ) + 1)) ((k : ℝ) + 1)) ∧ Tendsto (fun k : ℕ =>
      (2 * ((k : ℝ) + 1))⁻¹ *
        (∫ z in (-((k : ℝ) + 1))..((k : ℝ) + 1),
          (f (0, z) + z ^ 2))) atTop (𝓝 (∫ f : C(ℝ, ℝ), f 0 ∂row.toMeasure)) := by
  -- Pull the common curve event back under the measurable zero-row map.
  have havg' : ∀ᵐ f ∂((μ : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow), Tendsto
      (fun n : ℕ => (2 * (((n + 1 : ℕ) : ℝ)))⁻¹ *
        ∫ t in -(((n + 1 : ℕ) : ℝ))..(((n + 1 : ℕ) : ℝ)), f t)
      atTop (𝓝 (∫ f : C(ℝ, ℝ), f 0 ∂row.toMeasure)) := by
    rw [hrow]
    exact havg
  have hp := ae_of_ae_map measurable_detrendedZeroRow.aemeasurable havg'
  -- The provider's interval certificate applies to the actual detrended row.
  refine ⟨htime0, ?_⟩
  filter_upwards [hp] with f hf
  refine ⟨fun k => hinter (airySheet_detrendedZeroRow f) _ _, ?_⟩
  -- The natural radius casts agree with the reconstruction normalization.
  simpa only [airySheet_detrendedZeroRow, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_one] using hf

/-- DOV `P:uniq-sheet`: the common detrended zero-row law is stationary under
every real time shift and has a finite absolute first moment at zero. Together
with ergodicity of `curveTimeShift 1` and `curveTimeShift (-1)`, these inputs give
the common signed Birkhoff mean by `stationary_curve_symmetric_average`.
Pulling its almost-sure event back from the
common detrended zero-row law, diagonal stationarity and the joint positive
rational-row difference law determine the continuous sheet law via
`airySheet_law_eq_of_rational_differences`. -/
theorem airySheet_law_eq_of_common_ergodic_top_row
    (μ ν : ProbabilityMeasure C(ℝ × ℝ, ℝ))
    (row : ProbabilityMeasure C(ℝ, ℝ))
    (hrowμ : (μ : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow = row.toMeasure)
    (hrowν : (ν : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow = row.toMeasure)
    (hstat : ∀ t : ℝ, MeasurePreserving (ErgodicTheory.curveTimeShift t) row.toMeasure
      row.toMeasure)
    (hfwd : Ergodic (ErgodicTheory.curveTimeShift 1) row.toMeasure)
    (hbwd : Ergodic (ErgodicTheory.curveTimeShift (-1)) row.toMeasure)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) row.toMeasure)
    (hstationaryμ : ∀ s : ℝ, (μ : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift s) = μ)
    (hstationaryν : ∀ s : ℝ, (ν : Measure C(ℝ × ℝ, ℝ)).map (airySheet_diagonalShift s) = ν)
    (hdifferences : (μ : Measure C(ℝ × ℝ, ℝ)).map
        (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
          f (p.1, p.2.1) - f (p.1, p.2.2)) =
      (ν : Measure C(ℝ × ℝ, ℝ)).map
        (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
          f (p.1, p.2.1) - f (p.1, p.2.2))) : μ = ν := by
  -- Both sheets inherit the same symmetric Birkhoff average from the row law.
  have ⟨htime, hinter, hlim⟩ := ErgodicTheory.stationary_curve_symmetric_average
    row.toMeasure hstat hfwd hbwd h0
  have hmeanμ := pullback_symmetric_average μ row hrowμ (htime 0) hinter hlim
  have hmeanν := pullback_symmetric_average ν row hrowν (htime 0) hinter hlim
  -- The rational differences and diagonal stationarity reconstruct the sheet law.
  exact airySheet_law_eq_of_rational_differences μ ν
    (∫ f : C(ℝ, ℝ), f 0 ∂row.toMeasure)
    hstationaryμ hstationaryν hmeanμ.2 hmeanν.2 hdifferences

end PathLaws.DL
