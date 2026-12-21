/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetDifferenceCoupling
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetUniquenessFromTopRow

/-! # Airy sheet uniqueness from couplings -/

@[expose] public section

open MeasureTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace PathLaws.DL

/-- The actual parabolically detrended top line, from DOV `D:airy-sheet` (ii).
Its stationarity and ergodicity inputs are those cited in DOV `P:uniq-sheet`,
Prähofer–Spohn (5.15). -/
noncomputable def airySheet_actualTopRow (L : LineEnsemble) : C(ℝ, ℝ) :=
  ⟨fun z => L 0 z + z ^ 2, by fun_prop⟩

/-- Measurability of the detrended top curve gives its pushforward law in
the Lean proof of DOV `P:uniq-sheet`. -/
theorem measurable_airySheet_actualTopRow : Measurable airySheet_actualTopRow := by
  -- Each evaluation is a measurable ensemble coordinate plus a constant.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact ((ContinuousMap.measurable_eval z).comp (show Measurable (fun L : LineEnsemble => L 0) from
    measurable_pi_apply 0)).add measurable_const

private theorem measurable_airySheet_detrendedZeroRow' :
    Measurable airySheet_detrendedZeroRow := by
  -- Evaluation of a continuous sheet is measurable.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact (ContinuousMap.measurable_eval (0, z)).add measurable_const

/-- DOV `P:uniq-sheet`: two couplings of the same Airy line law satisfying
`D:airy-sheet` (ii), zero-row identification, and `D:airy-sheet` (i) have the
same actual sheet marginal. DOV cites Prähofer–Spohn (5.15) for stationarity
and unit-shift ergodicity of the detrended top line. Birkhoff also uses
the explicit first-moment premise, supplied for the Airy law by the tails
in DOV `T:TW-airy` via `continuousCurve_time_zero_integrable_of_abs_tail`. -/
theorem airySheet_law_eq_of_couplings
    (μ ν : ProbabilityMeasure (LineEnsemble × C(ℝ × ℝ, ℝ)))
    (hline : (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.fst =
      (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.fst)
    (hzeroμ : ∀ᵐ w ∂(μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
      ∀ z : ℝ, w.2 (0, z) = w.1 0 z)
    (hzeroν : ∀ᵐ w ∂(ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
      ∀ z : ℝ, w.2 (0, z) = w.1 0 z)
    (hiiμ : ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ,
      ∀ᵐ w ∂(μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
        ∀ᶠ n : ℕ in Filter.atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) n w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1))
    (hiiν : ∀ p : {x : ℚ // 0 < x} × ℚ × ℚ,
      ∀ᵐ w ∂(ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))),
        ∀ᶠ n : ℕ in Filter.atTop,
          airySheetOffsetDifference p.1 p.2.1 p.2.2 (by exact_mod_cast p.1.property) n w.1 =
            w.2 (p.1, p.2.2) - w.2 (p.1, p.2.1))
    (hstationaryμ : ∀ s : ℝ,
      ((μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd).map
      (airySheet_diagonalShift s) =
        ((μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd))
    (hstationaryν : ∀ s : ℝ,
      ((ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd).map
        (airySheet_diagonalShift s) =
          ((ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd))
    (row : ProbabilityMeasure C(ℝ, ℝ))
    (hrow : row.toMeasure = ((μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.fst).map
      airySheet_actualTopRow)
    (hstat : ∀ t : ℝ, MeasurePreserving (ErgodicTheory.curveTimeShift t) row.toMeasure
      row.toMeasure)
    (hfwd : Ergodic (ErgodicTheory.curveTimeShift 1) row.toMeasure)
    (hbwd : Ergodic (ErgodicTheory.curveTimeShift (-1)) row.toMeasure)
    (h0 : Integrable (fun f : C(ℝ, ℝ) => |f 0|) row.toMeasure) :
    ((μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd).toProbabilityMeasure =
      ((ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd).toProbabilityMeasure := by
  classical
  let μs : ProbabilityMeasure C(ℝ × ℝ, ℝ) := μ.map Prod.snd
  let νs : ProbabilityMeasure C(ℝ × ℝ, ℝ) := ν.map Prod.snd
  -- The zero-row identification transfers the common line law to the sheet row.
  have hrowμ : (μs : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow = row.toMeasure := by
    rw [show (μs : Measure C(ℝ × ℝ, ℝ)) =
      (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd from rfl]
    rw [Measure.map_map measurable_airySheet_detrendedZeroRow' measurable_snd]
    rw [hrow, Measure.map_map measurable_airySheet_actualTopRow measurable_fst]
    apply Measure.map_congr
    filter_upwards [hzeroμ] with w hw
    ext z
    change w.2 (0, z) + z ^ 2 = w.1 0 z + z ^ 2
    rw [hw z]
  -- Use the same line law for the second coupling.
  have hrowν : (νs : Measure C(ℝ × ℝ, ℝ)).map airySheet_detrendedZeroRow = row.toMeasure := by
    rw [show (νs : Measure C(ℝ × ℝ, ℝ)) =
      (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))).map Prod.snd from rfl]
    rw [Measure.map_map measurable_airySheet_detrendedZeroRow' measurable_snd]
    rw [hrow, hline, Measure.map_map measurable_airySheet_actualTopRow measurable_fst]
    apply Measure.map_congr
    filter_upwards [hzeroν] with w hw
    ext z
    change w.2 (0, z) + z ^ 2 = w.1 0 z + z ^ 2
    rw [hw z]
  -- Transfer the joint rational difference law through the sheet projections.
  have hd : (μs : Measure C(ℝ × ℝ, ℝ)).map
      (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) => f (p.1, p.2.1) - f (p.1, p.2.2)) =
      (νs : Measure C(ℝ × ℝ, ℝ)).map
      (fun f (p : {x : ℚ // 0 < x} × ℚ × ℚ) => f (p.1, p.2.1) - f (p.1, p.2.2)) := by
    -- Coordinate evaluations make the entire difference array measurable.
    have hm : Measurable (fun f : C(ℝ × ℝ, ℝ) =>
        fun (p : {x : ℚ // 0 < x} × ℚ × ℚ) =>
          f (p.1, p.2.1) - f (p.1, p.2.2)) := by
      apply Measurable.of_eval
      intro p
      exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    change Measure.map _ (Measure.map Prod.snd (μ : Measure (LineEnsemble × C(ℝ × ℝ, ℝ)))) =
      Measure.map _ (Measure.map Prod.snd (ν : Measure (LineEnsemble × C(ℝ × ℝ, ℝ))))
    rw [Measure.map_map hm measurable_snd, Measure.map_map hm measurable_snd]
    exact airySheet_difference_law_of_couplings μ ν hline hiiμ hiiν
  -- Reconstruct the sheet laws from stationarity, ergodicity, and differences.
  have heq := airySheet_law_eq_of_common_ergodic_top_row μs νs row hrowμ hrowν
    hstat hfwd hbwd h0 hstationaryμ hstationaryν hd
  exact heq

end PathLaws.DL
