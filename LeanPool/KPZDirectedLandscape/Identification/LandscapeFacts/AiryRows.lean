/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.AirySheetInputs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetUniquenessFromCouplings
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.StationaryCurveTwoSidedAverage
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Transfer
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetIdentification
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryActualTopRowLaw

/-! # Rows and columns of the directed landscape are rescaled Airy₂ processes

Dauvergne–Zhang (arXiv:2412.13032v3), after Lemma 2.6: "if we fix three of the coordinates of `L`
and vary only one of the spatial coordinates `x` or `y` we end up with a rescaling of the
parabolic Airy₂ process `A(x) := L(0, 0; x, 1)`". The parabolic Airy₂ process is the top line of
the parabolic Airy line ensemble (`IsParabolicAiryLineEnsembleLaw`, DOV Definition 2.1 / Theorem
2.2), to which every Airy sheet is coupled with `S(0, ·) = 𝔏₁` (DOV Definition 8.1 (ii)).

For `P` with `IsDirectedLandscapeLaw P`, any parabolic Airy line-ensemble law `Lens`, `s < t` and
`d = t - s`:

* row: `(L(x, s; y, t))_y =d (d^{1/3} A((y - x) d^{-2/3}))_y` (`map_landscapeRow`);
* column: `(L(x, s; y, t))_x =d (d^{1/3} A((y - x) d^{-2/3}))_x` (`map_landscapeColumn`);
* `A(z) + z²` is stationary (`parabolicAiry_detrended_stationary`, from
  `airy_actualTopRow_stationary_ergodic`, DOV citing Prähofer–Spohn). -/

public section

open Filter MeasureTheory ProbabilityTheory
open PathLaws.BrownianBridgeGibbs
open scoped Topology

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- The row `y ↦ L(x, s; y, t)` of a landscape field. -/
@[expose] def landscapeRow (x s t : ℝ) (h : s < t) (g : C(DirectedLandscapeDomain, ℝ)) :
    C(ℝ, ℝ) :=
  g.comp ⟨fun y => continuumMetricPoint x y s t h, by
    unfold continuumMetricPoint
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_const
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const⟩

/-- The column `x ↦ L(x, s; y, t)` of a landscape field. -/
@[expose] def landscapeColumn (y s t : ℝ) (h : s < t) (g : C(DirectedLandscapeDomain, ℝ)) :
    C(ℝ, ℝ) :=
  g.comp ⟨fun x => continuumMetricPoint x y s t h, by
    unfold continuumMetricPoint
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const⟩

/-- The row rescaling of a curve: `y ↦ d^{1/3} A((y - x) d^{-2/3})`. -/
@[expose] noncomputable def airyRowRescale (d x : ℝ) (A : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun y => d ^ ((1 : ℝ) / 3) * A ((y - x) * d ^ (-(2 : ℝ) / 3)), by fun_prop⟩

/-- The column rescaling of a curve: `x ↦ d^{1/3} A((y - x) d^{-2/3})`. -/
@[expose] noncomputable def airyColumnRescale (d y : ℝ) (A : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun x => d ^ ((1 : ℝ) / 3) * A ((y - x) * d ^ (-(2 : ℝ) / 3)), by fun_prop⟩

/-- The row readout is measurable. -/
theorem measurable_landscapeRow (x s t : ℝ) (h : s < t) : Measurable (landscapeRow x s t h) :=
  (ContinuousMap.continuous_precomp _).measurable

/-- The column readout is measurable. -/
theorem measurable_landscapeColumn (y s t : ℝ) (h : s < t) :
    Measurable (landscapeColumn y s t h) :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem measurable_airyRowRescale (d x : ℝ) : Measurable (airyRowRescale d x) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    measurable_const.mul (ContinuousMap.measurable_eval _)

private theorem measurable_airyColumnRescale (d y : ℝ) : Measurable (airyColumnRescale d y) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    measurable_const.mul (ContinuousMap.measurable_eval _)

/-- The zero row `y ↦ S(0, y)` of a sheet. -/
private def sheetZeroRow (S : C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) :=
  S.comp ⟨fun y => (0, y), by fun_prop⟩

private theorem measurable_sheetZeroRow : Measurable sheetZeroRow :=
  (ContinuousMap.continuous_precomp _).measurable

private theorem measurable_topLine : Measurable (fun F : LineEnsemble => F 0) :=
  measurable_pi_apply 0

/-- The zero row of a coupled Airy sheet has the law of the top line (DOV Definition 8.1 (ii)). -/
private theorem map_sheetZeroRow {Lens : ProbabilityMeasure LineEnsemble}
    {σ : ProbabilityMeasure C(ℝ × ℝ, ℝ)} (hσ : IsAirySheetLaw Lens σ) :
    σ.toMeasure.map sheetZeroRow = Lens.toMeasure.map (fun F => F 0) := by
  obtain ⟨_, π, hfst, hsnd, hae⟩ := hσ
  have hσπ : σ.toMeasure = π.toMeasure.map Prod.snd := by
    rw [← hsnd, ProbabilityMeasure.toMeasure_map]
  have hLπ : Lens.toMeasure = π.toMeasure.map Prod.fst := by
    rw [← hfst, ProbabilityMeasure.toMeasure_map]
  rw [hσπ, hLπ, Measure.map_map measurable_sheetZeroRow measurable_snd,
    Measure.map_map measurable_topLine measurable_fst]
  apply Measure.map_congr
  filter_upwards [hae] with w hw
  ext y
  exact hw.1 y

/-- The line-ensemble law in `IsAirySheetLaw` may be taken to be any parabolic Airy law. -/
private theorem isAirySheetLaw_of_isDirectedLandscapeLaw
    {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)} (hP : IsDirectedLandscapeLaw P)
    {Lens : ProbabilityMeasure LineEnsemble} (hLens : IsParabolicAiryLineEnsembleLaw Lens) :
    ∃ σ : ProbabilityMeasure C(ℝ × ℝ, ℝ), IsAirySheet σ ∧ IsAirySheetLaw Lens σ ∧
      IsContinuumLandscapeLaw σ P := by
  obtain ⟨σ, hσ, hlaw⟩ := hP
  exact ⟨σ, hσ, (isAirySheet_iff_actual Lens
    (tendsto_padded_of_isParabolicAiryLineEnsembleLaw hLens) σ).1 hσ, hlaw⟩

/-- Rows of the directed landscape are rescaled parabolic Airy₂ processes:
`(L(x, s; y, t))_y =d (d^{1/3} A((y - x) d^{-2/3}))_y` with `d = t - s` and `A` the top line of
the parabolic Airy line ensemble. -/
theorem map_landscapeRow {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) {Lens : ProbabilityMeasure LineEnsemble}
    (hLens : IsParabolicAiryLineEnsembleLaw Lens) (x s t : ℝ) (h : s < t) :
    P.toMeasure.map (landscapeRow x s t h) =
      Lens.toMeasure.map (fun F => airyRowRescale (t - s) x (F 0)) := by
  obtain ⟨σ, hσ, hσL, hlaw⟩ := isAirySheetLaw_of_isDirectedLandscapeLaw hP hLens
  let d := t - s
  have hd : 0 < d := sub_pos.mpr h
  let k := d ^ (-(2 : ℝ) / 3)
  let rowOf : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun S => S.comp ⟨fun y => (x, y), by fun_prop⟩
  have hrowOf : Measurable rowOf := (ContinuousMap.continuous_precomp _).measurable
  have hrow : landscapeRow x s t h = rowOf ∘ continuumLandscapeSlab s t h := rfl
  -- Write the row of the scaled sheet as a rescaled zero row of a diagonally shifted sheet.
  have hfac : rowOf ∘ continuumLandscapeScaleSheet d hd =
      airyRowRescale d x ∘ sheetZeroRow ∘ airySheetDiagonalShift (x * k) := by
    funext S
    ext y
    change d ^ ((1 : ℝ) / 3) * S (x * k, y * k) =
      d ^ ((1 : ℝ) / 3) * S (0 + x * k, (y - x) * k + x * k)
    rw [zero_add, show (y - x) * k + x * k = y * k by ring]
  rw [hrow, ← Measure.map_map hrowOf (measurable_continuumLandscapeSlab s t h), hlaw.1,
    Measure.map_map hrowOf (measurable_continuumLandscapeScaleSheet d hd), hfac,
    ← Measure.map_map (measurable_airyRowRescale d x)
      (measurable_sheetZeroRow.comp (measurable_airySheet_diagonalShift _)),
    ← Measure.map_map measurable_sheetZeroRow (measurable_airySheet_diagonalShift _),
    isAirySheet_diagonalShift hσ, map_sheetZeroRow hσL,
    Measure.map_map (measurable_airyRowRescale d x) measurable_topLine]
  rfl

/-- Columns of the directed landscape are rescaled parabolic Airy₂ processes:
`(L(x, s; y, t))_x =d (d^{1/3} A((y - x) d^{-2/3}))_x` with `d = t - s` and `A` the top line of
the parabolic Airy line ensemble. -/
theorem map_landscapeColumn {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) {Lens : ProbabilityMeasure LineEnsemble}
    (hLens : IsParabolicAiryLineEnsembleLaw Lens) (y s t : ℝ) (h : s < t) :
    P.toMeasure.map (landscapeColumn y s t h) =
      Lens.toMeasure.map (fun F => airyColumnRescale (t - s) y (F 0)) := by
  obtain ⟨σ, hσ, hσL, hlaw⟩ := isAirySheetLaw_of_isDirectedLandscapeLaw hP hLens
  let d := t - s
  have hd : 0 < d := sub_pos.mpr h
  let k := d ^ (-(2 : ℝ) / 3)
  let colOf : C(ℝ × ℝ, ℝ) → C(ℝ, ℝ) := fun S => S.comp ⟨fun x => (x, y), by fun_prop⟩
  have hcolOf : Measurable colOf := (ContinuousMap.continuous_precomp _).measurable
  have hcol : landscapeColumn y s t h = colOf ∘ continuumLandscapeSlab s t h := rfl
  have hscale := measurable_continuumLandscapeScaleSheet d hd
  have hrefl := continuous_airySheetReflection.measurable
  -- After a reflection, the column is a rescaled zero row of a diagonally shifted sheet.
  have hfac : (colOf ∘ continuumLandscapeScaleSheet d hd) ∘ airySheetReflection =
      airyColumnRescale d y ∘ sheetZeroRow ∘ airySheetDiagonalShift (-(y * k)) := by
    funext S
    ext x
    change d ^ ((1 : ℝ) / 3) * S (-(y * k), -(x * k)) =
      d ^ ((1 : ℝ) / 3) * S (0 + -(y * k), (y - x) * k + -(y * k))
    rw [zero_add, show (y - x) * k + -(y * k) = -(x * k) by ring]
  rw [hcol, ← Measure.map_map hcolOf (measurable_continuumLandscapeSlab s t h), hlaw.1,
    Measure.map_map hcolOf hscale, ← isAirySheet_reflection hσ,
    Measure.map_map (hcolOf.comp hscale) hrefl, hfac,
    ← Measure.map_map (measurable_airyColumnRescale d y)
      (measurable_sheetZeroRow.comp (measurable_airySheet_diagonalShift _)),
    ← Measure.map_map measurable_sheetZeroRow (measurable_airySheet_diagonalShift _),
    isAirySheet_diagonalShift hσ, map_sheetZeroRow hσL,
    Measure.map_map (measurable_airyColumnRescale d y) measurable_topLine]
  rfl

/-- The detrended parabolic Airy₂ process `A(z) + z²` (the top line of a parabolic Airy line
ensemble plus `z²`) is stationary under every real shift `c`. -/
theorem parabolicAiry_detrended_stationary {Lens : ProbabilityMeasure LineEnsemble}
    (hLens : IsParabolicAiryLineEnsembleLaw Lens) (c : ℝ) :
    (Lens.toMeasure.map airySheetActualTopRow).map (ErgodicTheory.curveTimeShift c) =
      Lens.toMeasure.map airySheetActualTopRow :=
  ((airy_actualTopRow_stationary_ergodic _ (fun _ => ProbabilityMeasure.toMeasure_map _) Lens
    (tendsto_padded_of_isParabolicAiryLineEnsembleLaw hLens)).1 c).map_eq

end KPZIdentification.LandscapeFacts

end
