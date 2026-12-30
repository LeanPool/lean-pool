/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Presentation
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Transfer
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.ContinuumLandscapeGlobalParabolicBound
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetOnePointTail

/-! # Shape theorem and one-point tails of the directed landscape

* Dauvergne–Ortmann–Virág (arXiv:1812.00309v7), Corollary 10.7; Dauvergne–Zhang
  (arXiv:2412.13032v3), Proposition 2.5 (shape theorem): there is a random constant `R ≥ 0` with
  `P[R > m] ≤ c e^{-δ m^{3/2}}` such that for all `u = (x, s; y, t) ∈ R⁴↑`,
  `|L(u) + (x - y)²/(t - s)| ≤ R (t - s)^{1/3} log^{4/3}(2(‖u‖₂ + 2)/(t - s)) log^{2/3}(‖u‖₂ + 2)`
  (`landscape_shape_theorem`).
* One-point tails (DOV Theorem 2.3 / Lemma 9.1 rescaled through clause I):
  `P[|L(x, s; y, t) + (x - y)²/(t - s)| > m (t - s)^{1/3}] ≤ C e^{-a m^{3/2}}`
  (`landscape_one_point_tail`). -/

public section

open Filter MeasureTheory ProbabilityTheory

namespace KPZIdentification.LandscapeFacts

open PathLaws.DL PathLaws.DL.Draft

/-- DOV Corollary 10.7 / DZ Proposition 2.5, the shape theorem for any directed-landscape law. -/
theorem landscape_shape_theorem {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
      ∃ R : C(DirectedLandscapeDomain, ℝ) → ℝ, Measurable R ∧ (∀ g, 0 ≤ R g) ∧
        (∀ m : ℝ, 0 < m → P.toMeasure.real {g | m < R g} ≤
          c * Real.exp (-δ * m ^ ((3 : ℝ) / 2))) ∧
        ∀ᵐ g ∂P.toMeasure, ∀ p : DirectedLandscapeDomain,
          |g p + (p.val 0 - p.val 1) ^ 2 / (p.val 3 - p.val 2)| ≤
            R g * (p.val 3 - p.val 2) ^ ((1 : ℝ) / 3) *
              (Real.log (2 * (2 + Real.sqrt (∑ j, (p.val j) ^ 2)) / (p.val 3 - p.val 2))) ^
                ((4 : ℝ) / 3) *
              (Real.log (2 + Real.sqrt (∑ j, (p.val j) ^ 2))) ^ ((2 : ℝ) / 3) := by
  obtain ⟨A, a, hA, ha, hbox⟩ := landscape_box_bound hP
  obtain ⟨c, δ, hc, hδ, hglobal⟩ := continuum_landscape_global_parabolic_bound A a hA ha
  obtain ⟨R, hR, hR0, hRtail, hRbound⟩ := hglobal P.toMeasure (fun g => g) hbox
  exact ⟨c, δ, hc, hδ, R, hR, hR0, hRtail, hRbound⟩

/-- One-point tails of any directed-landscape law, uniform over all points:
`P[|L(x, s; y, t) + (x - y)²/(t - s)| > m (t - s)^{1/3}] ≤ C e^{-a m^{3/2}}`. -/
theorem landscape_one_point_tail {P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)}
    (hP : IsDirectedLandscapeLaw P) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (x y s t : ℝ) (h : s < t) (m : ℝ), 0 < m →
      P.toMeasure.real {g | m * (t - s) ^ ((1 : ℝ) / 3) <
        |g (continuumMetricPoint x y s t h) + (x - y) ^ 2 / (t - s)|} ≤
        C * Real.exp (-a * m ^ ((3 : ℝ) / 2)) := by
  obtain ⟨σ, L, _, _, hL, _, hσL, _, hlaw, _⟩ := exists_dyadicPresentation hP
  obtain ⟨C, a, hC, ha, htail⟩ := airySheet_actual_scaled_one_point_tail L hL σ hσL
  refine ⟨C, a, hC, ha, fun x y s t h m hm => ?_⟩
  have hset : MeasurableSet {q : C(ℝ × ℝ, ℝ) | m * (t - s) ^ ((1 : ℝ) / 3) <
      |q (x, y) + (x - y) ^ 2 / (t - s)|} :=
    measurableSet_lt measurable_const
      (((ContinuousMap.measurable_eval (x, y)).add measurable_const).abs)
  have hpre : {g : C(DirectedLandscapeDomain, ℝ) | m * (t - s) ^ ((1 : ℝ) / 3) <
      |g (continuumMetricPoint x y s t h) + (x - y) ^ 2 / (t - s)|} =
      continuumLandscapeSlab s t h ⁻¹' {q | m * (t - s) ^ ((1 : ℝ) / 3) <
        |q (x, y) + (x - y) ^ 2 / (t - s)|} := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_continuumLandscapeSlab s t h) hset,
    hlaw.1 s t h, ← measureReal_def]
  exact htail (t - s) (sub_pos.mpr h) x y m hm

end KPZIdentification.LandscapeFacts

end
