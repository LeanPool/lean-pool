/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.One.Grid
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! The walk lower test on one interval (pl:3555–3559, 3580, 3589). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- Failure probability for the walk lower test with an error linear in the test level. -/
theorem one_measure_interval_linear (P : Measure (Config 1)) (μ : PtNorm 1) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C) :
    ∃ M D : ℝ, 0 < M ∧ 0 < D ∧ ∀ t : ℝ,
      (∀ r : ℝ, 1 ≤ r → ∀ A b : ℝ, ∀ v : ℝ, 1 ≤ v →
        P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            A ≤ x.1 ∧ (x.1 : ℝ) ≤ A + r ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ r
              t ∧
            reducedCost μ t (deriv (slopeCost μ) t) ω π <
              c * |lineOffset t 0 (y - x)| / scaleR μ r t +
              c * (max (-((y - x).1 : ℝ)) 0 / r) * scaleR μ r t -
              C * (v + max ((y - x).1 : ℝ) 0 / r) * scaleR μ r t} ≤
          ENNReal.ofReal (C * Real.exp (-(c * v)))) →
      ∀ A H L h z : ℝ, 2 ≤ L → 1 ≤ z →
        P {ω | ¬ ∀ (l α : ℝ), L ≤ l → A ≤ α → α + l ≤ A + H →
          ∀ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
            (∀ v ∈ π.support, α ≤ (v.1 : ℝ) ∧ (v.1 : ℝ) ≤ α + l) →
              c * |lineOffset t 0 (y - x)| / scaleR μ l t -
                D * (z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)) * scaleR μ l t ≤
                reducedCost μ t (deriv (slopeCost μ) t) ω π} ≤ ENNReal.ofReal (M * Real.exp (-z))
                  := by
  obtain ⟨M, hM, hgrid⟩ := one_measure_grid P hC
  let B := max 1 (1 / c)
  have hB : 1 ≤ B := le_max_left ..
  have hcB : 1 ≤ c * B := by rw [mul_comm]; exact (div_le_iff₀ hc).mp (le_max_right ..)
  let D := C * (8 * B + 2)
  refine ⟨M, D, hM, by dsimp [D]; positivity, ?_⟩
  intro t hamp A H L h z hL hz
  let E (j : ℕ × ℕ × ℤ) : Set (Config 1) :=
    let r := oneScale H j.1
    let a := oneWindowStart A H j.1 j.2.1
    let b := h + j.2.2 * scaleW μ r t
    {ω | 1 ≤ r ∧ ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
      a ≤ x.1 ∧ (x.1 : ℝ) ≤ a + r ∧ b ≤ lineOffset t 0 x ∧ lineOffset t 0 x ≤ b + scaleW μ r t ∧
      reducedCost μ t (deriv (slopeCost μ) t) ω π <
        c * |lineOffset t 0 (y - x)| / scaleR μ r t +
        c * (max (-((y - x).1 : ℝ)) 0 / r) * scaleR μ r t -
        C * (B * oneGridLevel z j.1 j.2.1 j.2.2 + max ((y - x).1 : ℝ) 0 / r) * scaleR μ r t}
  have htail (j : ℕ × ℕ × ℤ) :
      P (E j) ≤ ENNReal.ofReal (C * Real.exp (-oneGridLevel z j.1 j.2.1 j.2.2)) := by
    by_cases hr : 1 ≤ oneScale H j.1
    · have hGrid := one_gridLevel_ge_one hz j.1 j.2.1 j.2.2
      have hv := one_le_mul_of_one_le_of_one_le hB hGrid
      refine (measure_mono (s := E j) (fun _ hw => hw.2)).trans ((hamp _ hr _ _ _ hv).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
      have hh := mul_le_mul_of_nonneg_right hcB (zero_le_one.trans hGrid)
      rw [mul_assoc, one_mul] at hh
      linarith only [hh]
    · have hEmpty : E j = ∅ := by ext ω; exact iff_false_intro fun hh => hr hh.1
      rw [hEmpty, measure_empty]
      exact zero_le
  refine (measure_mono (t := ⋃ j, E j) ?_).trans (hgrid z E htail)
  intro ω hω
  by_contra hgood
  apply hω
  intro l α hLl hAα hαH x y π hsupport
  have hl : 0 < l := by linarith only [hL, hLl]
  have hlH : l ≤ H := by linarith only [hAα, hαH]
  obtain ⟨m, hrlo, hrhi, hm⟩ := one_exists_dyadic_scale hl hlH
  let r := oneScale H m
  have hr : 1 ≤ r := by change l / 2 ≤ r at hrlo; linarith only [hL, hLl, hrlo]
  have hr₀ := zero_lt_one.trans_le hr
  have hxr := hsupport x π.start_mem_support
  have hyr := hsupport y π.end_mem_support
  obtain ⟨q, hqx, hxq, hq⟩ := one_exists_time_cell m hl hrlo (hAα.trans hxr.1)
    (hxr.2.trans hαH)
  have hW := scaleW_pos μ hr₀ t
  have hWl := scaleW_pos μ hl t
  obtain ⟨i, hi, hi', hiabs⟩ := one_exists_transverse_cell (Y := lineOffset t h x) hW
  have hline : lineOffset t 0 x = lineOffset t h x + h := by unfold lineOffset; ring
  have hqb : h + (i : ℝ) * scaleW μ r t ≤ lineOffset t 0 x := by rw [hline]; linarith only [hi]
  have hqb' : lineOffset t 0 x ≤ h + (i : ℝ) * scaleW μ r t + scaleW μ r t := by
    rw [add_mul, one_mul] at hi'
    rw [hline]
    linarith only [hi']
  have hno : ω ∉ E (m, q, i) := fun hh => hgood (mem_iUnion.mpr ⟨_, hh⟩)
  have hlocal :
      c * |lineOffset t 0 (y - x)| / scaleR μ r t +
        c * (max (-((y - x).1 : ℝ)) 0 / r) * scaleR μ r t -
        C * (B * oneGridLevel z m q i + max ((y - x).1 : ℝ) 0 / r) * scaleR μ r t ≤
          reducedCost μ t (deriv (slopeCost μ) t) ω π := by
    apply le_of_not_gt
    exact fun hh => hno ⟨hr, x, y, π, hqx, hxq, hqb, hqb', hh⟩
  have hQ := (Provider.scaleR_spec μ hr₀ t).1
  have hQl := (Provider.scaleR_spec μ hl t).1
  have hQrle := scaleR_mono μ hr₀ hrhi t
  have hl2 : l ≤ 2 * r := by change l / 2 ≤ r at hrlo; linarith only [hrlo]
  have hcomp := one_compare_scales μ t hr₀ hrhi hl2 hQ hQl (scaleR_le_sqrt_mul μ hr₀ hrhi t)
  have hHcomp := one_profileH_le μ t h r l x y hW hWl hcomp
  have hHi : 2 + |(i : ℝ)| ≤ 3 * profileH μ t h l x y := by
    have hh : |lineOffset t h x| / scaleW μ r t + 2 ≤ profileH μ t h r x y := by
      unfold profileH
      rw [add_div]
      linarith only [div_nonneg (abs_nonneg (lineOffset t h y)) hW.le]
    linarith only [hiabs, hh, hHcomp, one_profileH_ge_two μ t h l x y]
  let base := z + Real.log (2 + H / l) + Real.log (profileH μ t h l x y)
  have hbase := one_error_base_ge_one μ t h H l z x y hz hl hlH
  have hlev := one_gridLevel_le_error_base μ t h H l z x y m q i hz hl hlH hm hq hHi
  have hdisp : ((y - x).1 : ℝ) ≤ l := by
    simp only [Prod.fst_sub, Int.cast_sub]
    linarith only [hyr.2, hxr.1]
  have hposdisp : max ((y - x).1 : ℝ) 0 / r ≤ 2 :=
    (div_le_iff₀ hr₀).mpr (max_le (hdisp.trans hl2) (by positivity))
  have hErr : C * (B * oneGridLevel z m q i + max ((y - x).1 : ℝ) 0 / r) * scaleR μ r t ≤
      D * base * scaleR μ l t := by
    have hh := mul_le_mul_of_nonneg_left hlev (zero_le_one.trans hB)
    have h₀ : C * (B * oneGridLevel z m q i + max ((y - x).1 : ℝ) 0 / r) ≤ D * base := by
      dsimp [D, base] at *
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hh hposdisp) hC.le,
        mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2 * C by positivity)]
    exact mul_le_mul h₀ hQrle hQ.le (by positivity)
  have hmain := div_le_div_of_nonneg_left (show 0 ≤ c * |lineOffset t 0 (y - x)| by positivity)
    hQ hQrle
  have hback : 0 ≤ c * (max (-((y - x).1 : ℝ)) 0 / r) * scaleR μ r t :=
    mul_nonneg (mul_nonneg hc.le (div_nonneg (le_max_right ..) hr₀.le)) hQ.le
  exact (by linarith only [hmain, hErr, hback] : _ ≤ _).trans hlocal

end FPPCurvature
