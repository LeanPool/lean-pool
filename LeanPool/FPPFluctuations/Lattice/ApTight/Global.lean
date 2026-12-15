/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Kernel
import LeanPool.FPPFluctuations.Lattice.ApCells.Extend
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.Classical.Passage
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.ScTightLoc.Bounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Lower comparisons for the aperture kernel (aperture.tex, lines 505–526). -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem apTight_shape_mul (c : ApertureChart) (μ : PtNorm 1) {r : ℝ} (hr : 0 < r)
    (y : ℝ) :
    c.shape μ (c.secant μ) (r, y) = r * c.shape μ (c.secant μ) (1, y / r) := by
  have hmul : r * (y / r) = y := mul_div_cancel₀ _ hr.ne'
  unfold ApertureChart.shape
  simp only [mul_one]
  rw [← mul_div_assoc, mul_sub]
  have hpt : r • pt2 c.length (c.slope * c.length + c.width μ * (y / r)) =
      pt2 (c.length * r) (c.slope * c.length * r + c.width μ * y) := by
    rw [apGeom_pt2_smul]
    congr 1
    · ring
    · linear_combination c.width μ * hmul
  have he := map_smul_eq_mul μ.1 r (pt2 c.length (c.slope * c.length + c.width μ * (y / r)))
  rw [hpt, Real.norm_eq_abs, abs_of_pos hr] at he
  rw [he, show r * (c.length * slopeCost μ c.slope + c.secant μ * c.width μ * (y / r)) =
      c.length * r * slopeCost μ c.slope + c.secant μ * c.width μ * y by
    linear_combination (c.secant μ * c.width μ) * hmul]

/-- The normalized supporting chord controls any positive-length reduced shape. -/
theorem apertureChart_abs_transverse_sub_le_shape (c : ApertureChart) (μ : PtNorm 1)
    {r : ℝ} (hr : 0 < r) (y : ℝ) :
    |y| - 2 * r ≤ c.shape μ (c.secant μ) (r, y) := by
  obtain ⟨_, _, _, hs, hl, _⟩ := apertureChart_shape_bounds μ c
  rw [apTight_shape_mul c μ hr]
  have h : |y / r| - 2 ≤ c.shape μ (c.secant μ) (1, y / r) := by
    by_cases h : |y / r| ≤ 1
    · linarith only [h, (abs_le.mp (hs _ h)).1]
    · linarith only [hl _ (le_of_not_ge h)]
  have hh := mul_le_mul_of_nonneg_left h hr.le
  rw [mul_sub, abs_div, abs_of_pos hr, mul_div_cancel₀ _ hr.ne', mul_comm r 2] at hh
  exact hh

/-- A real threshold controls the deficit exactly when it controls every chord. -/
theorem ApertureChart.kernelDeficit_le_iff (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) (g : ℝ) (ω : Config 1) {L : ℝ} (hL : 0 ≤ L) :
    c.kernelDeficit μ N g ω ≤ (L : EReal) ↔
      ∀ i j : ℤ, g * |(c.coords μ (vtx N j)).2 - (c.coords μ (vtx 0 i)).2| -
          (|(c.coords μ (vtx 0 i)).2| + |(c.coords μ (vtx N j)).2|) / 4 - L ≤
        c.reduced μ (c.secant μ) (vtx 0 i) (vtx N j)
          (stripTime 0 N ω (vtx 0 i) (vtx N j)).toReal := by
  rw [ApertureChart.kernelDeficit, max_le_iff, and_iff_right (EReal.coe_nonneg.mpr hL), iSup_le_iff]
  simp only [iSup_le_iff, c.stripKernel_eq_coe_reduced μ hN, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact forall_congr' fun i => forall_congr' fun j => sub_le_comm

/-- The deficit is measurable on a strip whose two faces are joined. -/
theorem ApertureChart.measurable_kernelDeficit (c : ApertureChart) (μ : PtNorm 1) {N : ℤ}
    (hN : 2 ≤ N) (g : ℝ) :
    Measurable (c.kernelDeficit μ N g) := by
  unfold ApertureChart.kernelDeficit
  refine measurable_const.max (Measurable.iSup fun i => Measurable.iSup fun j => ?_)
  simp only [c.stripKernel_eq_coe_reduced μ hN, ← EReal.coe_sub]
  apply measurable_coe_real_ereal.comp
  apply Measurable.const_sub
  unfold ApertureChart.reduced
  exact ((ENNReal.measurable_toReal.comp (measurable_stripTime 0 N _ _)).sub_const _).div_const _

private theorem apTight_round_error {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    |y - θ * (round (y / θ) : ℝ)| ≤ θ / 2 := by
  have hh := mul_le_mul_of_nonneg_left (abs_sub_round (y / θ)) hθ.le
  have he : |θ * (y / θ - ↑(round (y / θ)))| =
      θ * |y / θ - ↑(round (y / θ))| := by rw [abs_mul, abs_of_pos hθ]
  rwa [← he, mul_sub, mul_div_cancel₀ _ hθ.ne', mul_one_div] at hh

private theorem apTight_anchor_error (c : ApertureChart) (μ : PtNorm 1) (z : ℝ × ℝ) :
    |((c.anchor μ z).1 : ℝ) - c.length * z.1| ≤ 1 / 2 ∧
    |(vtxY (c.anchor μ z) : ℝ) - (c.slope * c.length * z.1 + c.width μ * z.2)| ≤ 1 / 2 := by
  exact ⟨(abs_sub_comm _ _).trans_le (abs_sub_round _),
    (abs_sub_comm _ _).trans_le (abs_sub_round _)⟩

private theorem apTight_extended_geometry (c : ApertureChart) (μ : PtNorm 1)
    {H θ : ℝ} (_hH : 0 ≤ H) (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4)
    (hn : 32 ≤ c.length) (hw : 1 ≤ c.width μ) (hwn : c.width μ ≤ c.length)
    (ht : |c.slope| ≤ 3 / 2)
    {x y : Vertex 1} {z z' : ℝ × ℝ}
    (hx : x ∈ c.cell μ z θ) (hy : y ∈ c.cell μ z' θ)
    (hxy : x.1 ≤ y.1) (hx₀ : 0 ≤ x.1) (hyH : (y.1 : ℝ) ≤ H * c.length)
    (hnear : |(vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1)| ≤ c.length / 8) :
    let x₀ := c.anchor μ (z.1 - 1, z.2)
    let x₁ := c.anchor μ (z'.1 + 1, z'.2)
    let d := c.coords μ x₁ - c.coords μ x₀
    x₀.1 < x₁.1 ∧ |(vtxY x₁ : ℝ) - vtxY x₀| ≤ 2 * ((x₁.1 : ℝ) - x₀.1) ∧
      1 ≤ d.1 ∧ d.1 ≤ H + 4 ∧ |d.2 - (z'.2 - z.2)| ≤ 3 := by
  let x₀ := c.anchor μ (z.1 - 1, z.2)
  let x₁ := c.anchor μ (z'.1 + 1, z'.2)
  let d := c.coords μ x₁ - c.coords μ x₀
  let n := c.length
  let w := c.width μ
  let t := c.slope
  let a := (x₁.1 : ℝ) - x₀.1
  let b := (vtxY x₁ : ℝ) - vtxY x₀
  let R := z'.1 - z.1 + 2
  let Y := z'.2 - z.2
  let X := (c.coords μ y).2 - (c.coords μ x).2
  have hn₀ : 0 < n := c.length_pos
  have hw₀ : 0 < w := c.width_pos μ
  have haz : |a - n * R| ≤ 1 := by
    obtain ⟨h₀, _⟩ := apTight_anchor_error c μ (z.1 - 1, z.2)
    obtain ⟨h₁, _⟩ := apTight_anchor_error c μ (z'.1 + 1, z'.2)
    have hh := abs_sub ((x₁.1 : ℝ) - n * (z'.1 + 1)) ((x₀.1 : ℝ) - n * (z.1 - 1))
    have he : a - n * R = ((x₁.1 : ℝ) - n * (z'.1 + 1)) -
        ((x₀.1 : ℝ) - n * (z.1 - 1)) := by dsimp [a, R]; ring
    rw [he]
    exact hh.trans (by linarith only [h₀, h₁])
  have hbz : |b - (t * n * R + w * Y)| ≤ 1 := by
    obtain ⟨_, h₀⟩ := apTight_anchor_error c μ (z.1 - 1, z.2)
    obtain ⟨_, h₁⟩ := apTight_anchor_error c μ (z'.1 + 1, z'.2)
    have hh := abs_sub ((vtxY x₁ : ℝ) - (t * n * (z'.1 + 1) + w * z'.2))
      ((vtxY x₀ : ℝ) - (t * n * (z.1 - 1) + w * z.2))
    have he : b - (t * n * R + w * Y) =
        ((vtxY x₁ : ℝ) - (t * n * (z'.1 + 1) + w * z'.2)) -
        ((vtxY x₀ : ℝ) - (t * n * (z.1 - 1) + w * z.2)) := by dsimp [b, R, Y]; ring
    rw [he]
    exact hh.trans (by linarith only [h₀, h₁])
  have hscale : |(c.coords μ y).1 - (c.coords μ x).1 - (z'.1 - z.1)| ≤ θ := by
    change |(c.coords μ x).1 - z.1| ≤ θ / 2 ∧ |(c.coords μ x).2 - z.2| ≤ θ / 2 at hx
    change |(c.coords μ y).1 - z'.1| ≤ θ / 2 ∧ |(c.coords μ y).2 - z'.2| ≤ θ / 2 at hy
    rw [show (c.coords μ y).1 - (c.coords μ x).1 - (z'.1 - z.1) =
      ((c.coords μ y).1 - z'.1) - ((c.coords μ x).1 - z.1) by ring]
    exact (abs_sub _ _).trans (by linarith only [hx.1, hy.1])
  have hX : |X - Y| ≤ θ := by
    change |(c.coords μ x).1 - z.1| ≤ θ / 2 ∧ |(c.coords μ x).2 - z.2| ≤ θ / 2 at hx
    change |(c.coords μ y).1 - z'.1| ≤ θ / 2 ∧ |(c.coords μ y).2 - z'.2| ≤ θ / 2 at hy
    rw [show X - Y = ((c.coords μ y).2 - z'.2) - ((c.coords μ x).2 - z.2) by dsimp [X, Y]; ring]
    exact (abs_sub _ _).trans (by linarith only [hx.2, hy.2])
  have hdiff : 0 ≤ (c.coords μ y).1 - (c.coords μ x).1 ∧
      (c.coords μ y).1 - (c.coords μ x).1 ≤ H := by
    change 0 ≤ (y.1 : ℝ) / n - (x.1 : ℝ) / n ∧ _
    have hxyR : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast hxy
    have hxR : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hx₀
    have hh := (div_le_iff₀ hn₀).mpr (show (y.1 : ℝ) ≤ H * n from hyH)
    exact ⟨sub_nonneg.mpr (div_le_div_of_nonneg_right hxyR hn₀.le),
      by change (y.1 : ℝ) / n - (x.1 : ℝ) / n ≤ H
         linarith only [hh, div_nonneg hxR hn₀.le]⟩
  have hR : 7 / 4 ≤ R ∧ R ≤ H + 9 / 4 := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp hscale
    dsimp only [R]
    constructor <;> linarith only [h₁, h₂, hdiff.1, hdiff.2, hθ₁]
  have ha : n ≤ a ∧ a ≤ (H + 4) * n := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp haz
    have hh₁ := mul_le_mul_of_nonneg_left hR.1 hn₀.le
    have hh₂ := mul_le_mul_of_nonneg_left hR.2 hn₀.le
    change 32 ≤ n at hn
    constructor <;> nlinarith only [h₁, h₂, hh₁, hh₂, hn]
  have hres : |b - t * a - w * Y| ≤ 5 / 2 := by
    rw [show b - t * a - w * Y = (b - (t * n * R + w * Y)) - t * (a - n * R) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have hm := mul_le_mul ht haz (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    linarith only [hbz, hm]
  have hwX : w * |X| ≤ n / 8 := by
    have he : w * X = (vtxY y : ℝ) - vtxY x - t * ((y.1 : ℝ) - x.1) := by
      change w * ((((vtxY y : ℝ) - t * y.1) / w) - (((vtxY x : ℝ) - t * x.1) / w)) = _
      rw [mul_sub, mul_div_cancel₀ _ hw₀.ne', mul_div_cancel₀ _ hw₀.ne']
      ring
    rwa [← abs_of_pos hw₀, ← abs_mul, he]
  have hwY : w * |Y| ≤ 3 * n / 8 := by
    have hYX : |Y| ≤ |X| + θ := by
      have hh := abs_add_le X (Y - X)
      rw [add_sub_cancel, abs_sub_comm Y X] at hh
      linarith only [hh, hX]
    have hmul := mul_le_mul_of_nonneg_left hYX hw₀.le
    have hsmall := mul_le_mul hwn hθ₁ hθ.le hn₀.le
    rw [mul_add] at hmul
    linarith only [hmul, hwX, hsmall]
  have hab : |b| ≤ 2 * a := by
    have h₁ := abs_add_le (b - t * a - w * Y) (t * a + w * Y)
    rw [show b - t * a - w * Y + (t * a + w * Y) = b by ring] at h₁
    have h₂ := abs_add_le (t * a) (w * Y)
    rw [abs_mul t a, abs_mul w Y, abs_of_pos hw₀, abs_of_nonneg (hn₀.le.trans ha.1)] at h₂
    have hh := mul_le_mul_of_nonneg_right ht (hn₀.le.trans ha.1)
    change 32 ≤ n at hn
    linarith only [h₁, h₂, hh, hwY, hres, ha.1, hn]
  refine ⟨?_, hab, ?_, ?_, ?_⟩
  · have hap : (x₀.1 : ℝ) < x₁.1 := sub_pos.mp (hn₀.trans_le ha.1)
    exact_mod_cast hap
  · change 1 ≤ (x₁.1 : ℝ) / n - (x₀.1 : ℝ) / n
    rw [← sub_div]
    exact (le_div_iff₀ hn₀).mpr (by simpa only [one_mul] using ha.1)
  · change (x₁.1 : ℝ) / n - (x₀.1 : ℝ) / n ≤ H + 4
    rw [← sub_div]
    exact (div_le_iff₀ hn₀).mpr ha.2
  · have he : d.2 - Y = (b - t * a - w * Y) / w := by
      change (((vtxY x₁ : ℝ) - t * x₁.1) / w - ((vtxY x₀ : ℝ) - t * x₀.1) / w) - Y = _
      rw [← sub_div]
      dsimp only [a, b]
      field_simp
      ring
    rw [he, abs_div, abs_of_pos hw₀]
    apply (div_le_iff₀ hw₀).mpr
    change 1 ≤ w at hw
    linarith only [hres, hw]

private theorem apTight_pair_factor_bound {H r y s : ℝ} (hH : 1 ≤ H)
    (hr : 1 ≤ r) (hrH : r ≤ H) (hs : 1 ≤ s) (hy : |y| ≤ 4 * s) :
    1 + aperturePairFactor r y ≤ (1 + 2 * H ^ 2 + 4 * H) * s ^ (3 / 5 : ℝ) := by
  have hp {α : ℝ} (hα : α ≤ 1) : r ^ α ≤ H := calc
    _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr hα
    _ = r := Real.rpow_one _
    _ ≤ _ := hrH
  have hn : r ^ (-(1 : ℝ) / 15) ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hr (show -(1 : ℝ) / 15 ≤ 0 by norm_num)
  have hy' : |y| ^ (3 / 5 : ℝ) ≤ 4 * s ^ (3 / 5 : ℝ) := calc
    _ ≤ (4 * s) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hy (by norm_num)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (zero_le_one.trans hs)]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (zero_le_one.trans hs) _)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by norm_num : (3 / 5 : ℝ) ≤ 1)
  have h₁ : r ^ (1 / 3 : ℝ) * max 1 (r ^ (1 / 4 : ℝ)) ≤ H ^ 2 := by
    rw [sq]
    exact mul_le_mul (hp (by norm_num)) (max_le hH (hp (by norm_num)))
      (le_max_left _ _ |>.trans' zero_le_one) (zero_le_one.trans hH)
  have h₂ : (r ^ (8 / 15 : ℝ) + r ^ (-(1 : ℝ) / 15) * |y| ^ (3 / 5 : ℝ)) *
      max 1 (r ^ (7 / 40 : ℝ)) ≤ (H + 4 * s ^ (3 / 5 : ℝ)) * H := by
    refine mul_le_mul (add_le_add (hp (by norm_num)) ?_) (max_le hH (hp (by norm_num)))
      (zero_le_one.trans (le_max_left _ _)) (by positivity)
    exact (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (abs_nonneg _) _)).trans
      (by simpa only [one_mul] using hy')
  have hs₁ : 1 ≤ s ^ (3 / 5 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hs₁ (show 0 ≤ 1 + 2 * H ^ 2 by positivity)
  unfold aperturePairFactor
  nlinarith only [h₁, h₂, hmul]

private theorem apTight_tail_budget {L : ℝ} (hL : 0 ≤ L) (i j : ℤ) :
    let s := 1 + L + |(i : ℝ)| + |(j : ℝ)|
    Real.exp (-(s ^ (1 / 5 : ℝ))) ≤
      (Nat.factorial 30 : ℝ) / (1 + L) ^ 2 *
        ((1 / (1 + |(i : ℝ)|) ^ (2 : ℝ)) * (1 / (1 + |(j : ℝ)|) ^ (2 : ℝ))) := by
  let s := 1 + L + |(i : ℝ)| + |(j : ℝ)|
  let v := s ^ (1 / 5 : ℝ)
  have hs : 1 ≤ s := by dsimp [s]; linarith only [hL, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
  have hv : 0 ≤ v := Real.rpow_nonneg (zero_le_one.trans hs) _
  have hx : v ^ 30 = s ^ 6 := by
    dsimp only [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans hs),
      show (1 / 5 : ℝ) * (30 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  have hfactor := Real.pow_div_factorial_le_exp v hv 30
  rw [hx] at hfactor
  have hfac : 0 < (Nat.factorial 30 : ℝ) := by exact_mod_cast Nat.factorial_pos 30
  have hh : Real.exp (-v) ≤ (Nat.factorial 30 : ℝ) / s ^ 6 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < s ^ 6),
      one_mul]
    simpa only [mul_comm] using (div_le_iff₀ hfac).mp hfactor
  refine hh.trans ?_
  rw [Real.rpow_two, Real.rpow_two]
  have hprod : (1 + L) ^ 2 * (1 + |(i : ℝ)|) ^ 2 * (1 + |(j : ℝ)|) ^ 2 ≤ s ^ 6 := by
    calc
      _ ≤ s ^ 2 * s ^ 2 * s ^ 2 := by
        gcongr <;> dsimp only [s] <;> linarith only [hL, abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
      _ = _ := by ring
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, mul_one]
  exact div_le_div_of_nonneg_left hfac.le (by positivity) (by rwa [← mul_assoc])

private theorem apTight_error_budget {A η : ℝ} (_hA : 0 < A) (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : ℝ, R ≤ s → A * s ^ (4 / 5 : ℝ) ≤ η * s := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_ge_atTop (A / η))
  refine ⟨max 1 R, le_max_left _ _, fun s hs => ?_⟩
  have hs₀ : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs)
  have hh := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ hη).mp (hR s ((le_max_right _ _).trans hs))) (Real.rpow_nonneg hs₀.le (4 / 5))
  rw [mul_comm _ η, mul_assoc, ← Real.rpow_add hs₀, show (1 / 5 : ℝ) + 4 / 5 = 1 by norm_num,
    Real.rpow_one] at hh
  exact hh

/-- The event that a forward free chord in the slab violates the linear lower comparison. -/
@[expose] def ApertureChart.lowChordEvent (c : ApertureChart) (μ : PtNorm 1) (H L : ℝ)
    (test : Vertex 1 → Vertex 1 → Prop) : Set (Config 1) :=
  {ω | ∃ x y : Vertex 1, 0 ≤ x.1 ∧ x.1 ≤ y.1 ∧ (y.1 : ℝ) ≤ H * c.length ∧ test x y ∧
    c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) <
      |(c.coords μ y).2 - (c.coords μ x).2| -
        (|(c.coords μ x).2| + |(c.coords μ y).2|) / 4 - L}

private theorem apTight_near_error {θ C H : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1 / 4)
    (hC : 0 < C) (hH : 0 ≤ H) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ L' : ℝ, R ≤ L' → ∀ i j : ℤ, ∀ {r y X Y x : ℝ},
      1 ≤ r → r ≤ H + 4 → |y - θ * ((j : ℝ) - i)| ≤ 3 →
      |X - θ * (i : ℝ)| ≤ θ / 2 → |Y - θ * (j : ℝ)| ≤ θ / 2 → 1 ≤ x →
      let s := 1 + L' + |(i : ℝ)| + |(j : ℝ)|
      let v := s ^ (1 / 5 : ℝ)
      2 * (H + 4) + 3 + θ + C * (θ + apertureCellTail (v / x) *
          (1 + aperturePairFactor r y)) ≤ L' + (|X| + |Y|) / 4 := by
  let M := H + 4
  let A := 2 * M + 3 + θ + C * (θ + (1 + 2 * M ^ 2 + 4 * M))
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hH]
  have hA : 0 < A := by dsimp [A, M]; positivity
  obtain ⟨R, hR, hbudget⟩ := apTight_error_budget hA (show 0 < θ / 8 by positivity)
  refine ⟨R, hR, ?_⟩
  intro L' hLR i j r y X Y x hr hrr hy hX hY hx s v
  have hL' := hR.trans hLR
  have hs : 1 ≤ s := by dsimp only [s]; linarith only [hL', abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
  have hs₀ := zero_lt_one.trans_le hs
  have hs₄ : 1 ≤ s ^ (4 / 5 : ℝ) := Real.one_le_rpow hs (by norm_num)
  have hv : 1 ≤ v := Real.one_le_rpow hs (by norm_num)
  have hvx₀ : 0 ≤ v / x := by positivity
  have hvx : v / x ≤ v := div_le_self (zero_le_one.trans hv) hx
  have hB : apertureCellTail (v / x) ≤ v := by
    refine max_le ?_ hvx
    apply (Real.rpow_le_rpow hvx₀ hvx (by norm_num)).trans
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hv (by norm_num : (7 / 10 : ℝ) ≤ 1)
  have hy' : |y| ≤ 4 * s := by
    have hh := abs_add_le (y - θ * ((j : ℝ) - i)) (θ * ((j : ℝ) - i))
    rw [sub_add_cancel, abs_mul, abs_of_pos hθ] at hh
    have hdiff := mul_le_mul_of_nonneg_left (abs_sub (j : ℝ) i) hθ.le
    have ht := mul_le_mul_of_nonneg_right hθ₁ (add_nonneg (abs_nonneg (i : ℝ)) (abs_nonneg (j : ℝ)))
    dsimp only [s]
    nlinarith only [hh, hy, hdiff, ht, hL', abs_nonneg (i : ℝ), abs_nonneg (j : ℝ)]
  have hpair := apTight_pair_factor_bound hM hr hrr hs hy'
  have hmul := mul_le_mul hB hpair
    (by unfold aperturePairFactor; positivity : 0 ≤ 1 + aperturePairFactor r y)
    (zero_le_one.trans hv)
  have he : v * ((1 + 2 * M ^ 2 + 4 * M) * s ^ (3 / 5 : ℝ)) =
      (1 + 2 * M ^ 2 + 4 * M) * s ^ (4 / 5 : ℝ) := by
    rw [mul_left_comm, show (v * s ^ (3 / 5 : ℝ)) = s ^ (4 / 5 : ℝ) by
      dsimp only [v]
      rw [← Real.rpow_add hs₀]
      norm_num]
  rw [he] at hmul
  have hh := mul_le_mul_of_nonneg_left hmul hC.le
  have hA' := hbudget s (by dsimp only [s]; linarith only [hLR, abs_nonneg (i : ℝ), abs_nonneg (j :
    ℝ)])
  have hbase := mul_le_mul_of_nonneg_left hs₄
    (show 0 ≤ 2 * M + 3 + θ + C * θ by dsimp [M]; positivity)
  have hXi : θ * |(i : ℝ)| ≤ |X| + θ / 2 := by
    have hh := (abs_sub_abs_le_abs_sub (θ * (i : ℝ)) X).trans
      ((abs_sub_comm _ _).trans_le hX)
    rw [abs_mul, abs_of_pos hθ] at hh
    linarith only [hh]
  have hYj : θ * |(j : ℝ)| ≤ |Y| + θ / 2 := by
    have hh := (abs_sub_abs_le_abs_sub (θ * (j : ℝ)) Y).trans
      ((abs_sub_comm _ _).trans_le hY)
    rw [abs_mul, abs_of_pos hθ] at hh
    linarith only [hh]
  have hLs : (θ / 8) * s ≤ L' + (|X| + |Y|) / 4 := by
    have hsmall := mul_le_mul_of_nonneg_right hθ₁ (show 0 ≤ 2 + L' by linarith only [hL'])
    dsimp only [s]
    nlinarith only [hXi, hYj, hsmall, hL', abs_nonneg X, abs_nonneg Y]
  change 2 * M + 3 + θ + C * (θ + apertureCellTail (v / x) * (1 + aperturePairFactor r y)) ≤ _
  dsimp only [A] at hA'
  nlinarith only [hh, hA', hbase, hLs]

private def apTightNear (c : ApertureChart) (x y : Vertex 1) : Prop :=
  |(vtxY y : ℝ) - vtxY x - c.slope * ((y.1 : ℝ) - x.1)| ≤ c.length / 8

private theorem apTight_near_of_bounds
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (H : ℝ) (hH : 0 ≤ H) :
    ∃ K R : ℝ, 0 ≤ K ∧ 1 ≤ R ∧ ∀ᶠ j in atTop, ∀ L : ℝ, R ≤ L →
      P ((S.chart hQ j).lowChordEvent μ H L (apTightNear (S.chart hQ j))) ≤
        ENNReal.ofReal (K / (1 + L) ^ 2) := by
  obtain ⟨C, θ₀, hC, hθ₀, hext⟩ :=
    exists_measure_aperture_extend_le F hexp hzero P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr
      hG
  let θ := min θ₀ (1 / 4)
  have hθ : 0 < θ := lt_min hθ₀ (by norm_num)
  have hθ₁ : θ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨R, hR, hbudget⟩ := apTight_near_error hθ hθ₁ hC hH
  let M := ⌈H / θ + 1⌉
  let I := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let p (i : ℤ) := 1 / (1 + |(i : ℝ)|) ^ (2 : ℝ)
  let q (ij : ℤ × ℤ) := p ij.1 * p ij.2
  have hp (i : ℤ) : 0 ≤ p i := by dsimp [p]; positivity
  have hq (ij : ℤ × ℤ) : 0 ≤ q ij := mul_nonneg (hp _) (hp _)
  have hps : Summable p := by
    have ht := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    have hnat (n : ℕ) : |(n : ℝ) + 1| = 1 + (n : ℝ) := by
      rw [abs_of_nonneg (by positivity), add_comm]
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa only [p, Int.cast_neg, abs_neg, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), hnat] using ht
  have hqs : Summable q := hps.mul_of_nonneg hps hp hp
  let K := (I.card : ℝ) * (C * (Nat.factorial 30 : ℝ)) * ∑' ij, q ij
  have hK : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg hq)
  refine ⟨K, R, hK, hR, ?_⟩
  let c := S.chart hQ
  obtain ⟨_, _, hs⟩ :=
    apertureRecord_sizes_of_bounds F hexp hzero P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, ht, _, hw, hu, _, _, _⟩ := hs S hQ
  have hn : Tendsto (fun j => (c j).length) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have hts : ∀ᶠ j in atTop, |(c j).slope| ≤ 3 / 2 := by
    filter_upwards [((ht.sub_const t₀).abs).eventually_le_const
      (show |t₀ - t₀| < 1 / 2 by simp)] with j hj
    have hh := abs_add_le ((c j).slope - t₀) t₀
    rw [sub_add_cancel] at hh
    linarith only [hh, hj, ht₀]
  filter_upwards [hext S hQ 1 θ one_pos le_rfl hθ (min_le_left _ _),
    hw.eventually_ge_atTop 1, hn.eventually_ge_atTop 32, hu.eventually_le_const zero_lt_one, hts]
    with j htail hwj hnj huj htj
  intro L hL
  let d := c j
  have hL₁ := hR.trans hL
  have hwn : d.width μ ≤ d.length := by
    unfold ApertureChart.width
    simpa only [mul_one] using mul_le_mul_of_nonneg_left huj d.length_pos.le
  let m (a : ℝ) := round (a / θ)
  let G (i : ℤ) := θ * (i : ℝ)
  let z (ki : ℤ) (i : ℤ) := (G ki, G i)
  have hm (a : ℝ) : |a - G (m a)| ≤ θ / 2 := apTight_round_error hθ a
  have hmem {a : ℝ} (ha : 0 ≤ a) (haH : a ≤ H) : m a ∈ Finset.Icc (-M) M := by
    have hb := abs_le.mp (hm a)
    have hMR : H / θ + 1 ≤ (M : ℝ) := Int.le_ceil _
    have hR : H + θ ≤ θ * (M : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hMR hθ.le
      rw [mul_add, mul_div_cancel₀ _ hθ.ne', mul_one] at hh
      exact hh
    apply Finset.mem_Icc.mpr
    have hlow : -(M : ℝ) ≤ (m a : ℝ) := by
      apply le_of_mul_le_mul_left _ hθ
      dsimp only [G] at hb
      linarith only [mul_neg θ (M : ℝ), ha, hb.1, hb.2, hR, hH, hθ]
    have hhigh : (m a : ℝ) ≤ (M : ℝ) := by
      apply le_of_mul_le_mul_left _ hθ
      dsimp only [G] at hb
      linarith only [haH, hb.1, hb.2, hR, hθ]
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩
  let A (kl ij : ℤ × ℤ) (x y : Vertex 1) :=
    0 ≤ x.1 ∧ x.1 ≤ y.1 ∧ (y.1 : ℝ) ≤ H * d.length ∧ apTightNear d x y ∧
      x ∈ d.cell μ (z kl.1 ij.1) θ ∧ y ∈ d.cell μ (z kl.2 ij.2) θ
  let E (kl ij : ℤ × ℤ) := {ω : Config 1 | ∃ x y : Vertex 1, A kl ij x y ∧
    d.reduced μ (d.secant μ) x y (passageTime ω x y : ℝ) <
      |(d.coords μ y).2 - (d.coords μ x).2| -
        (|(d.coords μ x).2| + |(d.coords μ y).2|) / 4 - L}
  have hE (kl : ℤ × ℤ) (_hkl : kl ∈ I) (ij : ℤ × ℤ) :
      P (E kl ij) ≤ ENNReal.ofReal ((C * (Nat.factorial 30 : ℝ) / (1 + L) ^ 2) * q ij) := by
    by_cases hwit : ∃ x y, A kl ij x y
    · obtain ⟨x, y, hx₀, hxy, hyH, hnear, hx, hy⟩ := hwit
      let z₀ := z kl.1 ij.1
      let z₁ := z kl.2 ij.2
      let x₀ := d.anchor μ (z₀.1 - 1, z₀.2)
      let x₁ := d.anchor μ (z₁.1 + 1, z₁.2)
      let e := d.coords μ x₁ - d.coords μ x₀
      let s := 1 + L + |(ij.1 : ℝ)| + |(ij.2 : ℝ)|
      let v := s ^ (1 / 5 : ℝ)
      have hs : 1 ≤ s := by
        dsimp only [s]
        linarith only [hL₁, abs_nonneg (ij.1 : ℝ), abs_nonneg (ij.2 : ℝ)]
      have hv : 1 ≤ v := Real.one_le_rpow hs (by norm_num)
      obtain ⟨ha, hb, he₁, he₂, hzd⟩ :=
        apTight_extended_geometry d μ hH hθ hθ₁ hnj hwj hwn htj hx hy hxy hx₀ hyH hnear
      have hzero : |d.secant μ - d.secant μ| * d.width μ ≤ d.Q := by
        simpa only [sub_self, abs_zero, zero_mul] using d.Q_pos.le
      have htest := htail z₀ z₁ v (d.secant μ) hv hzero ha hb
      simp only [mul_one, Real.one_rpow] at htest
      refine ((measure_mono ?_).trans htest).trans (ENNReal.ofReal_le_ofReal ?_)
      · rintro ω ⟨a, b, ⟨_, _, _, _, hxa, hyb⟩, hcost⟩
        refine ⟨a, hxa, b, hyb, hcost.trans_le ?_⟩
        have hzd' : |e.2 - θ * ((ij.2 : ℝ) - ij.1)| ≤ 3 := by
          change |e.2 - (G ij.2 - G ij.1)| ≤ 3 at hzd
          simpa only [G, mul_sub] using hzd
        have habs : |(d.coords μ b).2 - (d.coords μ a).2| ≤ |e.2| + 3 + θ := by
          have hh := abs_sub ((d.coords μ b).2 - z₁.2) ((d.coords μ a).2 - z₀.2)
          have hh' := abs_add_le e.2 (z₁.2 - z₀.2 - e.2)
          rw [add_sub_cancel, abs_sub_comm (z₁.2 - z₀.2) e.2] at hh'
          have hdiff := abs_add_le (z₁.2 - z₀.2) (((d.coords μ b).2 - z₁.2) - ((d.coords μ a).2 -
            z₀.2))
          rw [show z₁.2 - z₀.2 + (((d.coords μ b).2 - z₁.2) - ((d.coords μ a).2 - z₀.2)) =
            (d.coords μ b).2 - (d.coords μ a).2 by ring] at hdiff
          linarith only [hh, hh', hdiff, hzd, hxa.2, hyb.2]
        have hshape := apertureChart_abs_transverse_sub_le_shape d μ (zero_lt_one.trans_le he₁) e.2
        have herr := hbudget L hL ij.1 ij.2 he₁ he₂ hzd' hxa.2 hyb.2 (S.one_le_x j)
        change _ ≤ d.shape μ (d.secant μ) e - _
        linarith only [habs, hshape, he₂, herr]
      · have hb := mul_le_mul_of_nonneg_left (apTight_tail_budget (zero_le_one.trans hL₁) ij.1
        ij.2) hC.le
        dsimp only [q, p]
        simpa only [mul_assoc, mul_div_assoc] using hb
    · have hEmpty : E kl ij = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro ω ⟨x, y, h, _⟩
        exact hwit ⟨x, y, h⟩
      simp only [hEmpty, measure_empty, zero_le]
  have hsub : d.lowChordEvent μ H L (apTightNear d) ⊆ ⋃ kl ∈ I, ⋃ ij, E kl ij := by
    rintro ω ⟨x, y, hx, hxy, hyH, hn, hcost⟩
    let a := (d.coords μ x).1
    let b := (d.coords μ y).1
    have hax : 0 ≤ a := div_nonneg (by exact_mod_cast hx) d.length_pos.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hxy) d.length_pos.le
    have hbH : b ≤ H := (div_le_iff₀ d.length_pos).mpr hyH
    let kl := (m a, m b)
    let ij := (m (d.coords μ x).2, m (d.coords μ y).2)
    exact mem_iUnion₂.mpr ⟨kl, Finset.mem_product.mpr ⟨hmem hax (hab.trans hbH), hmem (hax.trans
      hab) hbH⟩,
      mem_iUnion.mpr ⟨ij, x, y, ⟨hx, hxy, hyH, hn, ⟨hm _, hm _⟩, ⟨hm _, hm _⟩⟩, hcost⟩⟩
  let A₀ := C * (Nat.factorial 30 : ℝ) / (1 + L) ^ 2
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  refine (measure_mono hsub).trans ((sc_tight_loc_measure_finset_iUnion P I E _
    (fun ij => mul_nonneg hA₀ (hq ij)) (hqs.mul_left A₀) hE).trans_eq ?_)
  rw [hqs.tsum_mul_left A₀]
  congr 1
  dsimp only [A₀, K]
  ring

private theorem apTight_norm_le (a b : ℝ) : ‖pt2 a b‖ ≤ |a| + |b| := by
  rw [apGeom_pt2_norm, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hab := mul_nonneg (abs_nonneg a) (abs_nonneg b)
  nlinarith only [sq_abs a, sq_abs b, hab]

private theorem apTight_bin_budget {d U L : ℝ} (hd : 0 < d) (_hU : 0 < U)
    (hL : 0 ≤ L) {m : ℕ} (hm : 1 ≤ m) (hmL : 1 + L ≤ U * m) :
    (m : ℝ) ^ 8 * Real.exp (-(d * m)) ≤
      ((Nat.factorial 12 : ℝ) * U ^ 2 / d ^ 12 / (1 + L) ^ 2) * (1 / (m : ℝ) ^ (2 : ℝ)) := by
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he := Real.pow_div_factorial_le_exp (d * m) (by positivity) 12
  have hfac : 0 < (Nat.factorial 12 : ℝ) := by exact_mod_cast Nat.factorial_pos 12
  have hh : Real.exp (-(d * m)) ≤ (Nat.factorial 12 : ℝ) / (d * m) ^ 12 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (d * m) ^
      12),
      one_mul, mul_comm (Nat.factorial 12 : ℝ)]
    exact (div_le_iff₀ hfac).mp he
  generalize (Nat.factorial 12 : ℝ) = A at hh hfac ⊢
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [Real.rpow_two, mul_pow]
  have hdom := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + L) hmL 2
  rw [mul_pow] at hdom
  have hb : (1 + L) ^ 2 * (m : ℝ) ^ 2 ≤ U ^ 2 * (m : ℝ) ^ 4 := calc
    _ ≤ (U ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hdom (sq_nonneg _)
    _ = _ := by ring
  have hb' : (1 : ℝ) / (m : ℝ) ^ 4 ≤ U ^ 2 / ((1 + L) ^ 2 * (m : ℝ) ^ 2) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa only [one_mul] using hb)
  calc
    _ = (A / d ^ 12) * (1 / (m : ℝ) ^ 4) := by field_simp
    _ ≤ (A / d ^ 12) * (U ^ 2 / ((1 + L) ^ 2 * (m : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left hb' (by positivity)
    _ = (A / d ^ 12) * (U ^ 2 / (1 + L) ^ 2 * (1 / (m : ℝ) ^ 2)) := by
      rw [div_mul_div_comm (U ^ 2) _ 1, mul_one]
    _ = _ := by rw [← mul_assoc, div_mul_div_comm A _ (U ^ 2), div_div]

private theorem apTight_measure_bin {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Finset ι) (E : ι → Set Ω) {C r d : ℝ} (hC : 0 ≤ C)
    {s : ℕ} (hB : (B.card : ℝ) ≤ C * (s : ℝ) ^ 8)
    (ht : ∀ u ∈ B, P (E u) ≤ ENNReal.ofReal (Real.exp (-(d * s))))
    (hs : (s : ℝ) ^ 8 * Real.exp (-(d * s)) ≤ r) :
    P (⋃ u ∈ B, E u) ≤ ENNReal.ofReal (C * r) := by
  refine (measure_biUnion_finset_le B E).trans ?_
  calc
    _ ≤ ∑ u ∈ B, ENNReal.ofReal (Real.exp (-(d * s))) := Finset.sum_le_sum ht
    _ = ENNReal.ofReal ((B.card : ℝ) * Real.exp (-(d * s))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      exact (mul_le_mul_of_nonneg_right hB (Real.exp_nonneg _)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs hC))


private theorem apTight_far_coords (c : ApertureChart) (μ : PtNorm 1) {H M D : ℝ}
    {J : ℕ} (hH : 0 ≤ H) (hM : 1 ≤ M) (hDm : 1 ≤ D)
    (hwn : c.width μ ≤ c.length) (hnD : c.length ≤ 16 * D) (ht : |c.slope| ≤ 2)
    (hJ : 16 * (4 * M + 2 * H) + 16 * H ≤ (J : ℝ))
    (z : Vertex 1) (hz₀ : 0 ≤ (z.1 : ℝ)) (hzH : (z.1 : ℝ) ≤ H * c.length)
    (hz : |(c.coords μ z).2| ≤ 4 * M * D) :
    |(z.1 : ℝ)| ≤ (J : ℝ) * D ^ 2 ∧ |(vtxY z : ℝ)| ≤ (J : ℝ) * D ^ 2 := by
  let w := c.width μ
  let t := c.slope
  have hw : 0 < w := c.width_pos μ
  have hpoint : |(vtxY z : ℝ) - t * z.1| ≤ w * (4 * M * D) := by
    change |((vtxY z : ℝ) - t * z.1) / w| ≤ _ at hz
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw] at hz
    simpa only [mul_comm] using hz
  have h₁ := abs_add_le ((vtxY z : ℝ) - t * z.1) (t * z.1)
  rw [sub_add_cancel, abs_mul, abs_of_nonneg hz₀] at h₁
  have h₂ := mul_le_mul ht hzH hz₀ (show (0 : ℝ) ≤ 2 by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right hwn (show 0 ≤ 4 * M * D by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hnD (show 0 ≤ 4 * M * D by positivity)
  have h₅ := mul_le_mul_of_nonneg_left hnD hH
  have h₆ : H * D ≤ H * D ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hDm) (zero_le_one.trans hDm)
    have hsq : D ≤ D ^ 2 := by nlinarith only [hprod]
    exact mul_le_mul_of_nonneg_left hsq hH
  have h₇ := mul_le_mul_of_nonneg_right hJ (sq_nonneg D)
  have h₈ := mul_le_mul_of_nonneg_right h₆ (show (0 : ℝ) ≤ 32 by norm_num)
  rw [abs_of_nonneg hz₀]
  constructor
  · nlinarith only [hzH, h₅, h₆, h₇,
      mul_nonneg (show 0 ≤ M by positivity) (sq_nonneg D), mul_nonneg hH (sq_nonneg D)]
  · nlinarith only [hpoint, h₁, h₂, h₃, h₄, h₅, h₇, h₈, mul_nonneg hH (sq_nonneg D)]

private theorem apTight_far_linear_budget {a b t D U f l s : ℝ} (ha : 0 ≤ a) (hU : 0 ≤ U)
    (hD : D = |a| + |b|) (hDm : 1 ≤ D) (hVD : |b - t * a| ≤ 2 * D)
    (htCost : f ≤ l + 2 * U) (hl : 0 ≤ l) (hsec : |s| ≤ U) :
    a * f + s * (b - t * a) ≤ (l + 4 * U + 2 - 1) * D := by
  have h₁ := mul_le_mul_of_nonneg_left htCost ha
  have hh : s * (b - t * a) ≤ U * |b - t * a| := calc
    _ ≤ |s * (b - t * a)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hsec (abs_nonneg _)
  have h₂ := mul_le_mul_of_nonneg_left hVD hU
  have haD : a ≤ D := by rw [hD, abs_of_nonneg ha]; linarith only [abs_nonneg b]
  have h₃ := mul_le_mul_of_nonneg_left haD (show 0 ≤ l + 2 * U by positivity)
  nlinarith only [h₁, hh, h₂, h₃, zero_le_one.trans hDm]

private theorem apTight_far_geometry_budget {t a b D V n d H : ℝ}
    (hH : 0 ≤ H) (hd : 0 < d) (hn : 16 / d ≤ n)
    (ha : 0 ≤ a) (hHa : a ≤ H * n) (ht : |t| ≤ 2)
    (hD : D = |a| + |b|) (hV : V = |b - t * a|) (hnV : n / 8 < V) :
    V ≤ 2 * D ∧ n ≤ 16 * D ∧ 1 ≤ d * D ∧ (1 / (1 + 24 * H)) * D ≤ V := by
  have htA : |t * a| ≤ 2 * a := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_right ht ha
  have hVD : V ≤ 2 * D := by
    have hh := abs_sub b (t * a)
    rw [← hV] at hh
    rw [hD, abs_of_nonneg ha]
    linarith only [hh, htA, abs_nonneg b]
  have hnD : n ≤ 16 * D := by linarith only [hnV, hVD]
  have hD₁ : 1 ≤ d * D := by
    have hn' := (div_le_iff₀ hd).mp hn
    nlinarith only [hn', mul_le_mul_of_nonneg_right hnD hd.le, mul_comm d n]
  refine ⟨hVD, hnD, hD₁, ?_⟩
  have hab := abs_add_le (b - t * a) (t * a)
  rw [sub_add_cancel, ← hV] at hab
  have hT := mul_le_mul_of_nonneg_left (show n ≤ 8 * V by linarith only [hnV]) hH
  have hf : 0 < 1 + 24 * H := by positivity
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ hf).mpr
  rw [hD, abs_of_nonneg ha]
  nlinarith only [hab, htA, hHa, hT]

private theorem apTight_far_of_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ K R u₀ e₀ : ℝ, 0 ≤ K ∧ 0 < R ∧ 0 < u₀ ∧ 0 < e₀ ∧
      ∀ (c : ApertureChart), R ≤ c.length → 1 ≤ c.Q → c.width μ ≤ c.length →
        |c.slope| ≤ 2 → c.widthSlope μ ≤ u₀ → c.Q / c.width μ ≤ e₀ → ∀ L : ℝ, 0 ≤ L →
          P (c.lowChordEvent μ H L (fun x y => ¬apTightNear c x y)) ≤
            ENNReal.ofReal (K / (1 + L) ^ 2) := by
  let W := assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨C, hC, hconc⟩ := measure_abs_passageTime_sub_integral_gt_le F W
  obtain ⟨_, _, hmean⟩ := integral_passageTime_sub_timeConstant_bounds F W
  have hS := strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ
  let e := 1 / (1 + 24 * H)
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨κ, u₁, hκ, hu₁, hgap⟩ := sc_exists_shape_gap μ hS e he
  obtain ⟨κ', u₂, hκ', hu₂, hb⟩ := sc_exists_secant_gap μ hS
  obtain ⟨d, hd, hdev⟩ := sc_tight_loc_concentration_scale hC (half_pos hκ)
  let e₀ := min (κ / 4) (1 / 2)
  have he₀ : 0 < e₀ := lt_min (by positivity) (by norm_num)
  let U := μ.1 (pt2 0 1)
  have hU : 0 ≤ U := apply_nonneg _ _
  let M := slopeCost μ 0 + 4 * U + 2
  have hM : 1 ≤ M := by dsimp only [M, slopeCost]; linarith only [apply_nonneg μ.1 (pt2 1 0 : Pt
    1), hU]
  obtain ⟨J, hJ⟩ := exists_nat_ge (16 * (4 * M + 2 * H) + 16 * H)
  let p (m : ℕ) := 1 / (m : ℝ) ^ (2 : ℝ)
  have hp (m : ℕ) : 0 ≤ p m := by dsimp [p]; positivity
  have hps : Summable p := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  let K := ((2 * (J : ℝ) + 1) ^ 4 * (Nat.factorial 12 : ℝ) * (M + 1) ^ 2 / d ^ 12) * ∑' m, p m
  have hK : 0 ≤ K := mul_nonneg (by positivity) (tsum_nonneg hp)
  refine ⟨K, 16 / d, min u₁ u₂, e₀, hK, by positivity, lt_min hu₁ hu₂, he₀, ?_⟩
  intro c hn hQ hwn ht hu hqw L hL
  let t := c.slope
  let w := c.width μ
  have hw : 0 < w := c.width_pos μ
  have hu₀ : 0 < c.widthSlope μ :=
    (symWidth_spec μ _ (div_pos c.Q_pos c.length_pos)).1
  have hsec : |c.secant μ| ≤ U :=
    (hb t (c.widthSlope μ) ht hu₀ (hu.trans (min_le_right _ _))).trans (by linarith only [hκ'])
  have htCost : slopeCost μ t ≤ slopeCost μ 0 + 2 * U := by
    have hh := abs_slopeCost_sub_le μ t 0
    rw [sub_zero] at hh
    linarith only [(le_abs_self _).trans hh, mul_le_mul_of_nonneg_left ht hU]
  let m (x y : Vertex 1) := (y.1 - x.1).natAbs + (vtxY y - vtxY x).natAbs
  let A (x y : Vertex 1) := 0 ≤ x.1 ∧ x.1 ≤ y.1 ∧ (y.1 : ℝ) ≤ H * c.length ∧ ¬apTightNear c x y
  let bad (x y : Vertex 1) := {ω : Config 1 |
    c.reduced μ (c.secant μ) x y (passageTime ω x y : ℝ) <
      |(c.coords μ y).2 - (c.coords μ x).2| -
        (|(c.coords μ x).2| + |(c.coords μ y).2|) / 4 - L}
  have hwit {x y : Vertex 1} (hxy : A x y) {ω : Config 1} (hbad : ω ∈ bad x y) :
      let s := m x y
      let R := (J : ℝ) * (s : ℝ) ^ 2
      1 ≤ s ∧ 1 ≤ d * (s : ℝ) ∧ 1 + L ≤ (M + 1) * s ∧
      |(x.1 : ℝ)| ≤ R ∧ |(vtxY x : ℝ)| ≤ R ∧ |(y.1 : ℝ)| ≤ R ∧ |(vtxY y : ℝ)| ≤ R ∧
      ω ∈ {ω' | C * (Real.sqrt (‖point y - point x‖ * (d * s)) + d * s) <
        |(passageTime ω' x y : ℝ) - ∫ ω'', (passageTime ω'' x y : ℝ) ∂P|} := by
    obtain ⟨hx, hxy, hy, hfar⟩ := hxy
    let a := (y.1 : ℝ) - x.1
    let b := (vtxY y : ℝ) - vtxY x
    let D : ℝ := m x y
    let X := (c.coords μ x).2
    let Y := (c.coords μ y).2
    let V := |b - t * a|
    have ha : 0 ≤ a := sub_nonneg.mpr (by exact_mod_cast hxy)
    have hxa : 0 ≤ (x.1 : ℝ) := by exact_mod_cast hx
    have hya : (x.1 : ℝ) ≤ y.1 := by exact_mod_cast hxy
    have hD : D = |a| + |b| := by
      simp only [D, m, a, b, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
    have hnV : c.length / 8 < V := lt_of_not_ge hfar
    have hHa : a ≤ H * c.length := (sub_le_self _ hxa).trans hy
    obtain ⟨hVD, hnD, hD₁, heV⟩ := apTight_far_geometry_budget hH hd hn ha hHa ht hD rfl hnV
    have hs : 1 ≤ m x y := by
      have hDp : 0 < D := by linarith only [hnD, c.length_pos]
      have hmn : 0 < m x y := by change 0 < (m x y : ℝ) at hDp; exact_mod_cast hDp
      exact hmn
    have hxne : x ≠ y := by
      rintro rfl
      have : m x x = 0 := by simp only [m, sub_self, Int.natAbs_zero, add_zero]
      omega
    have hshape := hgap t (c.widthSlope μ) a b ht hu₀ (hu.trans (min_le_left _ _)) ha (hD ▸ heV)
    rw [← hD] at hshape
    have hDm : 1 ≤ D := by change (1 : ℝ) ≤ (m x y : ℝ); exact_mod_cast hs
    have hlin : c.linear μ (c.secant μ) x y ≤ (M - 1) * D :=
      apTight_far_linear_budget ha hU hD hDm hVD htCost (apply_nonneg _ _) hsec
    have hW : w * (Y - X) = b - t * a := by
      change w * ((((vtxY y : ℝ) - t * y.1) / w) - (((vtxY x : ℝ) - t * x.1) / w)) = _
      rw [mul_sub, mul_div_cancel₀ _ hw.ne', mul_div_cancel₀ _ hw.ne']
      dsimp only [a, b]
      ring
    have hWabs : w * |Y - X| = V := by
      rw [← abs_of_pos hw, ← abs_mul, hW]
    have hmul {k : ℝ} (hk : e₀ ≤ k) : c.Q * |Y - X| ≤ k * V := by
      have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hw).mp (hqw.trans hk)) (abs_nonneg (Y -
        X))
      rwa [mul_assoc, hWabs] at hh
    have hsmall₁ : c.Q * |Y - X| ≤ D :=
      (hmul (min_le_right _ _)).trans (by linarith only [hVD])
    have hsmall₂ : c.Q * |Y - X| ≤ κ / 2 * D :=
      (hmul (min_le_left _ _)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hVD (show 0 ≤
        κ / 4 by positivity)])
    change (↑(passageTime ω x y) - c.linear μ (c.secant μ) x y) / c.Q <
      |Y - X| - (|X| + |Y|) / 4 - L at hbad
    have hd' := (div_lt_iff₀ c.Q_pos).mp hbad
    have hbnd : (|X| + |Y|) / 4 + L ≤ M * D := by
      have hp₀ : 0 ≤ (passageTime ω x y : ℝ) := NNReal.coe_nonneg _
      have hpos : 0 ≤ (|X| + |Y|) / 4 + L := by positivity
      have hqq := mul_le_mul_of_nonneg_right hQ hpos
      nlinarith only [hd', hlin, hp₀, hsmall₁, hqq]
    have hcoords z := apTight_far_coords c μ hH hM hDm hwn hnD ht hJ z
    obtain ⟨hx₁, hx₂⟩ := hcoords x hxa (hya.trans hy) (by linarith only [hbnd, hL, abs_nonneg Y])
    obtain ⟨hy₁, hy₂⟩ := hcoords y (hxa.trans hya) hy (by linarith only [hbnd, hL, abs_nonneg X])
    refine ⟨hs, hD₁, by nlinarith only [hbnd, abs_nonneg X, abs_nonneg Y, hDm], hx₁, hx₂, hy₁, hy₂,
      ?_⟩
    have hnorm := (apTight_norm_le a b).trans_eq hD.symm
    rw [← aperture_point_sub] at hnorm
    have hshort := hdev (norm_nonneg (point y - point x)) hnorm
    have hm := (hmean P hP μ hμ x y hxne).1
    rw [aperture_point_sub] at hm
    have hm' := hshape.trans hm
    change c.linear μ (c.secant μ) x y + κ * D ≤ _ at hm'
    have hbudget := mul_nonneg (show 0 ≤ (|X| + |Y|) / 4 + L by positivity) c.Q_pos.le
    have hdeviation : C * (Real.sqrt (‖point y - point x‖ * (d * D)) + d * D) <
        (∫ ω', (passageTime ω' x y : ℝ) ∂P) - (passageTime ω x y : ℝ) := by
      nlinarith only [hshort, hm', hd', hsmall₂, hbudget]
    refine hdeviation.trans_le ?_
    rw [← neg_sub]
    exact neg_le_abs _
  let I (s : ℕ) := Finset.Icc (-(J * s ^ 2 : ℤ)) (J * s ^ 2 : ℤ)
  let B (s : ℕ) := (I s ×ˢ I s) ×ˢ (I s ×ˢ I s)
  let E (s : ℕ) (ij : (ℤ × ℤ) × (ℤ × ℤ)) :=
    let x := vtx ij.1.1 ij.1.2
    let y := vtx ij.2.1 ij.2.2
    {ω : Config 1 | m x y = s ∧ A x y ∧ ω ∈ bad x y}
  have hsub : c.lowChordEvent μ H L (fun x y => ¬apTightNear c x y) ⊆ ⋃ s, ⋃ u ∈ B s, E s u := by
    rintro ω ⟨x, y, hx, hxy, hy, hnear, hbad⟩
    have hA : A x y := ⟨hx, hxy, hy, hnear⟩
    obtain ⟨_, _, _, hx₁, hx₂, hy₁, hy₂, _⟩ := hwit hA hbad
    let s := m x y
    have hmem {z : ℤ} (hz : |(z : ℝ)| ≤ (J : ℝ) * (s : ℝ) ^ 2) : z ∈ I s := by
      have hh := abs_le.mp hz
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩
    have hv (z : Vertex 1) : vtx z.1 (vtxY z) = z := scCell_vtx_self z
    refine mem_iUnion.mpr ⟨s, mem_iUnion₂.mpr ⟨((x.1, vtxY x), (y.1, vtxY y)), ?_, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hmem hx₁, hmem hx₂⟩,
        Finset.mem_product.mpr ⟨hmem hy₁, hmem hy₂⟩⟩
    · simpa only [E, hv, mem_ofPred_eq] using (show m x y = s ∧ A x y ∧ ω ∈ bad x y from ⟨rfl, hA,
      hbad⟩)
  let K₀ := (2 * (J : ℝ) + 1) ^ 4 * (Nat.factorial 12 : ℝ) * (M + 1) ^ 2 / d ^ 12
  have hsum (s : ℕ) : P (⋃ u ∈ B s, E s u) ≤ ENNReal.ofReal (K₀ / (1 + L) ^ 2 * p s) := by
    by_cases h : ∃ u ∈ B s, ∃ ω, ω ∈ E s u
    · obtain ⟨u, _, ω, he, hu, hb⟩ := h
      obtain ⟨hs, hsd, hLs, _, _, _, _, _⟩ := hwit hu hb
      rw [he] at hs hsd hLs
      have hE (u : (ℤ × ℤ) × (ℤ × ℤ)) : P (E s u) ≤ ENNReal.ofReal (Real.exp (-(d * s))) := by
        let x := vtx u.1.1 u.1.2
        let y := vtx u.2.1 u.2.2
        by_cases hxy : x = y
        · have hempty : E s u = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            rintro ω ⟨_, hA, _⟩
            have hh : apTightNear c x y := by
              rw [hxy, apTightNear, sub_self, sub_self, mul_zero, sub_zero, abs_zero]
              exact div_nonneg c.length_pos.le (by norm_num)
            exact hA.2.2.2 hh
          rw [hempty, measure_empty]
          exact zero_le
        · refine (measure_mono ?_).trans (hconc P hP x y hxy _ hsd)
          rintro ω ⟨hm, hA, hω⟩
          have hh := (hwit hA hω).2.2.2.2.2.2.2
          rwa [hm] at hh
      have hcI : ((I s).card : ℝ) ≤ (2 * (J : ℝ) + 1) * (s : ℝ) ^ 2 := by
        have hn : (0 : ℤ) ≤ (J : ℤ) * (s : ℤ) ^ 2 := by positivity
        have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
        dsimp only [I]
        rw [← Int.cast_natCast, Int.card_Icc_of_le (a := -(J * s ^ 2 : ℤ)) (b := J * s ^ 2) (by
          omega)]
        push_cast
        nlinarith only [one_le_pow₀ hsR (n := 2)]
      have hcB : ((B s).card : ℝ) ≤ (2 * (J : ℝ) + 1) ^ 4 * (s : ℝ) ^ 8 := by
        have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (I s).card) hcI 4
        rw [mul_pow, ← pow_mul] at h
        have he (a : ℝ) : a * a * (a * a) = a ^ 4 := by ring
        simpa only [B, Finset.card_product, Nat.cast_mul, he] using h
      have hh := apTight_bin_budget hd (show 0 < M + 1 by linarith only [hM]) hL hs hLs
      refine (apTight_measure_bin P (B s) (E s) (by positivity) hcB (fun u _ => hE u) hh).trans_eq
        ?_
      congr 1
      dsimp only [K₀, p]
      ring
    · have hEmpty : (⋃ u ∈ B s, E s u) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        obtain ⟨u, hu, he⟩ := mem_iUnion₂.mp hω
        exact h ⟨u, hu, ω, he⟩
      rw [hEmpty, measure_empty]
      exact zero_le
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ((tsum_le_tsum
    hsum).trans_eq ?_))
  have hC₀ : 0 ≤ K₀ / (1 + L) ^ 2 := by dsimp [K₀]; positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun s => mul_nonneg hC₀ (hp s)) (hps.mul_left _),
    hps.tsum_mul_left]
  congr 1
  dsimp only [K, K₀]
  ring

/-- A uniform integrable tail for the simultaneous lower comparison on forward slab chords. -/
theorem apertureRecord_lowChordEvent_tail (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ K R : ℝ, 0 ≤ K ∧ 1 ≤ R ∧ ∀ᶠ j in atTop, ∀ L : ℝ, R ≤ L →
      P ((S.chart hQ j).lowChordEvent μ H L (fun _ _ => True)) ≤
        ENNReal.ofReal (K / (1 + L) ^ 2) := by
  obtain ⟨K₁, R, hK₁, hR, hnear⟩ :=
    apTight_near_of_bounds F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ t₀
      ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ H hH
  obtain ⟨K₂, R₂, u₀, e₀, hK₂, _, hu₀, he₀, hfar⟩ :=
    apTight_far_of_bounds F hexp hatom P hP μ hμ H hH
  let c := S.chart hQ
  obtain ⟨C, hC, hsize⟩ :=
    apertureRecord_sizes_of_bounds F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ
      hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, ht, hq, _, hu, _, hsec, _⟩ := hsize S hQ
  have hn : Tendsto (fun j => (c j).length) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have ht' : Tendsto (fun j => |(c j).slope - t₀|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (ht.sub_const t₀).abs
  have hδ₀ : 0 < δ := by linarith only [hδ]
  have hsmall : Tendsto (fun j => C * (|(c j).slope - t₀| + (c j).widthSlope μ) ^ δ) atTop (𝓝 0) :=
    by
    have hh : Tendsto (fun j => |(c j).slope - t₀| + (c j).widthSlope μ) atTop (𝓝 0) :=
      add_zero (0 : ℝ) ▸ ht'.add hu
    have hp : Tendsto (fun j => (|(c j).slope - t₀| + (c j).widthSlope μ) ^ δ) atTop (𝓝 ((0 : ℝ) ^
      δ)) :=
      (Real.continuous_rpow_const hδ₀.le).continuousAt.tendsto.comp hh
    simpa only [Real.zero_rpow hδ₀.ne', mul_zero] using hp.const_mul C
  refine ⟨K₁ + K₂, R, add_nonneg hK₁ hK₂, hR, ?_⟩
  filter_upwards [hnear, hsec, hn.eventually_ge_atTop R₂, hq.eventually_ge_atTop 1,
    hu.eventually_le_const (lt_min hu₀ zero_lt_one), ht'.eventually_le_const zero_lt_one,
    hsmall.eventually_le_const he₀] with j h₁ hs hnj hqj huj htj hsmallj
  intro L hL
  have htilt : |(c j).slope| ≤ 2 := by
    have hh := abs_add_le ((c j).slope - t₀) t₀
    rw [sub_add_cancel] at hh
    linarith only [hh, htj, ht₀]
  have hwidth : (c j).width μ ≤ (c j).length := by
    unfold ApertureChart.width
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (huj.trans (min_le_right _ _)) (c
      j).length_pos.le
  have hqwidth : (c j).Q / (c j).width μ ≤ e₀ :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hs.2.trans hsmallj)
  have he := hfar (c j) hnj hqj hwidth htilt (huj.trans (min_le_left _ _)) hqwidth L
    (zero_le_one.trans (hR.trans hL))
  refine (measure_mono (t := (c j).lowChordEvent μ H L (apTightNear (c j)) ∪
    (c j).lowChordEvent μ H L (fun x y => ¬apTightNear (c j) x y)) ?_).trans
    ((measure_union_le _ _).trans ((add_le_add (h₁ L hL) he).trans_eq ?_))
  · rintro ω ⟨x, y, hx, hxy, hy, _, hc⟩
    by_cases h : apTightNear (c j) x y
    · exact Or.inl ⟨x, y, hx, hxy, hy, h, hc⟩
    · exact Or.inr ⟨x, y, hx, hxy, hy, h, hc⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_div]

private theorem apTight_tendsto_tail (K : ℝ) :
    Tendsto (fun L : ℝ => ENNReal.ofReal (K / (1 + L) ^ 2)) atTop (𝓝 0) := by
  have hh : Tendsto (fun L : ℝ => K / (1 + L) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (tendsto_atTop_add_const_left _ (1 : ℝ) tendsto_id)
    refine (mul_zero K ▸ h.const_mul K).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    dsimp only [Function.comp_apply, id_eq]
    rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
  exact ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh

private theorem apTight_ereal_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → EReal} (hf : Measurable f) (hnn : ∀ ω, 0 ≤ f ω)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (ht : ∀ L : ℝ, R ≤ L → P {ω | (L : EReal) < f ω} ≤ ENNReal.ofReal (K / (1 + L) ^ 2)) :
    (∀ᵐ ω ∂P, f ω < ⊤) ∧ Integrable (fun ω => (f ω).toReal) P := by
  have hfin : ∀ᵐ ω ∂P, f ω < ⊤ := by
    rw [ae_iff]
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (apTight_tendsto_tail K)
    filter_upwards [eventually_ge_atTop R] with L hL
    exact (measure_mono (fun ω hω => (EReal.coe_lt_top L).trans_le (not_lt.mp hω))).trans (ht L hL)
  refine ⟨hfin, (measurable_ereal_toReal.comp hf).aestronglyMeasurable, ?_⟩
  have hfn (ω : Ω) : 0 ≤ (f ω).toReal := EReal.toReal_nonneg (hnn ω)
  simp_rw [HasFiniteIntegral, Real.eNorm_eq_ofReal (hfn _)]
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ hfn) (measurable_ereal_toReal.comp
    hf).aemeasurable]
  let C := K + (1 + R) ^ 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hI : IntegrableOn (fun s : ℝ => C * (s + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : -(1 : ℝ) < 0)).const_mul C
  refine (lintegral_mono_ae ?_).trans_lt hI.lintegral_lt_top
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, add_comm s 1]
  by_cases hsR : R ≤ s
  · have hle : P {ω | s < (f ω).toReal} ≤ P {ω | (s : EReal) < f ω} := by
      apply measure_mono_ae
      filter_upwards [hfin] with ω ho hω
      have hb : f ω ≠ ⊥ := (EReal.bot_lt_zero.trans_le (hnn ω)).ne'
      rw [← EReal.coe_toReal ho.ne hb]
      exact EReal.coe_lt_coe_iff.mpr hω
    refine hle.trans ((ht s hsR).trans (ENNReal.ofReal_le_ofReal ?_))
    dsimp only [C]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [le_of_not_ge hsR]) 2).trans
      (le_add_of_nonneg_left hK)

/-- The nonnegative strip deficit has a tight law and finite mean at every large index. -/
theorem apertureRecord_kernelDeficit_tight (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h)) :
    ∃ g : ℝ, 0 < g ∧
      (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop,
        P {ω | (L : EReal) < (S.chart hQ j).kernelDeficit μ (N j) g ω} ≤ ENNReal.ofReal ε) ∧
      (∀ᶠ j in atTop,
        (∀ᵐ ω ∂P, (S.chart hQ j).kernelDeficit μ (N j) g ω < ⊤) ∧
        Integrable (fun ω => ((S.chart hQ j).kernelDeficit μ (N j) g ω).toReal) P) := by
  let H := h + 1
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨K, R, hK, hR, ht⟩ :=
    apertureRecord_lowChordEvent_tail F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r
      hd₀ hD₀ hδ hδ₁ hr hG S hQ H hH.le
  let c := S.chart hQ
  have hb : ∀ᶠ j in atTop, 2 ≤ N j ∧ (N j : ℝ) ≤ H * (c j).length := by
    have hp : Tendsto (fun j => (c j).length) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
    have hhH : h < H := by dsimp [H]; linarith
    filter_upwards [hN.eventually (Ioo_mem_nhds (half_lt_self hh) hhH),
      hp.eventually_ge_atTop (4 / h)] with j hNj hpj
    have hn := (c j).length_pos
    have hh' := (lt_div_iff₀ hn).mp hNj.1
    have he := (div_le_iff₀ hh).mp hpj
    exact ⟨by exact_mod_cast (show (2 : ℝ) ≤ N j by nlinarith only [hh', he]),
      (div_lt_iff₀ hn).mp hNj.2 |>.le⟩
  have htail : ∀ᶠ j in atTop, 2 ≤ N j ∧ ∀ L : ℝ, R ≤ L →
      P {ω | (L : EReal) < (c j).kernelDeficit μ (N j) 1 ω} ≤ ENNReal.ofReal (K / (1 + L) ^ 2) := by
    filter_upwards [hb, ht] with j hj htest
    refine ⟨hj.1, fun L hL => (measure_mono ?_).trans (htest L hL)⟩
    intro ω hω
    have hbad := mt ((c j).kernelDeficit_le_iff μ hj.1 1 ω (zero_le_one.trans (hR.trans hL))).mpr
      (not_le.mpr hω)
    push Not at hbad
    obtain ⟨i, k, hk⟩ := hbad
    refine ⟨vtx 0 i, vtx (N j) k, le_rfl, show 0 ≤ N j by omega, hj.2, trivial, ?_⟩
    have hle := (c j).freeKernel_le_stripKernel μ hj.1 ω i k
    rw [(c j).stripKernel_eq_coe_reduced μ hj.1, EReal.coe_le_coe_iff,
      ApertureChart.freeKernel] at hle
    exact hle.trans_lt (by simpa only [one_mul] using hk)
  refine ⟨1, one_pos, ?_, ?_⟩
  · intro ε hε
    obtain ⟨L, hL⟩ := eventually_atTop.mp
      ((apTight_tendsto_tail K).eventually_le_const (ENNReal.ofReal_pos.mpr hε))
    refine ⟨max R L, zero_lt_one.trans_le (hR.trans (le_max_left _ _)), ?_⟩
    exact htail.mono fun j hj => (hj.2 _ (le_max_left _ _)).trans (hL _ (le_max_right _ _))
  · exact htail.mono fun j hj => apTight_ereal_integrable P
      ((c j).measurable_kernelDeficit μ hj.1 1) ((c j).kernelDeficit_nonneg μ (N j) 1) hK
      (zero_le_one.trans hR) hj.2

end FPPLattice
