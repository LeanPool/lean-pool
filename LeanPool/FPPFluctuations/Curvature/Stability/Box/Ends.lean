/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Stability.Box.Pieces
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Compact strip estimates and visit control give confined connections at the two ends of a box. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

theorem box_exp_tail {c C θ δ : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hδ : 0 < δ) :
    ∃ v : ℝ, 1 ≤ v ∧ ∀ s ≥ v, C * Real.exp (-(c * s ^ θ)) ≤ δ := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop hθ).const_mul_atTop hc)).const_mul C
  have hlim' : Tendsto (fun s : ℝ => C * Real.exp (-(c * s ^ θ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hlim
  obtain ⟨v, hv⟩ := eventually_atTop.mp (hlim'.eventually (eventually_le_nhds hδ))
  exact ⟨max 1 v, le_max_left .., fun s hs => hv s ((le_max_right ..).trans hs)⟩

/-- A strict strip time bound supplies a walk to which the visit estimate applies. -/
theorem box_piece_from_time (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    {H C width budget : ℝ} (pairs : Vertex 1 → Vertex 1 → Prop)
    (hn : 2 ≤ n) (hbudget : budget ≤ H * scaleR μ n t)
    (hwidth : C * H * scaleW μ n t ≤ width)
    (hpairs : ∀ x y, pairs x y → x.1 = a ∧ y.1 = a + n ∧
      |lineOffset t h x| ≤ H * scaleW μ n t ∧ |lineOffset t h y| ≤ H * scaleW μ n t)
    {ω : Config 1} (hω : ω ∈ visitControlEvent μ t h a n 2 H C)
    (htime : ∀ x y, pairs x y →
      (stripTime a (a + n) ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) <
        budget) :
    ω ∈ boxPieceEvent μ t h a (a + n) width budget pairs := by
  intro x y hxy
  obtain ⟨hx, hy, hxoff, hyoff⟩ := hpairs x y hxy
  have hn' : a + 2 ≤ a + (n : ℤ) := by omega
  have hx' : InStrip a (a + n) x := ⟨by omega, by omega⟩
  have hy' : InStrip a (a + n) y := ⟨by omega, by omega⟩
  obtain ⟨π, hπ, hc⟩ := box_exists_walk_of_stripTime_lt μ t ω
    (stripTime_lt_top hn' ω hx' hy').ne (htime x y hxy)
  refine ⟨π, hπ, ?_, hc.le⟩
  intro z hz
  have hzs := box_strip_support hπ hx' z hz
  exact ((hω x y π hx'.1 hx'.2 hy'.1 hy'.2 hxoff hyoff (hc.le.trans hbudget)).1
    z hz hzs.1 hzs.2).trans hwidth

/-- Either end piece uses the same compact estimate, with the indicated pairs restricted
to the corresponding anchor and face window. -/
theorem box_end_measure (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (t h : ℝ) (a : ℤ) (n : ℕ)
    {H C width v J : ℝ} (pairs : Vertex 1 → Vertex 1 → Prop) (hn : 2 ≤ n)
    (hgap : v * scaleR μ n t < (v + 1) * scaleR μ n t)
    (hbudget : (v + 1) * scaleR μ n t ≤ H * scaleR μ n t)
    (hwidth : C * H * scaleW μ n t ≤ width)
    (hJH : J ≤ H)
    (hpairs : ∀ x y, pairs x y → x.1 = a ∧ y.1 = a + n ∧
      |lineOffset t h x| ≤ J * scaleW μ n t ∧ |lineOffset t h y| ≤ J * scaleW μ n t)
    (hcompact : P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + n ∧
      |lineOffset t h x| ≤ J * scaleW μ n t ∧ |lineOffset t h y| ≤ J * scaleW μ n t ∧
      v * scaleR μ n t <
        |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
        |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
      ENNReal.ofReal (1 / 8))
    (hcontrol : P (visitControlEvent μ t h a n 2 H C)ᶜ ≤ ENNReal.ofReal (1 / 8)) :
    ENNReal.ofReal (3 / 4) ≤ P (boxPieceEvent μ t h a (a + n) width
      ((v + 1) * scaleR μ n t) pairs) := by
  let Bad : Set (Config 1) := {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + n ∧
      |lineOffset t h x| ≤ J * scaleW μ n t ∧ |lineOffset t h y| ≤ J * scaleW μ n t ∧
      v * scaleR μ n t <
        |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
        |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|}
  have hbad : P (Bad ∪ (visitControlEvent μ t h a n 2 H C)ᶜ) ≤ ENNReal.ofReal (1 / 4) := by
    refine (measure_union_le _ _).trans ((add_le_add hcompact hcontrol).trans ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  refine box_measure_subtract P univ _ _ (by norm_num) (by norm_num) (by simp; norm_num)
    hbad ?_
  intro ω hω
  have hgood : ω ∉ Bad := fun hb => hω.2 (Or.inl hb)
  have hc : ω ∈ visitControlEvent μ t h a n 2 H C := by
    by_contra hb
    exact hω.2 (Or.inr hb)
  have hW : 0 ≤ scaleW μ n t := sq_nonneg _
  refine box_piece_from_time μ t h a n pairs hn hbudget hwidth ?_ hc ?_
  · intro x y hxy
    obtain ⟨hx, hy, hxo, hyo⟩ := hpairs x y hxy
    exact ⟨hx, hy, hxo.trans (mul_le_mul_of_nonneg_right hJH hW),
      hyo.trans (mul_le_mul_of_nonneg_right hJH hW)⟩
  · intro x y hxy
    obtain ⟨hx, hy, hxo, hyo⟩ := hpairs x y hxy
    have habs : _ ≤ v * scaleR μ n t := le_of_not_gt
      (fun hh => hgood ⟨x, y, hx, hy, hxo, hyo, hh⟩)
    rw [hx, hy] at habs
    exact ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans habs)).trans_lt hgap

end FPPCurvature
