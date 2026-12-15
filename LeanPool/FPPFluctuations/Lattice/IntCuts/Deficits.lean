/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntCells.Strip
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime

/-! Independent deficit fields on successive strips and their pointwise cost lower bound. -/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem intCut_iIndepFun_toReal_deficit (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w) (a e : ι → ℤ)
    (hN : ∀ j, a j + 2 ≤ e j) (hdisj : Pairwise fun j k => e j ≤ a k ∨ e k ≤ a j) :
    iIndepFun (fun j ω i => (intStripDeficit μ t b q w c hq hw (a j) (e j) i (hN j) ω).toReal)
      P := by
  let G (j : ι) (T : Vertex 1 × Vertex 1 → ℝ≥0∞) (i : ℤ) :=
    (max 1 (⨆ (u : ℤ) (_ : intSpace t w hw (a j) u ∈ Icc (i : ℝ) (i + 1)) (v : ℤ),
      ENNReal.ofReal
        (c * |intSpace t w hw (e j) v - intSpace t w hw (a j) u| -
          ((T (vtx (a j) u, vtx (e j) v)).toReal -
            scLinear μ t b (vtx (e j) v - vtx (a j) u)) / q))).toReal
  have hm (j : ι) : Measurable (G j) := by
    refine measurable_pi_iff.mpr fun i => Measurable.ennreal_toReal ?_
    refine measurable_const.max (Measurable.iSup fun u => Measurable.iSup fun _ =>
      Measurable.iSup fun v => Measurable.ennreal_ofReal ?_)
    exact measurable_const.sub (((measurable_pi_apply
      (vtx (a j) u, vtx (e j) v)).ennreal_toReal.sub measurable_const).div_const _)
  exact (iIndepFun_stripTime F P hP a e hdisj).comp G hm

theorem intCut_real_deficit_tail (P : Measure (Config 1))
    (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w) (a e i : ℤ)
    (hN : a + 2 ≤ e) {v : ℝ} (hv : 0 ≤ v) :
    P {ω | v < (intStripDeficit μ t b q w c hq hw a e i hN ω).toReal} ≤
      P {ω | ENNReal.ofReal v < intStripDeficit μ t b q w c hq hw a e i hN ω} := by
  apply measure_mono
  intro ω hω
  let d := intStripDeficit μ t b q w c hq hw a e i hN ω
  change v < d.toReal at hω
  change ENNReal.ofReal v < d
  by_cases hd : d = ⊤
  · rw [hd]
    exact ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hd]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv).2 hω

theorem intCut_cost_lower (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w)
    (a e u v i : ℤ) (hN : a + 2 ≤ e) (ω : Config 1)
    (γ : (latticeGraph 1).Walk (vtx a u) (vtx e v))
    (hi : intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1))
    (hfinite : intStripDeficit μ t b q w c hq hw a e i hN ω < ⊤)
    (hcomp : stripTime a e ω (vtx a u) (vtx e v) ≤
      (passageTime ω (vtx a u) (vtx e v) : ℝ≥0∞) + ENNReal.ofReal q) :
    c * |intSpace t w hw e v - intSpace t w hw a u| -
        (intStripDeficit μ t b q w c hq hw a e i hN ω).toReal - 1 ≤
      ((walkCost ω γ : ℝ) - scLinear μ t b (vtx e v - vtx a u)) / q := by
  let x := vtx a u
  let y := vtx e v
  let d := intStripDeficit μ t b q w c hq hw a e i hN ω
  let r := c * |intSpace t w hw e v - intSpace t w hw a u| -
    ((stripTime a e ω x y).toReal - scLinear μ t b (y - x)) / q
  have hrd : ENNReal.ofReal r ≤ d := by
    unfold d intStripDeficit
    apply le_trans _ (le_max_right _ _)
    apply le_iSup_of_le u
    apply le_iSup_of_le hi
    apply le_iSup_of_le v
    exact le_rfl
  have hr : r ≤ d.toReal :=
    (le_max_right 0 r).trans (by
      rw [max_comm, ← ENNReal.toReal_ofReal']
      exact ENNReal.toReal_mono hfinite.ne hrd)
  have htime := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hcomp
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
    ENNReal.coe_toReal, ENNReal.toReal_ofReal hq.le] at htime
  have hwalk : (passageTime ω x y : ℝ) ≤ walkCost ω γ := by
    exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω γ
  have hc : (stripTime a e ω x y).toReal ≤ (walkCost ω γ : ℝ) + q :=
    htime.trans (add_le_add_left hwalk q)
  have hh := div_le_div_of_nonneg_right (sub_le_sub_right hc (scLinear μ t b (y - x))) hq.le
  rw [show (walkCost ω γ : ℝ) + q - scLinear μ t b (y - x) =
    ((walkCost ω γ : ℝ) - scLinear μ t b (y - x)) + q by abel,
    add_div, div_self hq.ne'] at hh
  dsimp only [r] at hr
  linarith only [hr, hh]

end FPPLattice
