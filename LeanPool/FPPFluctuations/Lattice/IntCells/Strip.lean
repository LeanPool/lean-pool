/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntCoordinates.Frame
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Deficits for fixed strip faces

The supremum records the loss in the lower bound across the strip, as in
`intrinsic.tex`, lines 238–246 and 260.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-- The supremum of the transverse displacement allowance minus the normalized strip cost. -/
@[expose] noncomputable def intStripDeficit (μ : PtNorm 1) (t b q w c : ℝ)
    (_hq : 0 < q) (hw : 0 < w) (a N i : ℤ) (_hN : a + 2 ≤ N)
    (ω : Config 1) : ℝ≥0∞ :=
  max 1 (⨆ (u : ℤ) (_ : intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1)) (v : ℤ),
    let x := vtx a u
    let y := vtx N v
    ENNReal.ofReal
      (c * |intSpace t w hw N v - intSpace t w hw a u| -
        ((stripTime a N ω x y).toReal - scLinear μ t b (y - x)) / q))

theorem int_stripDeficit_gt_subset_free (μ : PtNorm 1) (t b q w c : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a N i : ℤ) (hN : a + 2 ≤ N)
    {v : ℝ} (hv : 1 ≤ v) :
    {ω | ENNReal.ofReal v < intStripDeficit μ t b q w c hq hw a N i hN ω} ⊆
      {ω | ∃ u v' : ℤ, intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ t b q hq ω (vtx a u) (vtx N v') <
          c * |intSpace t w hw N v' - intSpace t w hw a u| - v} := by
  intro ω hω
  have h₁ : 1 ≤ ENNReal.ofReal v := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hv
  change ENNReal.ofReal v < max 1 _ at hω
  have hsup := (lt_max_iff.mp hω).resolve_left (not_lt_of_ge h₁)
  obtain ⟨u, hu⟩ := lt_iSup_iff.mp hsup
  obtain ⟨hu, hv'⟩ := lt_iSup_iff.mp hu
  obtain ⟨v', hv'⟩ := lt_iSup_iff.mp hv'
  have haN : a ≤ N := by omega
  have hfinite := stripTime_lt_top hN ω
    (show InStrip a N (vtx a u) from ⟨le_rfl, haN⟩)
    (show InStrip a N (vtx N v') from ⟨haN, le_rfl⟩)
  have htime := ENNReal.toReal_mono hfinite.ne
    (passageTime_le_stripTime a N ω (vtx a u) (vtx N v'))
  rw [ENNReal.coe_toReal] at htime
  have hsub := div_le_div_of_nonneg_right
    (sub_le_sub_right htime (scLinear μ t b (vtx N v' - vtx a u))) hq.le
  have hexc := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (zero_le_one.trans hv)).mp hv'
  refine ⟨u, v', hu, ?_⟩
  unfold intFreeCost
  linarith only [hsub, hexc]

private noncomputable def intStripDeficitFromTimes
    (μ : PtNorm 1) (t b q w c : ℝ) (hw : 0 < w) (a N i : ℤ)
    (T : Vertex 1 × Vertex 1 → ℝ≥0∞) : ℝ≥0∞ :=
  max 1 (⨆ (u : ℤ) (_ : intSpace t w hw a u ∈ Icc (i : ℝ) (i + 1)) (v : ℤ),
    let x := vtx a u
    let y := vtx N v
    ENNReal.ofReal
      (c * |intSpace t w hw N v - intSpace t w hw a u| -
        ((T (x, y)).toReal - scLinear μ t b (y - x)) / q))

private theorem measurable_intStripDeficitFromTimes
    (μ : PtNorm 1) (t b q w c : ℝ) (hw : 0 < w) (a N i : ℤ) :
    Measurable (intStripDeficitFromTimes μ t b q w c hw a N i) := by
  refine measurable_const.max (Measurable.iSup fun u => Measurable.iSup fun _ =>
    Measurable.iSup fun v => Measurable.ennreal_ofReal ?_)
  exact measurable_const.sub
    (((measurable_pi_apply (vtx a u, vtx N v)).ennreal_toReal.sub measurable_const).div_const _)

theorem measurable_intStripDeficit (μ : PtNorm 1) (t b q w c : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a N i : ℤ) (hN : a + 2 ≤ N) :
    Measurable (intStripDeficit μ t b q w c hq hw a N i hN) := by
  refine measurable_const.max (Measurable.iSup fun u => Measurable.iSup fun _ =>
    Measurable.iSup fun v => Measurable.ennreal_ofReal ?_)
  exact measurable_const.sub
    (((measurable_stripTime a N (vtx a u) (vtx N v)).ennreal_toReal.sub measurable_const).div_const
      _)

/-- A family of deficits read from strips with disjoint interiors is independent. -/
theorem iIndepFun_intStripDeficit (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (μ : PtNorm 1) (t b q w c : ℝ) (hq : 0 < q) (hw : 0 < w) (a N i : ι → ℤ)
    (hN : ∀ j, a j + 2 ≤ N j) (hdisj : Pairwise fun j k => N j ≤ a k ∨ N k ≤ a j) :
    iIndepFun (fun j => intStripDeficit μ t b q w c hq hw (a j) (N j) (i j) (hN j)) P := by
  let G (j : ι) := intStripDeficitFromTimes μ t b q w c hw (a j) (N j) (i j)
  let T (j : ι) (ω : Config 1) (uv : Vertex 1 × Vertex 1) := stripTime (a j) (N j) ω uv.1 uv.2
  have heq (j : ι) : G j ∘ T j = intStripDeficit μ t b q w c hq hw (a j) (N j) (i j) (hN j) := rfl
  have hindep : iIndepFun T P := iIndepFun_stripTime F P hP a N hdisj
  have hm (j : ι) : Measurable (G j) := measurable_intStripDeficitFromTimes μ t b q w c hw _ _ _
  have hcomp : iIndepFun (fun j => G j ∘ T j) P := hindep.comp G hm
  simpa only [heq] using hcomp

theorem int_stripDeficit_ae_lt_top_of_tail (μ : PtNorm 1) (t b q w c : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a N i : ℤ) (hN : a + 2 ≤ N) (P : Measure (Config 1))
    (A β θ : ℝ) (hβ : 0 < β) (hθ : 0 < θ)
    (htail : ∀ v : ℝ, 1 ≤ v →
      P {ω | ENNReal.ofReal v < intStripDeficit μ t b q w c hq hw a N i hN ω} ≤
        ENNReal.ofReal (A * Real.exp (-(β * v ^ θ)))) :
    ∀ᵐ ω ∂P, intStripDeficit μ t b q w c hq hw a N i hN ω < ⊤ := by
  let Z := intStripDeficit μ t b q w c hq hw a N i hN
  have hlim : Tendsto (fun v : ℝ => ENNReal.ofReal (A * Real.exp (-(β * v ^ θ)))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_atTop hθ).const_mul_atTop hβ
    have hex := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hpow)).const_mul A
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (A * 0)).comp hex
  have hn : P {ω | Z ω = ⊤} ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    refine (measure_mono ?_).trans (htail v hv)
    intro ω hω
    change Z ω = ⊤ at hω
    change ENNReal.ofReal v < Z ω
    rw [hω]
    exact ENNReal.ofReal_lt_top
  rw [ae_iff]
  simpa only [not_lt_top_iff, nonpos_iff_eq_zero] using hn

end FPPLattice
